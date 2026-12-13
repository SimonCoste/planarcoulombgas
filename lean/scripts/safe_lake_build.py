#!/usr/bin/env python3
"""Build one Lake target with RSS and wall-time caps. Kill instead of crashing the machine."""
from __future__ import annotations

import argparse
import os
import signal
import subprocess
import sys
import time


def rss_kb(pid: int) -> int:
    total = 0
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    total += int(line.split()[1])
                    break
    except FileNotFoundError:
        return 0
    try:
        with open(f"/proc/{pid}/task/{pid}/children") as f:
            children = f.read().split()
    except FileNotFoundError:
        children = []
    # Walk /proc for descendants via PPid
    try:
        for name in os.listdir("/proc"):
            if not name.isdigit():
                continue
            cpid = int(name)
            try:
                with open(f"/proc/{cpid}/status") as f:
                    st = f.read()
            except FileNotFoundError:
                continue
            ppid = None
            rss = 0
            for line in st.splitlines():
                if line.startswith("PPid:"):
                    ppid = int(line.split()[1])
                elif line.startswith("VmRSS:"):
                    rss = int(line.split()[1])
            if ppid == pid:
                total += rss
                total += rss_kb(cpid)
    except FileNotFoundError:
        pass
    return total


def tree_rss_kb(root: int) -> int:
    total = 0
    stack = [root]
    seen = set()
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        try:
            with open(f"/proc/{pid}/status") as f:
                st = f.read()
        except FileNotFoundError:
            continue
        for line in st.splitlines():
            if line.startswith("VmRSS:"):
                total += int(line.split()[1])
                break
        try:
            with open(f"/proc/{pid}/task/{pid}/children") as f:
                stack.extend(int(x) for x in f.read().split())
        except FileNotFoundError:
            pass
    return total


def kill_tree(root: int) -> None:
    try:
        os.killpg(os.getpgid(root), signal.SIGKILL)
    except ProcessLookupError:
        pass


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("target")
    ap.add_argument("--max-rss-gb", type=float, default=8.0)
    ap.add_argument("--timeout", type=int, default=90)
    args = ap.parse_args()
    cap = int(args.max_rss_gb * 1024 * 1024)
    proc = subprocess.Popen(
        ["lake", "build", args.target],
        start_new_session=True,
    )
    start = time.time()
    peak = 0
    reason = None
    while True:
        rc = proc.poll()
        rss = tree_rss_kb(proc.pid)
        peak = max(peak, rss)
        elapsed = time.time() - start
        if rss > cap:
            reason = f"rss {rss/1024/1024:.2f} GiB > {args.max_rss_gb} GiB"
            kill_tree(proc.pid)
            proc.wait()
            print(f"SAFE_BUILD kill: {reason} peak_rss_kb={peak} elapsed={elapsed:.1f}s", file=sys.stderr)
            return 137
        if elapsed > args.timeout:
            reason = f"timeout {args.timeout}s"
            kill_tree(proc.pid)
            proc.wait()
            print(f"SAFE_BUILD kill: {reason} peak_rss_kb={peak} elapsed={elapsed:.1f}s", file=sys.stderr)
            return 124
        if rc is not None:
            print(f"SAFE_BUILD done: rc={rc} peak_rss_kb={peak} elapsed={elapsed:.1f}s")
            return rc
        time.sleep(0.4)


if __name__ == "__main__":
    raise SystemExit(main())
