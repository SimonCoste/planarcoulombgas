#!/usr/bin/env python3
"""Compile one Lean source file with RSS and wall-time caps."""
from __future__ import annotations

import argparse
import os
import signal
import subprocess
import sys
import time


def lean_rss_kb() -> int:
    try:
        out = subprocess.check_output(["ps", "-C", "lean", "-o", "rss="], text=True)
    except subprocess.CalledProcessError:
        return 0
    total = 0
    for tok in out.split():
        try:
            total += int(tok)
        except ValueError:
            pass
    return total


def olean_for(src: str) -> str | None:
    """Lake library modules live under Hyperu/; write oleans so later files can import them."""
    rel = src.replace("\\", "/")
    if rel.startswith("./"):
        rel = rel[2:]
    if not rel.startswith("Hyperu/") or not rel.endswith(".lean"):
        return None
    out = os.path.join(".lake", "build", "lib", "lean", rel[:-5] + ".olean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--max-rss-gb", type=float, default=8.0)
    ap.add_argument("--timeout", type=int, default=90)
    args = ap.parse_args()
    cap = int(args.max_rss_gb * 1024 * 1024)
    cmd = ["lake", "env", "lean", args.file]
    olean = olean_for(args.file)
    if olean:
        cmd.extend(["-o", olean])
    proc = subprocess.Popen(
        cmd,
        start_new_session=True,
    )
    start = time.time()
    peak = 0
    while True:
        rc = proc.poll()
        rss = lean_rss_kb()
        peak = max(peak, rss)
        elapsed = time.time() - start
        if rss > cap:
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
            print(
                f"SAFE_LEAN kill: rss {rss/1024/1024:.2f} GiB > {args.max_rss_gb} "
                f"peak_kb={peak} elapsed={elapsed:.1f}s",
                file=sys.stderr,
            )
            return 137
        if elapsed > args.timeout:
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
            print(
                f"SAFE_LEAN kill: timeout {args.timeout}s peak_kb={peak} elapsed={elapsed:.1f}s",
                file=sys.stderr,
            )
            return 124
        if rc is not None:
            print(f"SAFE_LEAN done: rc={rc} peak_rss_kb={peak} elapsed={elapsed:.1f}s")
            return rc
        time.sleep(0.5)


if __name__ == "__main__":
    raise SystemExit(main())
