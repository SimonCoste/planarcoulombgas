#!/usr/bin/env python3
"""Prepend Lean 4 `module` / `public import` / `public section` to project sources."""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
SKIP_NAMES = {"lakefile.lean"}


def transform(text: str) -> str | None:
    if text.lstrip().startswith("module"):
        return None
    lines = text.splitlines(keepends=True)
    i = 0
    prelude: list[str] = []
    imports: list[str] = []
    while i < len(lines):
        raw = lines[i]
        stripped = raw.strip()
        if stripped == "" and not imports:
            prelude.append(raw)
            i += 1
            continue
        if stripped.startswith("import "):
            imports.append("public " + raw if not stripped.startswith("public import ") else raw)
            i += 1
            continue
        if stripped.startswith("public import "):
            imports.append(raw)
            i += 1
            continue
        break
    if not imports:
        return None
    rest = lines[i:]
    out: list[str] = ["module\n", "\n"]
    out.extend(imports)
    if not rest or rest[0].strip() != "":
        out.append("\n")
    else:
        out.append(rest[0])
        rest = rest[1:]
    out.append("public section\n")
    if rest and rest[0].strip() != "":
        out.append("\n")
    out.extend(rest)
    if text.endswith("\n") and (not out or not out[-1].endswith("\n")):
        out.append("\n")
    return "".join(out)


def main() -> int:
    changed = 0
    skipped = 0
    for path in sorted(ROOT.rglob("*.lean")):
        if ".lake" in path.parts or path.name in SKIP_NAMES:
            continue
        original = path.read_text()
        updated = transform(original)
        if updated is None:
            skipped += 1
            continue
        path.write_text(updated)
        changed += 1
        print(path.relative_to(ROOT))
    print(f"updated={changed} already_module_or_no_imports={skipped}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
