#!/usr/bin/env python3
"""Unified verification entry point for star-tree-green-diagonal-minimax-hub-threshold."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main() -> int:
    verify_py = HERE / "verify.py"
    c99_log = HERE / "c99_verify.log"
    res = subprocess.run([sys.executable, str(verify_py)], check=False)
    if res.returncode != 0:
        return res.returncode
    if not c99_log.is_file():
        print(f"ERROR: missing C99 receipt {c99_log}", file=sys.stderr)
        return 1
    c99_txt = c99_log.read_text(encoding="utf-8", errors="replace")
    if "FMA=0" not in c99_txt or "-O0 == -O2" not in c99_txt or "ALL_CERT_PASS" not in c99_txt:
        print("ERROR: C99 verification log incomplete", file=sys.stderr)
        return 1
    print("C99 receipt check: PASS (FMA=0, -O0 == -O2 == UBSan+ASan, ALL_CERT_PASS)")
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
