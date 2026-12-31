#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"
BIN_O0="certify_o0"
BIN_O2="certify_o2"
BIN_UB="certify_ubsan"

gcc $FLAGS -O0 certify_star_minimax.c -o "$BIN_O0"
gcc $FLAGS -O2 certify_star_minimax.c -o "$BIN_O2"
SAN_FLAGS="-O1 -fsanitize=undefined"
if [ "$(ulimit -v)" = "unlimited" ]; then
  SAN_FLAGS="-O1 -fsanitize=undefined,address"
fi
gcc $FLAGS $SAN_FLAGS certify_star_minimax.c -o "$BIN_UB"

FMA_O0=$(objdump -d "$BIN_O0" | grep -Eic '\bv?fn?m(add|sub)' || true)
FMA_O2=$(objdump -d "$BIN_O2" | grep -Eic '\bv?fn?m(add|sub)' || true)

OUT_O0=$(./"$BIN_O0" --selftest)
OUT_O2=$(./"$BIN_O2" --selftest)
OUT_UB=$(./"$BIN_UB" --selftest)

H_O0=$(printf '%s\n' "$OUT_O0" | sha256sum | awk '{print $1}')
H_O2=$(printf '%s\n' "$OUT_O2" | sha256sum | awk '{print $1}')
H_UB=$(printf '%s\n' "$OUT_UB" | sha256sum | awk '{print $1}')

echo "FMA_O0=$FMA_O0 FMA_O2=$FMA_O2"
echo "sha256 (-O0): $H_O0"
echo "sha256 (-O2): $H_O2"
echo "sha256 (-O1 UBSan): $H_UB"

if [ "$FMA_O0" -ne 0 ] || [ "$FMA_O2" -ne 0 ]; then
  echo "FAIL: non-zero FMA instruction count detected" >&2
  exit 1
fi
if [ "$H_O0" != "$H_O2" ] || [ "$H_O0" != "$H_UB" ]; then
  echo "FAIL: binary output digest mismatch between O0, O2, and UBSan" >&2
  exit 1
fi

echo "FMA=0 -O0 == -O2 == UBSan (byte-identical digest: $H_O0)"
printf '%s\n' "$OUT_O0"
rm -f "$BIN_O0" "$BIN_O2" "$BIN_UB"
