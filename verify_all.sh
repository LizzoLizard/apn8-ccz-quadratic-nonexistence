#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"

echo "=== [1/4] Verifying Lean 4.15.0 Comparator + all 10 Pure-Init modules ==="
LEAN_BIN="$LEAN_BIN" "$ROOT/lean/check_comparator.sh"

echo ""
echo "=== [2/4] Compiling C verifiers (standard gcc/clang -O3 -pthread) ==="
if [ -z "${CC:-}" ]; then
  if command -v clang >/dev/null 2>&1; then CC=clang; else CC=gcc; fi
fi
BUILD_DIR="$ROOT/.build"
mkdir -p "$BUILD_DIR"
$CC -O3 "$ROOT/verify_c/01_dim6_classify_alt6.c" -o "$BUILD_DIR/01_dim6_classify_alt6"
$CC -O3 -pthread "$ROOT/verify_c/02_dim6_exhaust_non_alt3.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/02_dim6_exhaust_non_alt3"
$CC -O3 -pthread "$ROOT/verify_c/03_dim6_exhaust_alt3.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/03_dim6_exhaust_alt3"
$CC -O3 -pthread "$ROOT/verify_c/04_profile_552_exhaust.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/04_profile_552_exhaust"
$CC -O3 "$ROOT/verify_c/05a_profile_530_altQ_5orbits.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/05a_profile_530_altQ_5orbits"
$CC -O3 "$ROOT/verify_c/05b_profile_530_sid140_and_24bijs.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/05b_profile_530_sid140_and_24bijs"
$CC -O3 -pthread "$ROOT/verify_c/05c_profile_530_nonlin12_6orbits.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/05c_profile_530_nonlin12_6orbits"
$CC -O3 -pthread "$ROOT/verify_c/06_profile_440_branch12_cpu.c" -o "$BUILD_DIR/06_profile_440_branch12_cpu"
$CC -O3 -pthread "$ROOT/verify_c/08_profile_440_branch3_cpu.c" -o "$BUILD_DIR/08_profile_440_branch3_cpu"
$CC -O3 "$ROOT/verify_c/10_posctrl_6bit_kim.c" -o "$BUILD_DIR/10_posctrl_6bit_kim"
$CC -O3 "$ROOT/verify_c/11_dim5_caseAB_exhaustive.c" -o "$BUILD_DIR/11_dim5_caseAB_exhaustive"
echo "  All 11 C verifiers compiled cleanly."

echo ""
echo "=== [3/4] Running fast deterministic C verifications + 6-bit positive control ==="
echo "--- 6-bit Kim (3,3,0) positive control ---"
"$BUILD_DIR/10_posctrl_6bit_kim" | tail -n 3
echo "--- Profile dim(W_1) = 6: Alt_6(F_2) 6D constant-rank-4 classification ---"
"$BUILD_DIR/01_dim6_classify_alt6" | tail -n 5
echo "--- d1 = 5: Case A/B exhaustiveness over all 109,221,651 5D subspaces of Alt_5(F_2) ---"
"$BUILD_DIR/11_dim5_caseAB_exhaustive"
echo "--- Profile (5,3,0): All 6 Stab(V_B) orbits x all 13 valid bijections ---"
"$BUILD_DIR/05a_profile_530_altQ_5orbits" | tail -n 6
"$BUILD_DIR/05b_profile_530_sid140_and_24bijs" | tail -n 6
"$BUILD_DIR/05c_profile_530_nonlin12_6orbits" | tail -n 8
echo "--- Profile (5,5,2): All 6 Stab(V_B) orbits (830 subspaces, 260,075,520 C_2 bijections) ---"
"$BUILD_DIR/04_profile_552_exhaust" | tail -n 6

if [ "${FULL_REPLAY:-0}" = "1" ]; then
  echo ""
  echo "=== [optional] FULL_REPLAY=1: (4,4,0) Branch 1 ORB9[0] and Branch 2 Alt3[0..3] CPU exhaustions (06) ==="
  NTHR="${NTHR:-$( (command -v nproc >/dev/null && nproc) || sysctl -n hw.ncpu)}"
  "$BUILD_DIR/06_profile_440_branch12_cpu" orb9 0 "$NTHR" | grep "DONE"
  for i in 0 1 2 3; do "$BUILD_DIR/06_profile_440_branch12_cpu" alt3 "$i" "$NTHR" | grep "DONE"; done
fi

echo ""
echo "=== [4/4] Verifying SHA-256 digests of archived full exhaustion logs ==="
if [ -f "$ROOT/SHA256SUMS.txt" ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c SHA256SUMS.txt)
  else
    (cd "$ROOT" && shasum -a 256 -c SHA256SUMS.txt)
  fi
fi

echo ""
echo "ALL CHECKS PASSED."
echo "For the 06 CPU replays (~30+ min): FULL_REPLAY=1 ./verify_all.sh"
echo "For full multi-hour GPU replays of (4,4,0) Branch 1 Sig #2 and Branch 3 (Alt_3, Alt_3):"
echo "  nvcc -O3 verify_c/07_profile_440_branch1_cuda.cu -o 07_branch1_cuda"
echo "  nvcc -O3 verify_c/09_profile_440_branch3_cuda.cu -o 09_branch3_cuda"
