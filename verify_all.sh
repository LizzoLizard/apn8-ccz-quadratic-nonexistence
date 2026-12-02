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
$CC -O3 -pthread "$ROOT/verify_c/05d_profile530_nonnormalizable_bijections.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/05d"
$CC -O3 -pthread "$ROOT/verify_c/06v2_profile_440_branch12_cpu.c" -o "$BUILD_DIR/06v2"
$CC -O3 -pthread "$ROOT/verify_c/12_profile_440_branch2_rank4_ext.c" -o "$BUILD_DIR/12"
$CC -O3 "$ROOT/verify_c/14_dim5_caseA_nullity5.c" -o "$BUILD_DIR/14"
$CC -O3 "$ROOT/verify_c/15_profile440_branch_split.c" -o "$BUILD_DIR/15"
$CC -O3 "$ROOT/verify_c/17_branch1_caseI_orbit_classification.c" -o "$BUILD_DIR/17"
$CC -O3 "$ROOT/verify_c/18_dim5_VB_stabilizer.c" -o "$BUILD_DIR/18"
$CC -O3 -pthread "$ROOT/verify_c/19_symmetry_audit_06v2.c" -o "$BUILD_DIR/19"
$CC -O3 -pthread "$ROOT/verify_c/21_profile_440_branch3_delta_cpu.c" -I"$ROOT/verify_c" -o "$BUILD_DIR/21"
echo "  All C verifiers compiled cleanly."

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
echo "--- Profile (5,3,0): the 3 non-normalizable valid bijection classes (05d) + class census ---"
"$BUILD_DIR/05d" | tail -n 1
python3 -I "$ROOT/verify_c/16_profile530_sigma_classes.py" | tail -n 1
echo "--- Independent re-derivations: Case A nullity, Stab(V_B), branch split, 17 Case I orbits ---"
"$BUILD_DIR/14" | tail -n 2
"$BUILD_DIR/18"
"$BUILD_DIR/15" | tail -n 3
"$BUILD_DIR/17" | grep -E "SUMMARY|ORB9"
echo "--- Symmetry audit of the Aut-orbit reduction (ORB9[0], Alt3[0]) ---"
"$BUILD_DIR/19" orb9 0 1 | grep AUDIT
"$BUILD_DIR/19" alt3 0 1 | grep AUDIT
echo "--- Branch 3 remaining sub-case: coverage of the 283 shard logs, class-0 work census, derivative-test oracle on 3 orbits ---"
python3 -I "$ROOT/verify_c/21_branch3_coverage_check.py" "$ROOT"/logs/21_branch3_delta/pilot/*.log "$ROOT"/logs/21_branch3_delta/production/*.log
BRANCH3_LIST=1 BRANCH3_DELTA=1 "$BUILD_DIR/21" 0 1 | grep WORK
ORACLE=1 BRANCH3_DELTA=1 "$BUILD_DIR/21" 0 1 0 3 | grep -E "ORACLE|MISMATCH"
echo "--- Profile (5,5,2): All 6 Stab(V_B) orbits (830 subspaces, 260,075,520 C_2 bijections) ---"
"$BUILD_DIR/04_profile_552_exhaust" | tail -n 6

if [ "${FULL_REPLAY:-0}" = "1" ]; then
  echo ""
  echo "=== [optional] FULL_REPLAY=1: (4,4,0) Branch 1 ORB9[0] and Branch 2 Alt3[0..3] CPU exhaustions (06) ==="
  NTHR="${NTHR:-$( (command -v nproc >/dev/null && nproc) || sysctl -n hw.ncpu)}"
  "$BUILD_DIR/06_profile_440_branch12_cpu" orb9 0 "$NTHR" | grep "DONE"
  for i in 0 1 2 3; do "$BUILD_DIR/06_profile_440_branch12_cpu" alt3 "$i" "$NTHR" | grep "DONE"; done
  "$BUILD_DIR/06v2" orb9 9 "$NTHR" | grep "DONE"
  for i in 0 1 2 3; do "$BUILD_DIR/12" alt3 "$i" "$NTHR" | grep "DONE"; done
  BRANCH3_DELTA=1 "$BUILD_DIR/21" 0 "$NTHR" 24 240 | grep "DONE"   # compare logs/21_branch3_delta/production/cpu-delta-ci0-24-264.log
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
