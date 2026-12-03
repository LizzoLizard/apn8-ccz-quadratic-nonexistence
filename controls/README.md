# Controls and cross-checks outside the v1.1.0 archive

These files come from the development workspace in which the v1.1.0 verifiers were written. Each one supports a statement in the Computational Verification Supplement.

| File | What it shows | Replay |
| --- | --- | --- |
| `tier3_alt3f4_kill_probe.py`, `tier3_alt3f4_kill_probe.log` | On PG(1,4) = F_4^2, the partition condition tested by `02`/`03` (each line is the zero line of exactly one of `B1`, `B2`, `B1+B2`, which is invertible on the other two) has 67,680 non-monochromatic solutions `(B1, B2)` among pairs of 4x4 matrices over F_2, and 2,688 monochromatic ones. The condition is therefore satisfiable in the smaller geometry. | `python3 -I tier3_alt3f4_kill_probe.py` (about one minute) |
| `tier3_552_posctrl_autopsy.c`, `tier3_552_posctrl_autopsy.log` | For the (5,5,2) search of `04`: a program built on the same kernel and linear-system routines (`compute_ker_all`, `solve_15var`, `reduce_nullspace_on_rk2`) enumerates the second-side blocks. With the first-side kernel constraint removed it finds 12,080 and 6,528 self-disjoint `W_2` blocks for five quadruples of each type (2,2,2) and (2,4,4). With the constraint restored, none survive. | `cc -O2 -I <release>/verify_c tier3_552_posctrl_autopsy.c -o pc && ./pc` (uses `case_b_830.h` from the release) |
| `branch3_alt3_0_cpu_08_m5_partial.log` | CPU verifier `08_profile_440_branch3_cpu.c` on the first Alt3 template, orbits 0 to 120 (Apple M5, 10 threads). | `08_profile_440_branch3_cpu 0 10` (class 0, 10 threads, all 823 orbits; the log stops after 120) |
| `branch3_alt3_0_t4_09_partial.log` | CUDA verifier `09` on a T4, the same template, orbits 0 to 375. | as in the supplement |
| `compare_alt3_0_checkpoints.py`, `compare_alt3_0_checkpoints.log` | The cumulative counters `3D_B`, `3D_A`, their maxima and `4D_ANY` agree with `logs/branch3_a100_COMPLETE.log` at every shared checkpoint: 2 for the CPU and 15 for the T4. | `python3 -I compare_alt3_0_checkpoints.py <release>/logs/branch3_a100_COMPLETE.log branch3_alt3_0_cpu_08_m5_partial.log branch3_alt3_0_t4_09_partial.log` |
