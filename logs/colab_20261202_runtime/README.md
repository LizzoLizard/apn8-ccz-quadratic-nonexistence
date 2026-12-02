# APN8 (4,4,0) Colab replay

This bundle records seven requested replays of the published
`apn8-ccz-quadratic-nonexistence` release at
`814c919215be2433978f88f994082705cd8b104d`. The nested source ZIP is a
Git archive of that revision. It includes the original paper, Lean
files, solver sources, and previously published logs.

`DONE.txt` contains the new validated completion lines. `STATUS.txt`
records coverage and exit status. `logs/` holds the new per-orbit
solver output. `runtime/` records the actual hardware, compiler,
commands, and worker exit status.

| Branch | Solver | Cases |
| --- | --- | --- |
| 1 | `07_profile_440_branch1_cuda.cu` | ORB9[1], ORB9[2], ORB9[3], ORB9[8] |
| 2 | `06_profile_440_branch12_cpu.c` | Alt3[1], Alt3[2], Alt3[3] |

Validation requires full enumeration and `4D_ANY=0` for each case.
CUDA runs also require a zero overflow counter. These runs reproduce
the released solver's search. The proof that the solver's filters are
necessary requires separate mathematical justification.

Branch 1 used a Tesla T4 after Colab returned HTTP 503 for A100 and
L4 allocation. Branch 2 used a high-RAM CPU runtime with eight threads.
The replays ran concurrently on named Colab sessions so the raw logs
could be copied to the Mac before releasing the runtimes.

## Replay

For a fresh replay, copy the scripts, this README, and the nested
source ZIP to a new directory. Run the following with the Google Colab
CLI signed in.

```sh
mkdir -p logs runtime
colab new -s apn8-b1-20261202 --gpu A100
colab new -s apn8-b2-20261202 --high-mem
colab upload -s apn8-b1-20261202 replay.py /content/replay.py
colab upload -s apn8-b1-20261202 b1_gpu.py /content/b1_gpu.py
colab exec -s apn8-b1-20261202 --env APN8_BRANCH=b1 -f launch.py
colab upload -s apn8-b2-20261202 replay.py /content/replay.py
colab upload -s apn8-b2-20261202 b2_cpu.py /content/b2_cpu.py
colab exec -s apn8-b2-20261202 --env APN8_BRANCH=b2 -f launch.py
python3 collect.py --watch
```

L4 and T4 are alternatives for Branch 1 when A100 is unavailable.
Branch 2 uses the CPUs available to its process. The two detached
workers can run concurrently. Collect the logs before stopping the
sessions with `colab stop -s <name>`.
