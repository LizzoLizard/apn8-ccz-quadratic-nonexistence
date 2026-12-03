# Nonexistence of 8-Bit APN Permutations CCZ-Equivalent to Quadratic Functions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772549.svg)](https://doi.org/10.5281/zenodo.24772549)
[![CI](https://github.com/LizzoLizard/apn8-ccz-quadratic-nonexistence/actions/workflows/lean.yml/badge.svg)](https://github.com/LizzoLizard/apn8-ccz-quadratic-nonexistence/actions/workflows/lean.yml)

**Author:** Daniel Ayomide Shittu (Rowan University) · **Project page & PDF:** https://lizzolizard.github.io/apn8-ccz-quadratic-nonexistence/ · **Zenodo Archive (v1.2.0):** https://doi.org/10.5281/zenodo.24772549 (Concept DOI: https://doi.org/10.5281/zenodo.24730439)

This repository contains the complete formalization (`formalization.yaml` + `leanprover/comparator` Challenge/Solution suite), deterministic C/CUDA reproducibility suite, archived exhaustion logs, and manuscript proving:

> **Main Theorem.** *No quadratic APN function $F : \mathbb{F}_2^8 \to \mathbb{F}_2^8$ is CCZ-equivalent to a permutation of $\mathbb{F}_2^8$.*

The proof requires **zero symmetry assumptions**, **zero nonlinearity assumptions**, and **zero random sampling**. It reduces the existence of an 8-bit CCZ-quadratic APN permutation to complementary $8$-dimensional Walsh-zero subspaces $Z_1 \oplus Z_2 = \mathbb{F}_2^{16}$, classifies every surviving projection profile $(d_1, d_2, d_\cap) = (\dim W_1, \dim W_2, \dim(W_1 \cap W_2))$, kernel-checks the core finite lemmas and projective covering bounds the reductions use in standalone zero-Mathlib Lean 4.15.0 (subspace classifications and orbit counts are certified by the C verifiers and independently re-derived), and exhausts the surviving finite branches with positive-controlled C and CUDA verifiers.

> **v1.2.0 (2026-12-03).** The manuscript is rewritten as a conventional mathematical paper (`paper/manuscript.tex`, `paper/paper.pdf`) with six figures, four appendices and a Computational Verification Supplement (`paper/computational-verification.pdf`). New audit scripts `paper/audit_case_b_830.py` and `paper/audit_alt3_orbits.py` independently regenerate the 830 mixed-column three-spaces and the 448 normalized $\mathrm{Alt}_3$ spaces. `controls/` adds the PG(1,4) and `(5,5,2)` positive controls and the Alt3[0] CPU/T4/A100 checkpoint comparison. In `lean/Challenge.lean` and `lean/Solution.lean` the `(5,5,2)` arithmetic clause now lists the true orbit sizes `20 + 120 + 120 + 120 + 360 + 90 = 830`; the comparator passes all 12 theorems. Verifiers and logs are unchanged. The v1.1.0 manuscript is kept in `paper/v1.1.0/`.
>
> **v1.1.0 (2026-12-02).** Complete unconditional closure including the full Branch 3 $(\mathrm{Alt}_3,\mathrm{Alt}_3)$ rank-4 and relaxed Pass-1 extension (`63,577` automorphism orbits, `verify_c/21`, `logs/21_branch3_delta/`, with brute-force oracle cross-checks and 8 exact shard replays), the Branch 2 rank-4 extension (`3,986` orbits, `verify_c/12`), the 3 non-normalizable `(5,3,0)` bijection classes (`verify_c/05d`), direct `ORB9[9]` exhaustion (`verify_c/06v2`), and independent internal re-derivations of all key classifications (`verify_c/14..20`).

## Directory Layout

- `formalization.yaml` — Machine-readable formalization metadata (`mathlib-initiative/formalization.yaml` schema `v0.4`), documenting exact scope, axioms, fidelity, and alignment.
- `LICENSE` — MIT License.
- `paper/` — The manuscript (`manuscript.tex` with `figures.tex`, `appendices.tex`, `references.tex`, `preamble.tex`; compiled as `paper.pdf`), the Computational Verification Supplement (`computational-verification.tex`/`.pdf`), the audit scripts (`python3 paper/audit_case_b_830.py verify_c/case_b_830.h`, `python3 paper/audit_alt3_orbits.py`), `REVISION_NOTES.md`, and the v1.1.0 manuscript in `v1.1.0/`. Build with `tectonic manuscript.tex` inside `paper/`.
- `controls/` — Positive controls and cross-checks cited by the supplement, with a README and `SHA256SUMS`.
- `lean/` — Comparator-verified Pure-`Init` Lean 4.15.0 formalization (**zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero `set_option`**, **zero custom axioms**):
  - `ChallengeDefs.lean` — Zero-import textbook definitions and explicit finite exhaustion hypotheses (trusted base).
  - `Challenge.lean` — Comparator specification (`12` flagship theorems: `11` unconditional + `1` explicit master reduction; imports only `ChallengeDefs`).
  - `Solution.lean` — Complete zero-`sorry` proof of all `12` Challenge theorems bridging `ChallengeDefs` to `src/`.
  - `comparator.json`, `config.json`, `check_comparator.sh`, `lakefile.toml`, `lean-toolchain` — `leanprover/comparator` configuration and automated trusted-base + kernel AST + axiom checker.
  - `src/` — **10 standalone Pure-`Init` Lean 4.15.0 proof modules** (`56` exported kernel-verified theorems):
    1. `Alt4PfaffianAndTransversal.lean` — Hyperbolic Pfaffian singularity on $\mathrm{Alt}_4(\mathbb{F}_2)$ (`35` rank-2, `28` rank-4), non-degenerate polarization $\implies \dim S \le 3$, and $4\mathrm{D}$ transversal isotropicity.
    2. `ComplementaryWalshZeroFlats.lean` — Universal $d_\cap \neq 1$ exclusion, exact 5 surviving profiles `{(6,2,0), (6,4,2), (5,5,2), (5,3,0), (4,4,0)}`, `(4,4,0)` block rigidity, `(6,2,0)` full-rank law, and $d_\cap = 2$ common row space + unique alternating $\varphi$.
    3. `OddBlockAndGL2Lines.lean` — `(5,3,0)` maximal rank-4 law, $\mathrm{GL}_2(\mathbb{F}_2)$ affine-line classification (zero $2\mathrm{D}$ planes), quartic inverse bound for `(6,2,0)`, and $16 \mid W_P$.
    4. `Dim6Elimination.lean` — $\dim W_1 = 6$ forced $6\mathrm{D}$ constant-rank-4 subspace of $\mathrm{Alt}_6(\mathbb{F}_2)$, Schur-complement semibentness, $63 \times 3 = 189 > 63$ Branch 0/1 pigeonhole, $C$-block $2 \times 2$ rigidity, and Chevalley–Warning odd-zero parity on $\mathrm{PG}(2,4)$.
    5. `Dim5Alt5Rigidity.lean` — $\dim W_1 = 5$ triviality of $\ker(A_1)$ on $\mathbb{F}_2^8$, Case A nullity-5 algebraic elimination, and Case B canonical subspace $V_B$ verification.
    6. `Profile552Elimination.lean` — `(5,5,2)` kernel-bijection linearity on $W_0$, exact $868$ Case-B subspaces & $6$-orbit $830$-subspace partition, and reduction to $d_\cap = 0$.
    7. `Profile530And440Reduction.lean` — `(5,3,0)` complete $512$-map $R_w$ dichotomy ($\mathrm{rk}(R) \in \{0, 3\}$), all-$24$ bijection audit (`11` dead, `13` valid), and `(4,4,0)` pigeonhole elimination of $3/5$ $\mathrm{Alt}_4$ singular types leaving strictly `{(0,0), (Alt_3, 0), (Alt_3, Alt_3)}`.
    8. `Profile440NineOrbitsAndAlt3.lean` — Exact kernel verification of all $9$ $\mathrm{GL}_4(\mathbb{F}_2)^3$ Case I orbit representatives (`ORB9[0..8]`), all $9$ $\mathrm{Alt}_3$ orbits (4 classes) knife-edge $\mathrm{rk}(D_{(a,0)} F_1) = 3$ lock, and $6\mathrm{D}$ $\mathrm{Sol}(M)$ basis.
    9. `PG32CoveringAndShear.lean` — Exact $\mathrm{PG}(3,2)$ hyperplane averaging ($S \ge 170 \implies \exists H_3 \ge 80$), $\mathrm{PG}(2,2)$ Fano max-cap $= 4$ & zero-gap 3-case covering, $4\mathrm{D}$ coset pigeonhole ($s_7 \le 88 \implies \exists c_8$ with $\mathrm{net} \ge 12$), and full-rank-$16$ shear across all $9$ `ORB9` orbits.
    10. `Branch3DecompositionAndAccounting.lean` — Branch 3 $(\mathrm{Alt}_3, \mathrm{Alt}_3)$ Case A ($\ge 82$, $p_1 \ge 24 \wedge p_2 \ge 20$) & Case B ($\ge 80$) zero-gap covering, $35$-bucket rank-2 incidence ($15 \times 7 = 35 \times 3 = 105$), and exact arithmetic accounting of the completed exhaustions.
- `verify_c/` — Self-contained C and CUDA exact exhaustions + positive controls (including 6-bit Kim/Dillon `(3,3,0)` positive control and bit-exact CPU reference ports of both CUDA kernels).
- `logs/` — Archived complete exhaustion logs with SHA-256 checksums in `SHA256SUMS.txt`.
- `verify_all.sh` — Single-command verification script for Lean 4.15.0 Comparator, fast C exhaustions, positive controls, and SHA-256 digests.

## Quick Verification

```bash
chmod +x verify_all.sh lean/check_comparator.sh
LEAN_BIN=lean ./verify_all.sh
```

Or run the Lean Comparator check alone:

```bash
LEAN_BIN=lean ./lean/check_comparator.sh
```
