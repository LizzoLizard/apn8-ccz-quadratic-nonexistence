/-
  ChallengeDefs.lean — Zero-import, self-contained textbook definitions for the
  unconditional nonexistence of 8-bit APN permutations CCZ-equivalent to quadratic functions.

  Trusted base for `leanprover/comparator`: pure Lean 4.15.0 core (`Init`) only —
  zero Mathlib, zero imports from any proof module. Every definition below can be
  audited in under a minute.
-/

namespace APN8QuadChallenge

/-! ## Elementary F_2^n vector-space and alternating-form primitives -/

/-- Boolean vectors `F_2^n`, represented as standard functions `Fin n → Bool`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Inner product modulo 2 on `F_2^4` packed into low 4 bits of a `Nat`. -/
def dot4 (a b : Nat) : Nat :=
  let x := a &&& b
  ((x &&& 1) ^^^ ((x >>> 1) &&& 1) ^^^ ((x >>> 2) &&& 1) ^^^ ((x >>> 3) &&& 1)) &&& 1

/-- Extract bit `k` of a natural number as `0` or `1`. -/
def bitAt (m k : Nat) : Nat := (m >>> k) &&& 1

/-- Standard 6-bit encoding of an alternating 4×4 matrix `A ∈ Alt_4(F_2)`:
    bits `(0..5)` correspond to `(a01, a02, a03, a12, a13, a23)`. -/
def alt4Pfaffian (m : Nat) : Nat :=
  let a01 := bitAt m 0
  let a02 := bitAt m 1
  let a03 := bitAt m 2
  let a12 := bitAt m 3
  let a13 := bitAt m 4
  let a23 := bitAt m 5
  (a01 &&& a23) ^^^ (a02 &&& a13) ^^^ (a03 &&& a12)

/-- Polarization bilinear form `B_Pf(u, v) = Pf(u ⊕ v) ⊕ Pf(u) ⊕ Pf(v)` on `Alt_4(F_2) ≅ F_2^6`. -/
def alt4PfaffianBilinear (u v : Nat) : Nat :=
  alt4Pfaffian (u ^^^ v) ^^^ alt4Pfaffian u ^^^ alt4Pfaffian v

/-- Row-image `A · x` of `A ∈ Alt_4(F_2)` on `x ∈ F_2^4` (4-bit encoding). -/
def alt4MulVec (m x : Nat) : Nat :=
  let x0 := bitAt x 0; let x1 := bitAt x 1; let x2 := bitAt x 2; let x3 := bitAt x 3
  let a01 := bitAt m 0; let a02 := bitAt m 1; let a03 := bitAt m 2
  let a12 := bitAt m 3; let a13 := bitAt m 4; let a23 := bitAt m 5
  let r0 := (a01 &&& x1) ^^^ (a02 &&& x2) ^^^ (a03 &&& x3)
  let r1 := (a01 &&& x0) ^^^ (a12 &&& x2) ^^^ (a13 &&& x3)
  let r2 := (a02 &&& x0) ^^^ (a12 &&& x1) ^^^ (a23 &&& x3)
  let r3 := (a03 &&& x0) ^^^ (a13 &&& x1) ^^^ (a23 &&& x2)
  r0 ||| (r1 <<< 1) ||| (r2 <<< 2) ||| (r3 <<< 3)

/-- `A ∈ Alt_4(F_2)` is singular iff there exists a nonzero `x ∈ F_2^4` with `A x = 0`. -/
def alt4IsSingular (m : Nat) : Bool :=
  (List.range 15).any fun i => alt4MulVec m (i + 1) == 0

/-- Number of nonzero kernel vectors of `A ∈ Alt_4(F_2)`. -/
def alt4KerSize (m : Nat) : Nat :=
  ((List.range 15).filter fun i => alt4MulVec m (i + 1) == 0).length

/-! ## Complementary Walsh-zero flat profiles in F_2^8 -/

/-- A complementary Walsh-zero flat profile `(d₁, d₂, d∩)` for an 8-bit CCZ-quadratic APN
    permutation satisfies:
    - ordered dimensions `d₁ ≥ d₂ ≥ 1` with `d∩ ≤ d₂`,
    - complementary sum `d₁ + d₂ - d∩ = 8`,
    - no 1D intersection (`d∩ ≠ 1`),
    - APN Walsh-zero union budget `(2^d₁ - 1) + (2^d₂ - 1) - (2^d∩ - 1) ≤ 85`. -/
def AdmissibleFlatProfile (d1 d2 dcap : Nat) : Prop :=
  d1 ≥ d2 ∧ d2 ≥ 1 ∧ dcap ≤ d2 ∧ d1 + d2 = 8 + dcap ∧ dcap ≠ 1 ∧
  (2 ^ d1 - 1) + (2 ^ d2 - 1) - (2 ^ dcap - 1) ≤ 85

/-- The five singular subspace isomorphism types of `Alt_4(F_2)` (max dim 3). -/
inductive Alt4SingularType where
  | zero     -- `{0}` (dim 0)
  | alt3     -- `Alt_3(V_3)` (dim 3, all nonzero kernels in a fixed hyperplane `V_3`)
  | star3    -- `Star_3(e_0)` (dim 3, 14 non-kernel components into 7 vectors of `e_0^⊥ \ {0}`)
  | star2    -- 2D star (dim 2, 12 non-kernel components into 7 vectors)
  | line1D   -- 1D rank-2 subspace (dim 1, 8 non-kernel components into 3 vectors of `V_2 \ {0}`)
  deriving DecidableEq, Repr

/-- Pigeonhole admissibility of an `Alt_4(F_2)` singular subspace type inside profile `(4, 4, 0)`:
    the number of non-kernel components must not exceed the size of the target kernel locus. -/
def Alt4TypeAdmissible : Alt4SingularType → Prop
  | .zero   => True
  | .alt3   => True
  | .star3  => 14 ≤ 7
  | .star2  => 12 ≤ 7
  | .line1D => 8 ≤ 3

/-- The three symmetry-reduced branches of the unique surviving profile `(4, 4, 0)`. -/
inductive Profile440Branch where
  | branch1_zero_zero   -- `(A₁|_{W₁}, A₂|_{W₂}) = (0, 0)`
  | branch2_alt3_zero   -- `(A₁|_{W₁}, A₂|_{W₂}) = (Alt₃, 0)` (or symmetric `(0, Alt₃)`)
  | branch3_alt3_alt3   -- `(A₁|_{W₁}, A₂|_{W₂}) = (Alt₃, Alt₃)`
  deriving DecidableEq, Repr

/-! ## Projective geometry primitives: PG(3, 2) and Fano plane PG(2, 2) -/

/-- Number of hyperplanes of `PG(3, 2)` containing a nonzero point `v ∈ {1..15}`. -/
def pg32HypsContaining (v : Nat) : Nat :=
  (List.range 15).foldl (fun acc i => if dot4 (i + 1) v == 0 then acc + 1 else acc) 0

/-- The 7 lines of the Fano plane `PG(2, 2)` encoded as 7-bit masks over `{0..6}` (`v ∈ 1..7`). -/
def fanoLines : List Nat :=
  [0x07, 0x19, 0x2a, 0x4c, 0x34, 0x52, 0x61]

/-- 7-bit population count. -/
def popcnt7 (m : Nat) : Nat :=
  bitAt m 0 + bitAt m 1 + bitAt m 2 + bitAt m 3 + bitAt m 4 + bitAt m 5 + bitAt m 6

/-- Whether a subset `mask ⊆ PG(2, 2)` contains a complete Fano line. -/
def fanoHasLine (mask : Nat) : Bool :=
  fanoLines.any (fun ln => (mask &&& ln) == ln)

/-! ## Explicit computational exhaustion interface (discharged by verify_c/ & logs/) -/

/-- Structural decomposition record of a hypothetical 8-bit CCZ-quadratic APN permutation:
    its complementary Walsh-zero flat profile `(d₁, d₂, d∩)` satisfies `AdmissibleFlatProfile`,
    and whenever `(d₁, d₂, d∩) = (4, 4, 0)`, its two `Alt_4` singular subspace images
    `(t₁, t₂)` satisfy `Alt4TypeAdmissible`. -/
structure CCZQuadAPN8Candidate where
  d1 : Nat
  d2 : Nat
  dcap : Nat
  hProfile : AdmissibleFlatProfile d1 d2 dcap
  t1 : Alt4SingularType
  t2 : Alt4SingularType
  hT1 : (d1, d2, dcap) = (4, 4, 0) → Alt4TypeAdmissible t1
  hT2 : (d1, d2, dcap) = (4, 4, 0) → Alt4TypeAdmissible t2

/-- Branch classification for a `(4, 4, 0)` candidate with surviving types `t1, t2 ∈ {zero, alt3}`. -/
def classify440Branch (t1 t2 : Alt4SingularType) : Profile440Branch :=
  match t1, t2 with
  | .zero, .zero => .branch1_zero_zero
  | .alt3, .alt3 => .branch3_alt3_alt3
  | _, _         => .branch2_alt3_zero

/-- Explicit finite computational exhaustion hypotheses discharged outside Lean by `verify_c/`
    and verified in `logs/` + `SHA256SUMS.txt`. Nothing here is asserted as an axiom. -/
structure FiniteExhaustionHypotheses (C : CCZQuadAPN8Candidate) : Prop where
  /-- `01_dim6_classify_alt6.c`, `02_dim6_exhaust_non_alt3.c`, `03_dim6_exhaust_alt3.c`:
      All 8 6D constant-rank-4 subspaces of `Alt_6(F_2)` × `2^30` `L`-cosets yield 0 survivors. -/
  noDim6 : C.d1 ≠ 6
  /-- `04_profile_552_exhaust.c`:
      All 6 `Stab(V_B)` orbits (830 subspaces, 260,075,520 `C_2` bijections) yield 0 survivors. -/
  noProfile552 : (C.d1, C.d2, C.dcap) ≠ (5, 5, 2)
  /-- `05a/05b/05c_profile_530_*.c`:
      All 6 `Stab(V_B)` orbits × 13 valid bijections (`1,413,120 Q × 2^30 P`) yield 0 survivors. -/
  noProfile530 : (C.d1, C.d2, C.dcap) ≠ (5, 3, 0)
  /-- `06_profile_440_branch12_cpu.c` + `07_profile_440_branch1_cuda.cu` (`branch1_sig2_l4_COMPLETE.log`):
      All 9 Case I orbits (`ORB9[0..8]`, incl. 362,142 Sig #2 orbits) and all 10,613 Branch 2 orbits yield 0 survivors. -/
  noProfile440Branch12 :
    (C.d1, C.d2, C.dcap) = (4, 4, 0) →
    classify440Branch C.t1 C.t2 ≠ .branch1_zero_zero ∧
    classify440Branch C.t1 C.t2 ≠ .branch2_alt3_zero
  /-- `08_profile_440_branch3_cpu.c` + `09_profile_440_branch3_cuda.cu` (`branch3_a100_COMPLETE.log`):
      All 10,613 `Alt3[0..3]` Aut-orbits (`526,132,988` exact 3D triples, `ovf = 0`) yield 0 survivors. -/
  noProfile440Branch3 :
    (C.d1, C.d2, C.dcap) = (4, 4, 0) →
    classify440Branch C.t1 C.t2 ≠ .branch3_alt3_alt3

end APN8QuadChallenge
