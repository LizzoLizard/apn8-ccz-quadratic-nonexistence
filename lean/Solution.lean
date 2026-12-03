/-
  Solution.lean — Complete, zero-`sorry`, zero-`native_decide`, zero-Mathlib proof of
  every theorem in `Challenge.lean`, bridging the pure textbook `ChallengeDefs` interface
  to the 10 standalone Pure-Init Lean 4.15.0 proof modules in `src/`.
-/
import ChallengeDefs
import Alt4PfaffianAndTransversal
import ComplementaryWalshZeroFlats
import OddBlockAndGL2Lines
import Dim6Elimination
import Dim5Alt5Rigidity
import Profile552Elimination
import Profile530And440Reduction
import Profile440NineOrbitsAndAlt3
import PG32CoveringAndShear
import Branch3DecompositionAndAccounting

namespace APN8QuadChallenge

open APN8Alt8TransversalKernel
open APN8Tier3ComplementaryFlats
open APN8Tier3OddBlockAndQuarticInv
open APN8Tier3NoDim6AndRank4
open APN8Dim5Alt5Rigidity
open APN8Tier3No552AndRank4Lock
open APN8Tier3No530AndC22Full296Kill
open APN8Tier3CaseIIAnd9Orbits
open APN8Tier3PG32
open APN8Branch3CoveringAndAccounting

/-! ## Proofs of all 12 Challenge theorems -/

theorem alt4_pfaffian_and_max_singular_dim_le_3 :
    ((List.range 64).all fun m => alt4IsSingular m == (alt4Pfaffian m == 0)) = true ∧
    (((List.range 63).filter fun idx => alt4Pfaffian (idx + 1) == 0).length = 35) ∧
    ((List.range 63).all fun idx =>
      let u := idx + 1
      (List.range 64).any fun v => alt4PfaffianBilinear u v == 1) = true ∧
    (∀ dimS dimSperp : Nat, dimS + dimSperp = 6 → dimS ≤ dimSperp → dimS ≤ 3) :=
  ⟨by decide, by decide, by decide,
   fun dimS dimSperp hO hI => alt4_max_singular_subspace_dim_le_3 dimS dimSperp hO hI⟩

private theorem pow2_ge_128 : ∀ n : Nat, n ≥ 7 → 2 ^ n ≥ 128
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, _ => by decide
  | n + 8, _ => by
    have ih := pow2_ge_128 (n + 7) (by omega)
    have hstep : 2 ^ (n + 8) = 2 ^ (n + 7) * 2 := Nat.pow_succ 2 (n + 7)
    omega

private theorem pow2_pos : ∀ n : Nat, 2 ^ n ≥ 1
  | 0 => by decide
  | n + 1 => by
    have ih := pow2_pos n
    have hstep : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    omega

private theorem pow2_mono : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b
  | a, b, h => by
    induction h with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      have hstep : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      omega

theorem exact_5_admissible_flat_profiles :
    (∀ dot_a1 dot_a2 dot_cb : Bool,
      xor dot_a1 dot_cb = true → xor dot_a2 dot_cb = true → xor dot_a1 dot_a2 = true → False) ∧
    (∀ d1 d2 dcap : Nat,
      AdmissibleFlatProfile d1 d2 dcap ↔
        (d1, d2, dcap) = (4, 4, 0) ∨
        (d1, d2, dcap) = (5, 3, 0) ∨
        (d1, d2, dcap) = (5, 5, 2) ∨
        (d1, d2, dcap) = (6, 2, 0) ∨
        (d1, d2, dcap) = (6, 4, 2)) := by
  constructor
  · exact ccz_perm_no_dim1_intersection
  · intro d1 d2 dcap
    constructor
    · intro ⟨h12, h2ge1, hcap_le, hsum, hcap_ne1, hbudget⟩
      have hd1_le6 : d1 ≤ 6 :=
        match Nat.lt_or_ge 6 d1 with
        | Or.inr hle => hle
        | Or.inl hgt => by
          have hp1 : 2 ^ d1 ≥ 128 := pow2_ge_128 d1 (by omega)
          have hcap_le_d2 : 2 ^ dcap ≤ 2 ^ d2 := pow2_mono dcap d2 hcap_le
          have h2d2_pos : 2 ^ d2 ≥ 1 := pow2_pos d2
          have h2dcap_pos : 2 ^ dcap ≥ 1 := pow2_pos dcap
          omega
      match d1, d2, dcap with
      | 4, 4, 0 => exact Or.inl rfl
      | 5, 3, 0 => exact Or.inr (Or.inl rfl)
      | 5, 5, 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 6, 2, 0 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 6, 4, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | 6, 5, 3 => exact absurd hbudget (by decide)
      | 6, 6, 4 => exact absurd hbudget (by decide)
      | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ => omega
      | 4, 0, _ | 4, 1, _ | 4, 2, _ | 4, 3, _ | 4, 4, _ + 1 | 4, _ + 5, _ => omega
      | 5, 0, _ | 5, 1, _ | 5, 2, _ | 5, 3, _ + 1 | 5, 4, _ | 5, 5, 0 | 5, 5, 1 | 5, 5, _ + 3 | 5, _ + 6, _ => omega
      | 6, 0, _ | 6, 1, _ | 6, 2, _ + 1 | 6, 3, _ | 6, 4, 0 | 6, 4, 1 | 6, 4, _ + 3 | 6, 5, 0 | 6, 5, 1 | 6, 5, 2 | 6, 5, _ + 4 | 6, 6, 0 | 6, 6, 1 | 6, 6, 2 | 6, 6, 3 | 6, 6, _ + 5 | 6, _ + 7, _ => omega
      | _ + 7, _, _ => omega
    · intro hmem
      rcases hmem with h | h | h | h | h <;> injection h with hd1 hrest <;>
        injection hrest with hd2 hdcap <;> subst hd1 <;> subst hd2 <;> subst hdcap <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem dim6_rkA1_eq_4_pigeonhole_and_chevalley :
    (∀ rkA1 dimKerA1 dimKerU1 rkCT : Nat,
      rkA1 + dimKerA1 = 6 → rkA1 % 2 = 0 → dimKerU1 = 1 →
      dimKerU1 ≤ dimKerA1 → dimKerU1 + rkCT ≥ dimKerA1 → rkCT ≤ 2 →
      dimKerA1 = 2 ∧ rkA1 = 4) ∧
    (∀ maxMult : Nat, 63 * 3 ≤ 63 * maxMult → maxMult ≥ 3) ∧
    (∀ z : Nat, (1 + 3 * z) % 2 = 0 → z % 2 = 1 ∧ z ≠ 0) :=
  ⟨tier3_dim6_rkA1_eq_4, alt6_const_rk4_pigeonhole_branch0_or_branch1, pg24_chevalley_warning_zero_count_odd⟩

theorem dim5_kerA1_trivial_and_caseA_elim :
    (∀ dimKerU1 dimKerA1 rkCT : Nat,
      dimKerU1 ≤ 1 → dimKerU1 + rkCT ≥ dimKerA1 → rkCT ≤ 3 → dimKerA1 ≠ 5) ∧
    (∀ dimW1 dimAlt3 dimKerA2 : Nat,
      dimW1 = 5 → dimAlt3 = 3 → dimKerA2 + dimAlt3 ≥ dimW1 →
      dimKerA2 ≥ 2 ∧ 2 ^ 2 - 1 = 3) :=
  ⟨tier3_5d_kerA1_trivial_on_all_F2_8,
   fun dimW1 dimAlt3 dimKerA2 hW hA hRN =>
     ⟨(tier3_5d_caseA_nullity5_kills_apn dimW1 dimAlt3 dimKerA2 hW hA hRN).1, rfl⟩⟩

theorem profile_552_orbit_and_bijection_accounting :
    (5 + 5 - 2 = 8) ∧ (31 + 28 = 59) ∧ (59 * 3 = 177) ∧
    (31 * 28 = 868) ∧ (16 * 720 = 11520) ∧
    (20 + 120 + 120 + 120 + 360 + 90 = 830) := by
  obtain ⟨h1, h2, h3, _, _⟩ := tier3_552_dim_sum_eq_8
  obtain ⟨h4, h5, h6, _, _, _⟩ := tier3_caseB_count_868_and_stab_orbits_830
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem profile_440_alt4_types_and_3_branches
    (t1 t2 : Alt4SingularType)
    (h1 : Alt4TypeAdmissible t1)
    (h2 : Alt4TypeAdmissible t2) :
    (t1 = .zero ∨ t1 = .alt3) ∧
    (t2 = .zero ∨ t2 = .alt3) ∧
    (classify440Branch t1 t2 = .branch1_zero_zero ∨
     classify440Branch t1 t2 = .branch2_alt3_zero ∨
     classify440Branch t1 t2 = .branch3_alt3_alt3) := by
  have _ := tier3_440_pigeonhole_kills_3_of_5_alt4_types
  have ht1 : t1 = .zero ∨ t1 = .alt3 := by
    cases t1 with
    | zero => exact Or.inl rfl
    | alt3 => exact Or.inr rfl
    | star3 => simp [Alt4TypeAdmissible] at h1
    | star2 => simp [Alt4TypeAdmissible] at h1
    | line1D => simp [Alt4TypeAdmissible] at h1
  have ht2 : t2 = .zero ∨ t2 = .alt3 := by
    cases t2 with
    | zero => exact Or.inl rfl
    | alt3 => exact Or.inr rfl
    | star3 => simp [Alt4TypeAdmissible] at h2
    | star2 => simp [Alt4TypeAdmissible] at h2
    | line1D => simp [Alt4TypeAdmissible] at h2
  refine ⟨ht1, ht2, ?_⟩
  rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem pg32_covering_and_coset_pigeonhole :
    ((List.range 15).all fun j => pg32HypsContaining (j + 1) == 7) = true ∧
    (∀ h_sum S : Int, S ≥ 170 → 15 * h_sum ≥ 7 * S → h_sum % 2 = 0 → h_sum ≥ 80) ∧
    (∀ s7 s8 : Int, s7 ≤ 88 → s7 + s8 ≥ 170 → s8 ≤ 8 * 10 → False) :=
  ⟨by decide, pg32_averaging_arithmetic, pg32_coset_pigeonhole_ge12⟩

theorem pg22_fano_max_cap_4_and_case2b :
    ((List.range 128).all fun m => !(popcnt7 m >= 5) || fanoHasLine m) = true ∧
    (∃ m : Nat, m < 128 ∧ popcnt7 m = 4 ∧ fanoHasLine m = false) ∧
    (∀ s_line s_off : Int, s_line ≤ 42 → s_line + s_off ≥ 80 → s_off ≤ 4 * 8 → False) :=
  ⟨by decide, ⟨0x78, by decide, by decide, by decide⟩, pg22_case2b_forces_val10⟩

theorem alt4_rank_partition_and_r0_incidence :
    (((List.range 64).filter fun m => alt4KerSize m == 15).length = 1) ∧
    (((List.range 64).filter fun m => alt4KerSize m == 3).length = 35) ∧
    (((List.range 64).filter fun m => alt4KerSize m == 0).length = 28) ∧
    ((List.range 15).all fun i =>
      (((List.range 64).filter fun m =>
        alt4KerSize m == 3 && alt4MulVec m (i + 1) == 0).length == 7)) = true := by
  decide

theorem branch3_caseA_caseB_covering_bounds :
    (∀ s0 : Int, s0 ≤ 14 → s0 % 2 = 0 → s0 = 14 ∨ s0 ≤ 12) ∧
    (∀ s0 S15 h1 h2 h3 h4 h5 h6 h7 : Int,
      s0 = 14 → S15 ≥ 170 →
      h1 + h2 + h3 + h4 + h5 + h6 + h7 = 7 * s0 + 3 * (S15 - s0) →
      h1 % 2 = 0 → h2 % 2 = 0 → h3 % 2 = 0 → h4 % 2 = 0 →
      h5 % 2 = 0 → h6 % 2 = 0 → h7 % 2 = 0 →
      h1 ≥ 82 ∨ h2 ≥ 82 ∨ h3 ≥ 82 ∨ h4 ≥ 82 ∨ h5 ≥ 82 ∨ h6 ≥ 82 ∨ h7 ≥ 82) ∧
    (∀ p1 p2 p3 : Int,
      p1 ≤ 28 → p2 ≤ 28 → p3 ≤ 28 →
      p1 % 2 = 0 → p2 % 2 = 0 → p3 % 2 = 0 →
      p1 + p2 + p3 ≥ 68 →
      (p1 ≥ 24 ∨ p2 ≥ 24 ∨ p3 ≥ 24) ∧
      ((p1 ≥ 20 ∧ p2 ≥ 20) ∨ (p1 ≥ 20 ∧ p3 ≥ 20) ∨ (p2 ≥ 20 ∧ p3 ≥ 20))) ∧
    (∀ s0 S15 h1 h2 h3 h4 h5 h6 h7 h8 : Int,
      s0 ≤ 12 → S15 ≥ 170 →
      h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 = 4 * (S15 - s0) →
      h1 % 2 = 0 → h2 % 2 = 0 → h3 % 2 = 0 → h4 % 2 = 0 →
      h5 % 2 = 0 → h6 % 2 = 0 → h7 % 2 = 0 → h8 % 2 = 0 →
      h1 ≥ 80 ∨ h2 ≥ 80 ∨ h3 ≥ 80 ∨ h4 ≥ 80 ∨ h5 ≥ 80 ∨ h6 ≥ 80 ∨ h7 ≥ 80 ∨ h8 ≥ 80) := by
  refine ⟨alt3_alt3_exhaustive_dichotomy, alt3_alt3_caseA_hyperplane_ge82, ?_, alt3_alt3_caseB_hyperplane_ge80⟩
  intro p1 p2 p3 hb1 hb2 hb3 he1 he2 he3 hsum
  have h := alt3_alt3_caseA_pnet_ge24_and_ge20 p1 p2 p3 hb1 hb2 hb3 he1 he2 he3 hsum
  omega

theorem gpu_exhaustion_orbit_and_triple_accounting :
    (31237 + 47680 + 95262 + 187963 = 362142) ∧
    (3136197 + 4713829 + 9581188 + 18741267 = 36172481) ∧
    (823 + 1706 + 3564 + 4520 = 10613) ∧
    (19752 + 40944 + 28512 + 36160 = 125368) ∧
    (510124384 + 16008604 = 526132988) := by
  obtain ⟨hb1_orb, _, _, _, _, hb1_tri⟩ := branch1_sig2_complete_accounting
  obtain ⟨hb3_orb, _, _, _, _, hb3_p1, _, _, hb3_tot⟩ := branch3_alt3_alt3_complete_accounting
  exact ⟨hb1_orb, hb1_tri, hb3_orb, hb3_p1, hb3_tot⟩

theorem no_8bit_ccz_quadratic_apn_permutation_explicit
    (C : CCZQuadAPN8Candidate)
    (hExhaust : FiniteExhaustionHypotheses C) : False := by
  have h5 := (exact_5_admissible_flat_profiles.2 C.d1 C.d2 C.dcap).mp C.hProfile
  rcases h5 with h440 | h530 | h552 | h620 | h642
  · have ⟨_, _, hbr⟩ := profile_440_alt4_types_and_3_branches C.t1 C.t2 (C.hT1 h440) (C.hT2 h440)
    have ⟨hno1, hno2⟩ := hExhaust.noProfile440Branch12 h440
    have hno3 := hExhaust.noProfile440Branch3 h440
    rcases hbr with hb1 | hb2 | hb3
    · exact hno1 hb1
    · exact hno2 hb2
    · exact hno3 hb3
  · exact hExhaust.noProfile530 h530
  · exact hExhaust.noProfile552 h552
  · have hd1 : C.d1 = 6 := by injection h620
    exact hExhaust.noDim6 hd1
  · have hd1 : C.d1 = 6 := by injection h642
    exact hExhaust.noDim6 hd1

end APN8QuadChallenge
