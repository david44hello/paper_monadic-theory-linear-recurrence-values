/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Lemma 3.1 (`lem:logR`): Effective Lower Bound for `log R`

Formalizes Lemma 3.1 (`body_B.tex:141–147`) unconditionally:
if `P ∈ ℤ[X]` is a monic polynomial of degree `k ≥ 1` with coefficient height `H`
(`∀ i, |P.coeff i| ≤ H`) and `z ∈ ℂ` is a root of `P` with modulus `R = ‖z‖ > 1`, then:
* Cauchy's root bound (`cauchy_root_bound`): every root `μ ∈ ℂ` of `P` satisfies `‖μ‖ ≤ 1 + H`;
* for `k = 1`: `Real.log R ≥ Real.log 2`;
* for `k ≥ 2`: `Real.log R ≥ (1 / 4) * (2 * (H + 1 : ℝ) ^ 2) ^ (-(k ^ 2 : ℤ)) > 0`.
-/

@[expose] public section

namespace RecurrenceMSO

open Polynomial

/-- Elementary logarithm lower bound: `min x 1 / 2 ≤ log (1 + x)` for all `x > 0`. -/
lemma half_min_le_log_one_add {x : ℝ} (hx : 0 < x) :
    min x 1 / 2 ≤ Real.log (1 + x) := by
  have hbase : ∀ y : ℝ, 0 < y → y / (1 + y) ≤ Real.log (1 + y) := by
    intro y hy
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + y)⁻¹ by positivity)
    rw [Real.log_inv] at h1
    have halg : (1 + y)⁻¹ - 1 = -(y / (1 + y)) := by
      field_simp [show (1 + y) ≠ 0 by linarith]; ring
    linarith
  by_cases hx1 : x ≤ 1
  · rw [min_eq_left hx1]
    have h1 := hbase x hx
    have h2 : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx.le (by linarith) (by linarith)
    linarith
  · push Not at hx1
    rw [min_eq_right hx1.le]
    have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := hbase 1 one_pos; norm_num at this; exact this
    have h2 : Real.log 2 ≤ Real.log (1 + x) := Real.log_le_log (by norm_num) (by linarith)
    linarith

/-- **Cauchy's root bound:** every complex root `μ` of a monic polynomial `P ∈ ℤ[X]` with
`∀ i, |P.coeff i| ≤ H` satisfies `‖μ‖ ≤ 1 + H`. -/
theorem cauchy_root_bound {P : ℤ[X]} (hmonic : P.Monic) {H : ℕ}
    (hH : ∀ i : ℕ, |(P.coeff i : ℝ)| ≤ (H : ℝ)) {μ : ℂ} (hroot : aeval μ P = 0) :
    ‖μ‖ ≤ 1 + (H : ℝ) := by
  by_cases hμ1 : ‖μ‖ ≤ 1
  · linarith [Nat.cast_nonneg (α := ℝ) H]
  · push Not at hμ1
    set k := P.natDegree
    have hlead : P.coeff k = 1 := hmonic.leadingCoeff
    have heval : ∑ i ∈ Finset.range (k + 1), (P.coeff i : ℂ) * μ ^ i = 0 := by
      simpa [aeval_def, eval₂_eq_sum_range, k] using hroot
    rw [Finset.sum_range_succ, hlead, Int.cast_one, one_mul] at heval
    have hpow_eq : μ ^ k = -∑ i ∈ Finset.range k, (P.coeff i : ℂ) * μ ^ i := eq_neg_of_add_eq_zero_right heval
    have hpow_le : ‖μ‖ ^ k ≤ (H : ℝ) * ∑ i ∈ Finset.range k, ‖μ‖ ^ i := by
      calc ‖μ‖ ^ k = ‖μ ^ k‖ := (norm_pow μ k).symm
        _ = ‖∑ i ∈ Finset.range k, (P.coeff i : ℂ) * μ ^ i‖ := by rw [hpow_eq, norm_neg]
        _ ≤ ∑ i ∈ Finset.range k, ‖(P.coeff i : ℂ) * μ ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range k, (H : ℝ) * ‖μ‖ ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_intCast]
            exact mul_le_mul_of_nonneg_right (hH i) (pow_nonneg (norm_nonneg μ) i)
        _ = (H : ℝ) * ∑ i ∈ Finset.range k, ‖μ‖ ^ i := (Finset.mul_sum _ _ _).symm
    have hgeom : (∑ i ∈ Finset.range k, ‖μ‖ ^ i) * (‖μ‖ - 1) = ‖μ‖ ^ k - 1 := geom_sum_mul ‖μ‖ k
    have hsub_pos : 0 < ‖μ‖ - 1 := by linarith
    have hpow_pos : 0 < ‖μ‖ ^ k := pow_pos (by linarith) k
    have hmul : ‖μ‖ ^ k * (‖μ‖ - 1) ≤ (H : ℝ) * (‖μ‖ ^ k - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hpow_le hsub_pos.le
      rw [mul_assoc, hgeom] at h1
      exact h1
    have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    nlinarith

/-- **Lemma 3.1 (`lem:logR`, case `k = 1`):** for a monic linear `P ∈ ℤ[X]` and root `z ∈ ℂ`
with `R = ‖z‖ > 1`, `log R ≥ log 2`. -/
theorem lem_3_1_logR_deg1 {P : ℤ[X]} (hmonic : P.Monic) (hdeg : P.natDegree = 1)
    {z : ℂ} (hroot : aeval z P = 0) (hR : 1 < ‖z‖) :
    Real.log 2 ≤ Real.log ‖z‖ := by
  have heval : (P.coeff 0 : ℂ) + z = 0 := by
    have h1 : ∑ i ∈ Finset.range 2, (P.coeff i : ℂ) * z ^ i = 0 := by
      simpa [aeval_def, eval₂_eq_sum_range, hdeg] using hroot
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    have hlead : P.coeff 1 = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
    simpa [hlead] using h1
  have hz_eq : z = -(P.coeff 0 : ℂ) := eq_neg_of_add_eq_zero_right heval
  have hnorm : ‖z‖ = |(P.coeff 0 : ℝ)| := by
    rw [hz_eq, norm_neg, Complex.norm_intCast]
  have hge2 : (2 : ℝ) ≤ ‖z‖ := by
    rw [hnorm] at hR ⊢
    have habs : (1 : ℤ) < |P.coeff 0| := by exact_mod_cast hR
    have h2 : (2 : ℤ) ≤ |P.coeff 0| := by omega
    exact_mod_cast h2
  exact Real.log_le_log (by norm_num) hge2

/-- **Lemma 3.1 (`lem:logR`, general `k ≥ 1`):** if `P ∈ ℤ[X]` is monic of degree `k` with
coefficient height `H` and `z ∈ ℂ` is a root of `P` with `R = ‖z‖ > 1`, then
`log R ≥ (1 / 4) * (2 * (H + 1)^2)^(-k^2) > 0`. -/
theorem lem_3_1_logR {P : ℤ[X]} (hmonic : P.Monic) {H : ℕ}
    (hH : ∀ i : ℕ, |(P.coeff i : ℝ)| ≤ (H : ℝ))
    {z : ℂ} (hroot : aeval z P = 0) (hR : 1 < ‖z‖) :
    (1 / 4 : ℝ) * (2 * ((H : ℝ) + 1) ^ 2) ^ (-((P.natDegree ^ 2 : ℕ) : ℤ)) ≤ Real.log ‖z‖ := by
  classical
  set k := P.natDegree
  set R := ‖z‖
  set zc : ℂ := starRingEnd ℂ z
  have hroot_c : aeval zc P = 0 := by
    have hmap : starRingEnd ℂ (aeval z P) = aeval zc P := by
      simp only [aeval_def, eval₂_eq_sum_range, map_sum, map_mul, map_pow, zc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_intCast, map_intCast]
    rw [← hmap, hroot, map_zero]
  set α : ℂ := z * zc - 1
  have hα_real : α = (((R ^ 2 - 1 : ℝ) : ℂ)) := by
    have hmul : z * zc = ((Complex.normSq z : ℝ) : ℂ) := by
      rw [mul_comm, Complex.normSq_eq_conj_mul_self]
    rw [show α = z * zc - 1 from rfl, hmul, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hR2_pos : 0 < R ^ 2 - 1 := by nlinarith
  have hα_ne0 : α ≠ 0 := by
    rw [hα_real]; exact Complex.ofReal_ne_zero.mpr hR2_pos.ne'
  have hz_int : IsIntegral ℤ z := ⟨P, hmonic, hroot⟩
  have hzc_int : IsIntegral ℤ zc := ⟨P, hmonic, hroot_c⟩
  have hα_int : IsIntegral ℤ α := (hz_int.mul hzc_int).sub isIntegral_one
  set p : ℤ[X] := minpoly ℤ α
  have hp_monic : p.Monic := minpoly.monic hα_int
  have hp_irred : Irreducible p := minpoly.irreducible hα_int
  have hp_aeval : aeval α p = 0 := minpoly.aeval ℤ α
  have hp_c0_ne : p.coeff 0 ≠ 0 := by
    intro hc0
    have hXdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    rcases hXdvd with ⟨q, hq⟩
    rcases hp_irred.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · have hq1 : q = 1 := by
        have hq_monic : q.Monic :=
          Polynomial.Monic.of_mul_monic_left Polynomial.monic_X (hq ▸ hp_monic)
        exact Polynomial.eq_one_of_monic_natDegree_zero hq_monic
          (Polynomial.natDegree_eq_zero_of_isUnit hu)
      rw [hq1, mul_one] at hq
      rw [hq, aeval_X] at hp_aeval
      exact hα_ne0 hp_aeval
  have hp_c0_ge1 : (1 : ℝ) ≤ |(p.coeff 0 : ℝ)| := by
    have : (1 : ℤ) ≤ |p.coeff 0| := Int.one_le_abs hp_c0_ne
    exact_mod_cast this
  -- Tower `ℚ ⊆ K1 = ℚ⟮z⟯ ⊆ K2' = (K1)⟮zc⟯`, with `finrank ℚ K2' ≤ k ^ 2`
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let K2' : IntermediateField K1 ℂ := IntermediateField.adjoin K1 ({zc} : Set ℂ)
  let K2 : IntermediateField ℚ ℂ := K2'.restrictScalars ℚ
  have hz_alg : IsIntegral ℚ z := hz_int.tower_top
  have hzc_alg : IsIntegral ℚ zc := hzc_int.tower_top
  have hα_alg : IsIntegral ℚ α := hα_int.tower_top
  have hzc_K1 : IsIntegral K1 zc := IsIntegral.tower_top hzc_alg
  have _ : IsScalarTower ℚ K1 K2' :=
    IsScalarTower.of_algebraMap_eq fun q => by apply Subtype.ext; rfl
  have hfin_K1 : FiniteDimensional ℚ K1 := IntermediateField.adjoin.finiteDimensional hz_alg
  have hfin_K2' : FiniteDimensional K1 K2' := IntermediateField.adjoin.finiteDimensional hzc_K1
  have hfin_K2 : FiniteDimensional ℚ K2 := by
    have h : FiniteDimensional ℚ K2' := Module.Finite.trans K1 K2'
    exact h
  have hgauss : minpoly ℚ α = p.map (algebraMap ℤ ℚ) := by
    have h := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (K := ℚ) (L := ℂ) hα_int
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have hdeg_p_eq : p.natDegree = (minpoly ℚ α).natDegree := by
    rw [hgauss, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))]
  have hdeg_K1 : Module.finrank ℚ K1 ≤ k := by
    rw [show K1 = IntermediateField.adjoin ℚ {z} from rfl,
      IntermediateField.adjoin.finrank hz_alg]
    have hPQ_ne : P.map (algebraMap ℤ ℚ) ≠ 0 := (hmonic.map (algebraMap ℤ ℚ)).ne_zero
    have hdvd : minpoly ℚ z ∣ P.map (algebraMap ℤ ℚ) := by
      refine minpoly.dvd ℚ z ?_
      rw [aeval_map_algebraMap]; exact hroot
    have hle := Polynomial.natDegree_le_of_dvd hdvd hPQ_ne
    rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at hle
  have hdeg_K2_K1 : Module.finrank K1 K2' ≤ k := by
    rw [show K2' = IntermediateField.adjoin K1 {zc} from rfl,
      IntermediateField.adjoin.finrank hzc_K1]
    have hPK_ne : P.map (algebraMap ℤ K1) ≠ 0 := (hmonic.map (algebraMap ℤ K1)).ne_zero
    have hdvd : minpoly K1 zc ∣ P.map (algebraMap ℤ K1) := by
      refine minpoly.dvd K1 zc ?_
      rw [aeval_map_algebraMap]; exact hroot_c
    have hle := Polynomial.natDegree_le_of_dvd hdvd hPK_ne
    rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ K1))] at hle
  have hdeg_K2 : Module.finrank ℚ K2 ≤ k ^ 2 := by
    have hmul : Module.finrank ℚ K1 * Module.finrank K1 K2' = Module.finrank ℚ K2 :=
      Module.finrank_mul_finrank ℚ K1 K2'
    rw [← hmul, sq]
    exact Nat.mul_le_mul hdeg_K1 hdeg_K2_K1
  have hz_mem_K2 : z ∈ K2 :=
    IntermediateField.algebraMap_mem K2' (⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩ : K1)
  have hzc_mem_K2 : zc ∈ K2 := IntermediateField.mem_adjoin_simple_self K1 zc
  have hα_mem_K2 : α ∈ K2 := K2.sub_mem (K2.mul_mem hz_mem_K2 hzc_mem_K2) K2.one_mem
  have hKα_le : IntermediateField.adjoin ℚ ({α} : Set ℂ) ≤ K2 := by
    rw [IntermediateField.adjoin_le_iff]; intro u hu
    simp only [Set.mem_singleton_iff] at hu; rwa [hu]
  have hdeg_p_le : p.natDegree ≤ k ^ 2 := by
    rw [hdeg_p_eq, ← IntermediateField.adjoin.finrank hα_alg]
    exact (Submodule.finrank_mono
      (show (IntermediateField.adjoin ℚ ({α} : Set ℂ)).toSubmodule ≤ K2.toSubmodule from hKα_le)).trans hdeg_K2
  -- Every complex root `w` of `p` satisfies `‖w‖ ≤ 2 * (H + 1) ^ 2`
  let pC : ℂ[X] := p.map (Int.castRingHom ℂ)
  have hpC_monic : pC.Monic := hp_monic.map (Int.castRingHom ℂ)
  have hpC_root_bound : ∀ w ∈ pC.roots, ‖w‖ ≤ 2 * ((H : ℝ) + 1) ^ 2 := by
    intro w hw
    have hw_root : aeval w (minpoly ℚ α) = 0 := by
      have h1 : pC.eval w = 0 := (Polynomial.mem_roots hpC_monic.ne_zero).mp hw
      have h2 : aeval w p = 0 := by simpa [pC, aeval_def, eval_map] using h1
      rw [hgauss, aeval_map_algebraMap]; exact h2
    -- Build `φ0 : ℚ⟮α⟯ →ₐ[ℚ] ℂ` with `φ0 α = w` via `PowerBasis.lift`
    let pb := IntermediateField.adjoin.powerBasis hα_alg
    have hpb_min : minpoly ℚ pb.gen = minpoly ℚ α := by
      have h1 := minpoly.algHom_eq (IntermediateField.adjoin ℚ ({α} : Set ℂ)).val
        (IntermediateField.adjoin ℚ ({α} : Set ℂ)).val.injective pb.gen
      simpa [pb] using h1.symm
    let φ0 : IntermediateField.adjoin ℚ ({α} : Set ℂ) →ₐ[ℚ] ℂ :=
      pb.lift w (by rwa [hpb_min])
    have hφ0_α : φ0 ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ = w := pb.lift_gen w _
    let incl : IntermediateField.adjoin ℚ ({α} : Set ℂ) →ₐ[ℚ] K2 :=
      IntermediateField.inclusion hKα_le
    let _ : Algebra (IntermediateField.adjoin ℚ ({α} : Set ℂ)) K2 := incl.toRingHom.toAlgebra
    let _ : Algebra (IntermediateField.adjoin ℚ ({α} : Set ℂ)) ℂ := φ0.toRingHom.toAlgebra
    have _ : Module.Finite (IntermediateField.adjoin ℚ ({α} : Set ℂ)) K2 := by
      have _ : IsScalarTower ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) K2 :=
        IsScalarTower.of_algebraMap_eq fun q => by apply Subtype.ext; rfl
      exact Module.Finite.of_restrictScalars_finite ℚ _ _
    have _ : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ ({α} : Set ℂ)) K2 :=
      Algebra.IsAlgebraic.of_finite _ _
    let φ : K2 →ₐ[IntermediateField.adjoin ℚ ({α} : Set ℂ)] ℂ := IsAlgClosed.lift
    have hφ_α : φ ⟨α, hα_mem_K2⟩ = w := by
      have hcomm := φ.commutes ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
      exact hcomm.trans hφ0_α
    have hφ_int : ∀ (c : ℤ), φ ((algebraMap ℤ K2) c) = (algebraMap ℤ ℂ) c := fun c => by
      rw [eq_intCast, map_intCast, eq_intCast]
    have hφ_root1 : aeval (φ ⟨z, hz_mem_K2⟩) P = 0 := by
      have h0 : aeval (⟨z, hz_mem_K2⟩ : K2) P = 0 := by
        apply Subtype.ext; simpa [aeval_def, eval₂_eq_sum_range] using hroot
      have hmap : aeval (φ ⟨z, hz_mem_K2⟩) P = φ (aeval ⟨z, hz_mem_K2⟩ P) := by
        simp only [aeval_def, eval₂_eq_sum_range, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hφ_int]
      rw [hmap, h0, map_zero]
    have hφ_root2 : aeval (φ ⟨zc, hzc_mem_K2⟩) P = 0 := by
      have h0 : aeval (⟨zc, hzc_mem_K2⟩ : K2) P = 0 := by
        apply Subtype.ext; simpa [aeval_def, eval₂_eq_sum_range] using hroot_c
      have hmap : aeval (φ ⟨zc, hzc_mem_K2⟩) P = φ (aeval ⟨zc, hzc_mem_K2⟩ P) := by
        simp only [aeval_def, eval₂_eq_sum_range, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hφ_int]
      rw [hmap, h0, map_zero]
    have h1 := cauchy_root_bound hmonic hH hφ_root1
    have h2 := cauchy_root_bound hmonic hH hφ_root2
    have hw_eq : w = φ ⟨z, hz_mem_K2⟩ * φ ⟨zc, hzc_mem_K2⟩ - 1 := by
      rw [← hφ_α]
      have hsub : (⟨α, hα_mem_K2⟩ : K2) = ⟨z, hz_mem_K2⟩ * ⟨zc, hzc_mem_K2⟩ - 1 := by
        apply Subtype.ext; rfl
      rw [hsub, map_sub, map_mul, map_one]
    rw [hw_eq]
    have hmul_le : ‖φ ⟨z, hz_mem_K2⟩‖ * ‖φ ⟨zc, hzc_mem_K2⟩‖ ≤ (1 + (H : ℝ)) * (1 + (H : ℝ)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc ‖φ ⟨z, hz_mem_K2⟩ * φ ⟨zc, hzc_mem_K2⟩ - 1‖
        ≤ ‖φ ⟨z, hz_mem_K2⟩ * φ ⟨zc, hzc_mem_K2⟩‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖φ ⟨z, hz_mem_K2⟩‖ * ‖φ ⟨zc, hzc_mem_K2⟩‖ + 1 := by rw [norm_mul, norm_one]
      _ ≤ (1 + (H : ℝ)) * (1 + (H : ℝ)) + 1 := by linarith
      _ ≤ 2 * ((H : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) H]
  -- Product of norms of roots of `pC` equals `|p.coeff 0| ≥ 1`, and `α` is one of the roots
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_card : pC.roots.card = p.natDegree := by
    rw [← hpC_splits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ))]
  have hpC_prod : pC = (pC.roots.map fun w => Polynomial.X - Polynomial.C w).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpC_monic
      hpC_splits.natDegree_eq_card_roots.symm).symm
  have hα_mem_roots : α ∈ pC.roots := by
    rw [Polynomial.mem_roots hpC_monic.ne_zero]
    simpa [pC, aeval_def, eval_map] using hp_aeval
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map fun w => ‖w‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
  have hc0_prod : |(p.coeff 0 : ℝ)| = (pC.roots.map fun w => ‖w‖).prod := by
    have hev0 : pC.eval 0 = (p.coeff 0 : ℂ) := by
      simp [pC, Polynomial.coeff_zero_eq_eval_zero]
    have hnorm0 : ‖pC.eval 0‖ = |(p.coeff 0 : ℝ)| := by
      rw [hev0, Complex.norm_intCast]
    rw [← hnorm0]
    conv_lhs => rw [hpC_prod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, hnorm_mprod, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl
    intro w _; simp
  set B : ℝ := 2 * ((H : ℝ) + 1) ^ 2
  have hB_ge2 : (2 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    simp only [B]; nlinarith
  have hprod_le : (pC.roots.map fun w => ‖w‖).prod ≤ (R ^ 2 - 1) * B ^ (p.natDegree - 1) := by
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hα_mem_roots
    have hs_card : s.card = p.natDegree - 1 := by
      have := congrArg Multiset.card hs; simp [hpC_card] at this; omega
    rw [hs, Multiset.map_cons, Multiset.prod_cons]
    have hα_norm : ‖α‖ = R ^ 2 - 1 := by
      rw [hα_real, Complex.norm_real, Real.norm_of_nonneg hR2_pos.le]
    rw [hα_norm]
    refine mul_le_mul_of_nonneg_left ?_ hR2_pos.le
    have hle_B : ∀ w ∈ s, ‖w‖ ≤ B := fun w hw =>
      hpC_root_bound w (by rw [hs]; exact Multiset.mem_cons_of_mem hw)
    have hprod_s : ∀ t : Multiset ℂ, (∀ w ∈ t, ‖w‖ ≤ B) → (t.map fun w => ‖w‖).prod ≤ B ^ t.card := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons a t ih =>
        intro ht
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_le_mul (ht a (Multiset.mem_cons_self a t))
          (ih fun w hw => ht w (Multiset.mem_cons_of_mem hw))
          (Multiset.prod_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; exact norm_nonneg w)
          (by linarith)
    rw [← hs_card]; exact hprod_s s hle_B
  have hR2_ge : B ^ (-((k ^ 2 : ℕ) : ℤ)) ≤ R ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (R ^ 2 - 1) * B ^ (k ^ 2) := by
      have hpow_le : B ^ (p.natDegree - 1) ≤ B ^ (k ^ 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc (1 : ℝ) ≤ |(p.coeff 0 : ℝ)| := hp_c0_ge1
        _ = (pC.roots.map fun w => ‖w‖).prod := hc0_prod
        _ ≤ (R ^ 2 - 1) * B ^ (p.natDegree - 1) := hprod_le
        _ ≤ (R ^ 2 - 1) * B ^ (k ^ 2) := mul_le_mul_of_nonneg_left hpow_le hR2_pos.le
    rw [zpow_neg, zpow_natCast]
    have hBk_pos : 0 < B ^ (k ^ 2) := pow_pos (by linarith) _
    exact (inv_le_iff_one_le_mul₀ hBk_pos).mpr (by linarith)
  have hB_inv_le1 : B ^ (-((k ^ 2 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hlog_eq : Real.log R = (1 / 2 : ℝ) * Real.log (1 + (R ^ 2 - 1)) := by
    have h1 : 1 + (R ^ 2 - 1) = R ^ 2 := by ring
    rw [h1, Real.log_pow]; ring
  rw [hlog_eq]
  have hmin := half_min_le_log_one_add hR2_pos
  have hmin_ge : B ^ (-((k ^ 2 : ℕ) : ℤ)) ≤ min (R ^ 2 - 1) 1 := le_min hR2_ge hB_inv_le1
  linarith

end RecurrenceMSO
