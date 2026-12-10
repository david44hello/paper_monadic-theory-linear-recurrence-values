/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Torus
public import Mathlib.Data.Set.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting reductions for the averaging principle
-/

@[expose] public section

namespace RecurrenceMSO

open MeasureTheory Filter
open scoped Topology

/-- Orbit hits in a closed interval on one residue class. -/
noncomputable def orbitWindow {D : ℕ} (θ : Torus D) (S : Set (Torus D))
    (T r lo hi : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc lo hi).filter fun n => n % T = r % T ∧ (n : ℤ) • θ ∈ S

@[simp] theorem mem_orbitWindow {D : ℕ} {θ : Torus D} {S : Set (Torus D)}
    {T r lo hi n : ℕ} :
    n ∈ orbitWindow θ S T r lo hi ↔ lo ≤ n ∧ n ≤ hi ∧ n % T = r % T ∧ (n : ℤ) • θ ∈ S := by
  classical
  simp [orbitWindow, and_assoc]

theorem shiftModFin_sub {q : ℕ} (hq : 0 < q) (m n : ℕ) :
    shiftModFin hq (modFin hq n) ((m : ℤ) - n) = modFin hq m := by
  apply Fin.ext
  change ((((n % q : ℕ) : ℤ) + ((m : ℤ) - n)) % q).toNat = m % q
  rw [Int.natCast_mod, Int.emod_add_emod, add_sub_cancel, ← Int.natCast_mod]
  exact congrArg Int.toNat (Int.natCast_mod m q).symm

/-- The slice identity covers every integer difference of two natural indices. -/
theorem mem_sliceSet_sub_iff {D q : ℕ} (hq : 0 < q) {R : ℝ} (hR : 0 < R)
    (θ : Torus D) (F : Fin q → Torus D → ℝ) (m n : ℕ) (α β : ℝ) :
    (n : ℤ) • θ ∈ sliceSet hq R θ F (modFin hq n) ((m : ℤ) - n) α β ↔
      0 < domPart hq R θ F n ∧ α * domPart hq R θ F n < domPart hq R θ F m ∧
      domPart hq R θ F m < β * domPart hq R θ F n := by
  have hp : 0 < R ^ n := pow_pos hR n
  have hpow : R ^ n * R ^ ((m : ℤ) - n) = R ^ m := by
    rw [← zpow_natCast R n, ← zpow_add₀ hR.ne', add_sub_cancel, zpow_natCast]
  simp only [sliceSet, Set.mem_ofPred_eq, shiftModFin_sub, ← add_smul, add_sub_cancel, domPart]
  rw [← hpow]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · refine ⟨mul_pos hp h₁, ?_, ?_⟩
    · linarith only [mul_lt_mul_of_pos_left h₂ hp]
    · linarith only [mul_lt_mul_of_pos_left h₃ hp]
  · refine ⟨(mul_pos_iff_of_pos_left hp).mp h₁, ?_, ?_⟩
    · apply (mul_lt_mul_iff_right₀ hp).mp
      linarith only [h₂]
    · apply (mul_lt_mul_iff_right₀ hp).mp
      linarith only [h₃]

/-- Modular condition (a) moves the base residue to the prescribed residue. -/
theorem shifted_modEq {n r b t T : ℕ} (hn : n ≡ r [MOD T])
    (hb : ((b : ℤ) - ((t : ℤ) - r)) % T = 0) : n + b ≡ t [MOD T] := by
  apply (hn.add_right b).trans
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_add]
  convert Int.dvd_of_emod_eq_zero hb using 1
  ring

/-- At most `K` natural numbers can lie in a fiber of diameter strictly less than `K`. -/
theorem card_le_of_bounded_span (s : Finset ℕ) (K : ℕ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j + K) : s.card ≤ K := by
  by_cases h : s.Nonempty
  · have hsub : s ⊆ Finset.Ico (s.min' h) (s.min' h + K) := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨s.min'_le i hi, hs i hi _ (s.min'_mem h)⟩
    simpa using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Count all possible starting indices using the multiplicity bound on each witness. -/
theorem card_le_witness_mul (starts witnesses : Finset ℕ) (rel : ℕ → ℕ → Prop) (K : ℕ)
    (hex : ∀ n ∈ starts, ∃ m ∈ witnesses, rel n m)
    (hspan : ∀ m ∈ witnesses, ∀ i ∈ starts, rel i m → ∀ j ∈ starts, rel j m → i < j + K) :
    starts.card ≤ witnesses.card * K := by
  classical
  let fiber := fun m => starts.filter fun n => rel n m
  apply (Finset.card_le_card (t := witnesses.biUnion fiber) ?_).trans
  · apply Finset.card_biUnion_le_card_mul
    intro m hm
    apply card_le_of_bounded_span
    simpa [fiber] using hspan m hm
  · intro n hn
    obtain ⟨m, hm, hnm⟩ := hex n hn
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hn, hnm⟩⟩

/-- The exponential upper and lower bounds force a common witness's starts into a short interval. -/
theorem lt_add_of_common_witness {R c A w : ℝ} {i j K : ℕ} (hR : 1 ≤ R)
    (hc : 0 < c) (hK : A ≤ R ^ K * c)
    (hi : R ^ i * c < w) (hj : w < R ^ j * A) : i < j + K := by
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR h) hc.le
  have h₂ := mul_le_mul_of_nonneg_left hK (pow_nonneg (zero_le_one.trans hR) j)
  rw [pow_add] at h₁
  linarith only [hi, hj, h₁, h₂]

/-- Growth confines a positive witness to the interval used for the tail count. -/
theorem le_four_mul_of_growth {R A v : ℝ} {N n m L : ℕ}
    (hR : 1 < R) (hL : A ≤ R ^ L) (hN : 2 * L ≤ N) (hn : n ≤ 2 * N)
    (hgr : R ^ ((2 : ℝ) / 3 * m) ≤ |v|) (hv : 0 ≤ v) (hub : v < R ^ n * A) :
    m ≤ 4 * N := by
  by_contra! hm
  have h := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hR.le) n)
  rw [← pow_add] at h
  have hexp : ((n + L : ℕ) : ℝ) ≤ 2 / 3 * (m : ℝ) := by
    push_cast
    have hn' : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn
    have hm' : 4 * (N : ℝ) < m := by exact_mod_cast hm
    have hN' : 2 * (L : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp := Real.rpow_le_rpow_of_exponent_le hR.le hexp
  rw [Real.rpow_natCast] at hp
  rw [abs_of_nonneg hv] at hgr
  linarith

/-- Conditions (a) and (b) put the prescribed dominant values in increasing order.
A failure of DPR yields an unprescribed shift in a slice beyond the short exclusion. -/
theorem dpr_or_long_slice {D q ℓ N T D0 n : ℕ} (hq : 0 < q) (hl : 2 ≤ ℓ)
    {R : ℝ} (hR : 0 < R) (θ : Torus D) (F : Fin q → Torus D → ℝ)
    (t b : Fin ℓ → ℕ) (δ : Fin ℓ → ℝ) (z last : Fin ℓ)
    (hz : z.val = 0) (hlast : last.val = ℓ - 1)
    (hb : b z = 0) (hδ : δ z = 1) (hδmono : Monotone δ)
    (hN : N ≤ n) (hn : n ≡ t z [MOD T]) (hqT : q ∣ T)
    (hmod : ∀ j, ((b j : ℤ) - ((t j : ℤ) - t z)) % T = 0)
    (hpos : 0 < F (modFin hq (t z)) ((n : ℤ) • θ))
    (hwin : ∀ (j : Fin ℓ) (hj : 0 < j.val),
      δ ⟨j.val - 1, by omega⟩ * F (modFin hq (t z)) ((n : ℤ) • θ) <
        R ^ b j * F (modFin hq (t j)) ((n : ℤ) • θ + (b j : ℤ) • θ) ∧
      R ^ b j * F (modFin hq (t j)) ((n : ℤ) • θ + (b j : ℤ) • θ) <
        δ j * F (modFin hq (t z)) ((n : ℤ) • θ))
    (hshort : ∀ d : ℤ, d < D0 → (∀ j, (b j : ℤ) ≠ d) →
      (n : ℤ) • θ ∉ sliceSet hq R θ F (modFin hq (t z)) d 1 (δ last)) :
    SatisfiesDPR hq R θ F ℓ N T t (fun j => n + b j) ∨
    ∃ d : ℕ, D0 ≤ d ∧ (∀ j, b j ≠ d) ∧
      (n : ℤ) • θ ∈ sliceSet hq R θ F (modFin hq (t z)) d 1 (δ last) := by
  classical
  let v := domPart hq R θ F
  have hmods (j : Fin ℓ) := shifted_modEq hn (hmod j)
  have hbase : modFin hq n = modFin hq (t z) := Fin.ext (hn.of_dvd hqT)
  have hbasev : v n = R ^ n * F (modFin hq (t z)) ((n : ℤ) • θ) := by
    simp [v, domPart, hbase]
  have hposv : 0 < v n := hbasev ▸ mul_pos (pow_pos hR n) hpos
  have halg (j : Fin ℓ) : v (n + b j) =
      R ^ n * (R ^ b j * F (modFin hq (t j)) ((n : ℤ) • θ + (b j : ℤ) • θ)) := by
    have hidx : modFin hq (n + b j) = modFin hq (t j) := Fin.ext ((hmods j).of_dvd hqT)
    simp [v, domPart, hidx, pow_add, add_smul, mul_assoc]
  have hw (j : Fin ℓ) (hj : 0 < j.val) :
      δ ⟨j.val - 1, by omega⟩ * v n < v (n + b j) ∧ v (n + b j) < δ j * v n := by
    rw [halg, hbasev]
    obtain ⟨lo, hi⟩ := hwin j hj
    constructor
    · linarith only [mul_lt_mul_of_pos_left lo (pow_pos hR n)]
    · linarith only [mul_lt_mul_of_pos_left hi (pow_pos hR n)]
  have hub (j : Fin ℓ) : v (n + b j) ≤ δ j * v n := by
    by_cases hj : 0 < j.val
    · exact (hw j hj).2.le
    · have : j = z := Fin.ext (by omega)
      simp [this, hb, hδ]
  have hmono : StrictMono (fun j => v (n + b j)) := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj : 0 < j.val := by omega
    apply (hub i).trans_lt
    apply lt_of_le_of_lt _ (hw j hj).1
    exact mul_le_mul_of_nonneg_right (hδmono (show i ≤ ⟨j.val - 1, by omega⟩ from
      Fin.le_def.mpr (by dsimp; omega))) hposv.le
  have hz' : z = ⟨0, by omega⟩ := Fin.ext hz
  have hl' : last = ⟨ℓ - 1, by omega⟩ := Fin.ext hlast
  apply or_iff_not_imp_right.mpr
  intro hbad
  refine ⟨fun j => hN.trans (Nat.le_add_right n (b j)), hmods, ?_, hmono, ?_⟩
  · intro j
    have h := hmono.monotone (show z ≤ j from Fin.le_def.mpr (by omega))
    exact hposv.trans_le (by simpa [hb] using h)
  · intro hℓ m hlo hhi
    change v (n + b _) < v m at hlo
    change v m < v (n + b _) at hhi
    rw [← hz', hb, Nat.add_zero] at hlo
    rw [← hl'] at hhi
    by_contra hskip
    let d : ℤ := (m : ℤ) - n
    have hd (j) : (b j : ℤ) ≠ d := by
      intro he
      exact hskip ⟨j, by change n + b j = m; dsimp [d] at he; omega⟩
    have hslice : (n : ℤ) • θ ∈ sliceSet hq R θ F (modFin hq (t z)) d 1 (δ last) := by
      rw [← hbase, mem_sliceSet_sub_iff hq hR]
      exact ⟨hposv, by simpa only [one_mul] using hlo, hhi.trans_le (hub last)⟩
    have hlarge : (D0 : ℤ) ≤ d := le_of_not_gt fun h => hshort d h hd hslice
    have he : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
    exact hbad ⟨d.toNat, by omega, fun j h => hd j (by omega), he ▸ hslice⟩

end RecurrenceMSO
