-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.GridLemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two Additional Units Outside a Fixed List (Section 9)

Proves Theorem 9.1 (`multi`): for nonempty `Q ⊆ X` with `m(X) ≥ #Q + 2`, if the witness graph
on `W(t)` is connected for every `t ∈ interior K`, then `V(X) ≥ V(Q) + 2`.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped Classical Pointwise

variable {d : ℕ}

section Helpers

private lemma gridUnit_self_tu {N : ℕ} (k : Fin N) : gridUnit k k = 1 := by
  simp [gridUnit]

private lemma gridUnit_ne_tu {N : ℕ} {k l : Fin N} (h : l ≠ k) : gridUnit k l = 0 := by
  simp [gridUnit, h]

private lemma gridPoint_add_unit_tu {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N → ℤ) (k : Fin N) :
    gridPoint w x (n + gridUnit k) = gridPoint w x n + x k := by
  simp only [gridPoint, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single k]
  · simp [gridUnit]
  · intro l _ hlk
    simp [gridUnit, hlk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma gridPoint_sub_unit_tu {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N → ℤ) (k : Fin N) :
    gridPoint w x (n - gridUnit k) = gridPoint w x n - x k := by
  have h := gridPoint_add_unit_tu w x (n - gridUnit k) k
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private lemma gridPoint_add_tu {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n m : Fin N → ℤ) :
    gridPoint w x (n + m) = gridPoint w x n + ∑ k : Fin N, (m k : ℝ) • x k := by
  simp [gridPoint, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib, add_assoc]

/-- Separation of a non-illuminating ray `{x + s • v | s > 0}` from `interior K`: yields a unit
outward normal `u` at `x` with `⟨u, v⟩ ≥ 0`. -/
private lemma exists_unitOutwardNormal_of_not_illuminates
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hnot : ¬ Illuminates K v x) :
    ∃ u : EuclideanSpace ℝ (Fin d), IsUnitOutwardNormal K x u ∧ 0 ≤ inner ℝ u v := by
  let ray : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ s : ℝ, 0 < s ∧ y = x + s • v}
  have hray_conv : Convex ℝ ray := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, ?_, ?_⟩
    · by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    · rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, add_right_comm (a • x),
        ← add_smul, hab, one_smul, add_assoc, ← add_smul]
  have hdisj : Disjoint (interior K) ray := by
    rw [Set.disjoint_left]
    rintro y hyInt ⟨s, hs, rfl⟩
    exact hnot ⟨s, hs, hyInt⟩
  obtain ⟨f, c, hfc1, hfc2⟩ :=
    geometric_hahn_banach_open hK.1.interior isOpen_interior hray_conv hdisj
  have hf_le_c : ∀ z ∈ K, f z ≤ c := by
    intro z hz
    rw [← hK.closure_interior_eq] at hz
    have hsub : interior K ⊆ f ⁻¹' Set.Iic c := fun w hw => le_of_lt (hfc1 w hw)
    have hcl : IsClosed (f ⁻¹' Set.Iic c) := isClosed_Iic.preimage f.continuous
    exact (hcl.closure_subset_iff.mpr hsub) hz
  have hfx_le : f x ≤ c := hf_le_c x hx
  have hc_le_ray : ∀ s : ℝ, 0 < s → c ≤ f x + s * f v := by
    intro s hs
    have h1 := hfc2 (x + s • v) ⟨s, hs, rfl⟩
    simpa [map_add, map_smul, smul_eq_mul] using h1
  have hfx_ge : c ≤ f x := by
    by_contra hlt
    push_neg at hlt
    have hgap : 0 < c - f x := sub_pos.mpr hlt
    by_cases hfv : f v ≤ 0
    · have := hc_le_ray 1 zero_lt_one; linarith
    · push_neg at hfv
      have hs : 0 < (c - f x) / (2 * f v) := by positivity
      have h1 := hc_le_ray _ hs
      have h2 : (c - f x) / (2 * f v) * f v = (c - f x) / 2 := by
        have hne : f v ≠ 0 := ne_of_gt hfv
        field_simp
      linarith
  have hfx_eq : f x = c := le_antisymm hfx_le hfx_ge
  have hfv_nn : 0 ≤ f v := by
    have h1 := hc_le_ray 1 zero_lt_one
    linarith
  obtain ⟨p₀, hp₀⟩ := hK.2.2
  have hfp₀_lt : f p₀ < f x := hfx_eq ▸ hfc1 p₀ hp₀
  let w0 : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hw0_eq : ∀ z, inner ℝ w0 z = f z := fun z => by
    simp [w0, InnerProductSpace.toDual_symm_apply]
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have h1 := hw0_eq p₀
    have h2 := hw0_eq x
    rw [h0, inner_zero_left] at h1 h2
    linarith
  have hnorm_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖w0‖⁻¹ • w0
  refine ⟨u, ⟨hx, ?_, ?_⟩, ?_⟩
  · simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  · intro z hz
    simp only [u, real_inner_smul_left, hw0_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [hf_le_c z hz]) (inv_nonneg.mpr (le_of_lt hnorm_pos))
  · simp only [u, real_inner_smul_left, hw0_eq]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos)) hfv_nn

private lemma not_illuminates_of_unitOutwardNormal
    {K : Set (EuclideanSpace ℝ (Fin d))} {x u v : EuclideanSpace ℝ (Fin d)}
    (hu : IsUnitOutwardNormal K x u) (hv : 0 ≤ inner ℝ u v) :
    ¬ Illuminates K v x := by
  rintro ⟨s, hs, hsInt⟩
  have hu_ne : u ≠ 0 := by intro h0; have := hu.2.1; rw [h0, norm_zero] at this; norm_num at this
  have hlin_ne : (innerSL ℝ u).toLinearMap ≠ 0 := by
    intro h0
    have h1 := congrArg (fun φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ => φ u) h0
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.zero_apply] at h1
    exact hu_ne (inner_self_eq_zero.mp h1)
  have hlt := linear_lt_of_mem_interior (ℓ := (innerSL ℝ u).toLinearMap) hsInt hu.2.2 hlin_ne
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right, real_inner_smul_right] at hlt
  nlinarith

private lemma mem_missedSet_of_witnessMap
    {K : Set (EuclideanSpace ℝ (Fin d))} {X Q : Finset (EuclideanSpace ℝ (Fin d))}
    {t x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X \ Q)
    {u : ↥Q → EuclideanSpace ℝ (Fin d)} (hu : IsWitnessMap K Q t x u) :
    x ∈ missedSet K X Q t := by
  refine Finset.mem_filter.mpr ⟨hx, fun q hq => ?_⟩
  have h := hu ⟨q, hq⟩
  exact not_illuminates_of_unitOutwardNormal h.1 h.2

private lemma missedSet_shift_preserve
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set _) ⊆ frontier K)
    {N : ℕ} {w : EuclideanSpace ℝ (Fin d)} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ X \ Q) {i : Fin N} {n : Fin N → ℤ}
    (hmiss : x i ∈ missedSet K X Q (gridPoint w x n)) (k : Fin N) :
    x i ∈ missedSet K X Q (gridPoint w x (n + gridUnit i - gridUnit k)) := by
  refine Finset.mem_filter.mpr ⟨hx i, fun q hq => ?_⟩
  have hnot_q : ¬ Illuminates K (gridPoint w x n - q) (x i) :=
    (Finset.mem_filter.mp hmiss).2 q hq
  have hxiK : x i ∈ K := hK.frontier_subset (hX (Finset.mem_sdiff.mp (hx i)).1)
  have hxkK : x k ∈ K := hK.frontier_subset (hX (Finset.mem_sdiff.mp (hx k)).1)
  obtain ⟨u, hu, huv⟩ := exists_unitOutwardNormal_of_not_illuminates hK hxiK hnot_q
  apply not_illuminates_of_unitOutwardNormal hu
  rw [gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
  have hdiff : gridPoint w x n + x i - x k - q = (gridPoint w x n - q) + (x i - x k) := by abel
  have hsub : inner ℝ u (x i - x k) = inner ℝ u (x i) - inner ℝ u (x k) := inner_sub_right _ _ _
  rw [hdiff, inner_add_right, hsub]
  have hxk : inner ℝ u (x k) ≤ inner ℝ u (x i) := hu.2.2 (x k) hxkK
  linarith

private lemma gridPoint_add_not_mem_UQ_of_missed
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Q : Finset (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} {w : EuclideanSpace ℝ (Fin d)} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} {n : Fin N → ℤ}
    (hmiss : x i ∈ missedSet K X Q (gridPoint w x n)) :
    gridPoint w x (n + gridUnit i) ∉ (⋃ q ∈ Q, (fun p => p + q) '' interior K) := by
  intro hmem
  rcases mem_iUnion₂.mp hmem with ⟨q, hqQ, p, hpInt, hpEq⟩
  rw [gridPoint_add_unit_tu] at hpEq
  have hnot := (Finset.mem_filter.mp hmiss).2 q hqQ
  apply hnot
  refine ⟨1, zero_lt_one, ?_⟩
  have : x i + (1 : ℝ) • (gridPoint w x n - q) = p := by
    rw [one_smul, ← add_sub_assoc, add_comm (x i), ← hpEq, add_sub_cancel_right]
  rwa [this]

private def planarCol {N : ℕ} (k : Fin N) : Fin 2 → ℝ :=
  ![1, (k.1 : ℝ)]

private def planarPerp {N : ℕ} (k : Fin N) : Fin 2 → ℝ :=
  ![-(k.1 : ℝ), 1]

private def det2 {R : Type*} [CommRing R] (a b : Fin 2 → R) : R :=
  a 0 * b 1 - a 1 * b 0

private lemma sum_planarPerp_eq_det2 {N : ℕ} (k : Fin N) (y : Fin 2 → ℝ) :
    ∑ j : Fin 2, planarPerp k j * y j = det2 (planarCol k) y := by
  simp [Fin.sum_univ_two, planarPerp, planarCol, det2]
  ring

private lemma linearIndependent_planarCol {N : ℕ} (S : Finset (Fin N)) (hS : S.card = 2) :
    LinearIndependent ℝ (fun k : ↥S => planarCol k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have hsum : c ⟨a, by simp⟩ • planarCol a + c ⟨b, by simp⟩ • planarCol b = 0 := by
    let f : Fin N → Fin 2 → ℝ := fun k =>
      if hk : k ∈ ({a, b} : Finset (Fin N)) then c ⟨k, hk⟩ • planarCol k else 0
    have h1 : ∑ k ∈ ({a, b} : Finset (Fin N)), f k = 0 := by
      rw [← Finset.sum_coe_sort ({a, b} : Finset (Fin N)) f]
      have heq : (fun k : ↥({a, b} : Finset (Fin N)) => f k.1) = fun k => c k • planarCol k.1 :=
        funext fun ⟨k, hk⟩ => dif_pos hk
      rw [heq]; exact hc
    rw [Finset.sum_pair hab] at h1
    have hfa : f a = c ⟨a, by simp⟩ • planarCol a := dif_pos (by simp)
    have hfb : f b = c ⟨b, by simp⟩ • planarCol b := dif_pos (by simp)
    rwa [hfa, hfb] at h1
  have h0 : c ⟨a, by simp⟩ + c ⟨b, by simp⟩ = 0 := by
    simpa [planarCol] using congrFun hsum 0
  have h1 : c ⟨a, by simp⟩ * (a.1 : ℝ) + c ⟨b, by simp⟩ * (b.1 : ℝ) = 0 := by
    simpa [planarCol] using congrFun hsum 1
  have hne : (a.1 : ℝ) ≠ (b.1 : ℝ) := fun h => hab (Fin.ext (Nat.cast_injective h))
  have ha0 : c ⟨a, by simp⟩ = 0 := by
    have : c ⟨a, by simp⟩ * ((a.1 : ℝ) - (b.1 : ℝ)) = 0 := by linear_combination h1 - (b.1 : ℝ) * h0
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hb0 : c ⟨b, by simp⟩ = 0 := by linarith
  rintro ⟨k, hk⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ha0
  · exact hb0

end Helpers

section Laurent2D

private abbrev Laurent2 (N : ℕ) := AddMonoidAlgebra ℝ (Fin N → ℤ)

private noncomputable def cL2 {N : ℕ} (r : ℝ) : Laurent2 N :=
  AddMonoidAlgebra.single 0 r

private noncomputable def lVar2 {N : ℕ} (k : Fin N) : Laurent2 N :=
  AddMonoidAlgebra.single (gridUnit k) 1

private noncomputable def lInvVar2 {N : ℕ} (k : Fin N) : Laurent2 N :=
  AddMonoidAlgebra.single (-gridUnit k) 1

private lemma cL2_add {N : ℕ} (a b : ℝ) : (cL2 (a + b) : Laurent2 N) = cL2 a + cL2 b := by
  simp [cL2, AddMonoidAlgebra.single_add]

private lemma cL2_sub {N : ℕ} (a b : ℝ) : (cL2 (a - b) : Laurent2 N) = cL2 a - cL2 b := by
  simp [cL2]

private lemma cL2_mul {N : ℕ} (a b : ℝ) : (cL2 (a * b) : Laurent2 N) = cL2 a * cL2 b := by
  simp [cL2]

private lemma coeff_cL2_mul {N : ℕ} (r : ℝ) (P : Laurent2 N) (n : Fin N → ℤ) :
    (cL2 r * P).coeff n = r * P.coeff n := by
  simp [cL2]

private lemma lVar2_mul_lInvVar2 {N : ℕ} (k : Fin N) :
    lVar2 k * lInvVar2 k = (1 : Laurent2 N) := by
  change lVar2 k * lInvVar2 k = AddMonoidAlgebra.single 0 1
  simp [lVar2, lInvVar2]

private lemma lInvVar2_mul_lVar2 {N : ℕ} (k : Fin N) :
    lInvVar2 k * lVar2 k = (1 : Laurent2 N) := by
  rw [mul_comm, lVar2_mul_lInvVar2]

private lemma coeff_lVar2_mul {N : ℕ} (k : Fin N) (P : Laurent2 N) (n : Fin N → ℤ) :
    (lVar2 k * P).coeff n = P.coeff (n - gridUnit k) := by
  simp [lVar2, neg_add_eq_sub]

private lemma coeff_lInvVar2_mul {N : ℕ} (k : Fin N) (P : Laurent2 N) (n : Fin N → ℤ) :
    (lInvVar2 k * P).coeff n = P.coeff (n + gridUnit k) := by
  simp [lInvVar2, add_comm]

private lemma coeff_sum_apply2 {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Laurent2 N)
    (n : Fin N → ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mem_support_mul2 {N : ℕ} {A B : Laurent2 N} {n : Fin N → ℤ}
    (hn : n ∈ (A * B).coeff.support) :
    ∃ a ∈ A.coeff.support, ∃ b ∈ B.coeff.support, a + b = n :=
  Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset A B hn)

private lemma mem_support_add2 {N : ℕ} {A B : Laurent2 N} {n : Fin N → ℤ}
    (hn : n ∈ (A + B).coeff.support) :
    n ∈ A.coeff.support ∨ n ∈ B.coeff.support := by
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hn ⊢
  by_contra! h
  rw [h.1, h.2, add_zero] at hn
  exact hn rfl

private lemma mem_support_sub2 {N : ℕ} {A B : Laurent2 N} {n : Fin N → ℤ}
    (hn : n ∈ (A - B).coeff.support) :
    n ∈ A.coeff.support ∨ n ∈ B.coeff.support := by
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hn ⊢
  by_contra! h
  rw [h.1, h.2, sub_zero] at hn
  exact hn rfl

private lemma mem_support_finset_sum2 {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Laurent2 N)
    {n : Fin N → ℤ} (hn : n ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, n ∈ (f i).coeff.support := by
  rw [Finsupp.mem_support_iff, coeff_sum_apply2] at hn
  by_contra! h
  apply hn
  exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (h i hi)

private noncomputable def lFilter2 {N : ℕ} (P : Laurent2 N) (p : (Fin N → ℤ) → Prop) : Laurent2 N :=
  ∑ n ∈ P.coeff.support.filter p, AddMonoidAlgebra.single n (P.coeff n)

private lemma coeff_lFilter2_of_pos {N : ℕ} (P : Laurent2 N) (p : (Fin N → ℤ) → Prop)
    {n : Fin N → ℤ} (hn : p n) :
    (lFilter2 P p).coeff n = P.coeff n := by
  rw [lFilter2, coeff_sum_apply2]
  by_cases hmem : n ∈ P.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [Finsupp.single_apply, hbn.symm]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hn⟩) hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b ≠ n := fun h => hmem (h ▸ (Finset.mem_filter.mp hb).1)
    simp [Finsupp.single_apply, hbn]

private lemma coeff_lFilter2_of_neg {N : ℕ} (P : Laurent2 N) (p : (Fin N → ℤ) → Prop)
    {n : Fin N → ℤ} (hn : ¬ p n) :
    (lFilter2 P p).coeff n = 0 := by
  rw [lFilter2, coeff_sum_apply2]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hbn : b ≠ n := fun h => hn (h ▸ (Finset.mem_filter.mp hb).2)
  simp [Finsupp.single_apply, hbn]

private lemma mem_support_lFilter2 {N : ℕ} (P : Laurent2 N) (p : (Fin N → ℤ) → Prop)
    {n : Fin N → ℤ} :
    n ∈ (lFilter2 P p).coeff.support ↔ n ∈ P.coeff.support ∧ p n := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases hp : p n
  · simp [coeff_lFilter2_of_pos P p hp, hp]
  · simp [coeff_lFilter2_of_neg P p hp, hp]

private lemma lFilter2_add_not {N : ℕ} (P : Laurent2 N) (p : (Fin N → ℤ) → Prop) :
    lFilter2 P p + lFilter2 P (fun n => ¬ p n) = P := by
  ext n
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  by_cases hp : p n
  · rw [coeff_lFilter2_of_pos P p hp, coeff_lFilter2_of_neg P (fun m => ¬ p m) (not_not.mpr hp),
      add_zero]
  · rw [coeff_lFilter2_of_neg P p hp, coeff_lFilter2_of_pos P (fun m => ¬ p m) hp, zero_add]

/-- Polynomial division by `lVar2 k₀ + S` where `S` has degree `0` in coordinate `k₀`. -/
private lemma slice_div2 {N : ℕ} (k₀ : Fin N) (S : Laurent2 N)
    (hS : ∀ n ∈ S.coeff.support, n k₀ = 0) (m₀ : ℤ) :
    ∀ (deg : ℕ) (P : Laurent2 N),
      (∀ n ∈ P.coeff.support, m₀ ≤ n k₀ ∧ n k₀ ≤ m₀ + (deg : ℤ)) →
      ∃ Q R : Laurent2 N, P = (lVar2 k₀ + S) * Q + R ∧
        ∀ n ∈ R.coeff.support, n k₀ = m₀
  | 0, P, hP => by
      refine ⟨0, P, by simp, fun n hn => ?_⟩
      have hb := hP n hn
      omega
  | deg + 1, P, hP => by
      let topVal : ℤ := m₀ + ((deg : ℤ) + 1)
      let P_top := lFilter2 P (fun n => n k₀ = topVal)
      let P_low := lFilter2 P (fun n => ¬ n k₀ = topVal)
      have hsplit : P_top + P_low = P := lFilter2_add_not P _
      let Q₁ : Laurent2 N := lInvVar2 k₀ * P_top
      have hvarQ₁ : lVar2 k₀ * Q₁ = P_top := by
        dsimp only [Q₁]
        rw [← mul_assoc, lVar2_mul_lInvVar2, one_mul]
      have hQ₁_supp : ∀ n ∈ Q₁.coeff.support, n k₀ = m₀ + (deg : ℤ) := by
        intro n hn
        rw [Finsupp.mem_support_iff, coeff_lInvVar2_mul] at hn
        have hmem : n + gridUnit k₀ ∈ P_top.coeff.support := Finsupp.mem_support_iff.mpr hn
        have htop := ((mem_support_lFilter2 P _).mp hmem).2
        have hk : (n + gridUnit k₀) k₀ = n k₀ + 1 := by simp [gridUnit_self_tu]
        dsimp only [topVal] at htop
        omega
      let P' : Laurent2 N := P_low - S * Q₁
      have hP'_bound : ∀ n ∈ P'.coeff.support, m₀ ≤ n k₀ ∧ n k₀ ≤ m₀ + (deg : ℤ) := by
        intro n hn
        rcases mem_support_sub2 hn with h1 | h2
        · have h1' := (mem_support_lFilter2 P _).mp h1
          have hb := hP n h1'.1
          dsimp only [topVal] at h1'
          omega
        · rcases mem_support_mul2 h2 with ⟨a, ha, b, hb, rfl⟩
          have ha0 := hS a ha
          have hb0 := hQ₁_supp b hb
          simp only [Pi.add_apply]
          omega
      obtain ⟨Q₂, R, hP'eq, hR⟩ := slice_div2 k₀ S hS m₀ deg P' hP'_bound
      refine ⟨Q₁ + Q₂, R, ?_, hR⟩
      have hstep : P = (lVar2 k₀ + S) * Q₁ + P' := by
        dsimp only [P']
        rw [add_mul, hvarQ₁]
        rw [← hsplit]
        ring
      rw [hstep, hP'eq]; ring

/-- If `F₀ = lVar2 k₁ + S₀` and `F₁ = lVar2 k₂ + S₁` (`k₁ ≠ k₂`, `S₀, S₁` independent of `k₁`)
and `F₀ * B₁ = F₁ * B₀`, then `∃ L, B₀ = L * F₀ ∧ B₁ = L * F₁`. -/
private lemma div_by_two_linear_forms {N : ℕ} {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂)
    (S₀ S₁ B₀ B₁ : Laurent2 N)
    (hS₀ : ∀ n ∈ S₀.coeff.support, n k₁ = 0)
    (hS₁ : ∀ n ∈ S₁.coeff.support, n k₁ = 0)
    (hS₁_k₂ : ∀ n ∈ S₁.coeff.support, n k₂ = 0)
    (hdet : (lVar2 k₁ + S₀) * B₁ = (lVar2 k₂ + S₁) * B₀) :
    ∃ L : Laurent2 N, B₀ = L * (lVar2 k₁ + S₀) ∧ B₁ = L * (lVar2 k₂ + S₁) := by
  let F₀ : Laurent2 N := lVar2 k₁ + S₀
  let F₁ : Laurent2 N := lVar2 k₂ + S₁
  have hF₁_ne : F₁ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Laurent2 N => p.coeff (gridUnit k₂)) h0
    simp only [F₁, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    have h1 : (lVar2 k₂).coeff (gridUnit k₂) = 1 := by simp [lVar2]
    have h2 : S₁.coeff (gridUnit k₂) = 0 := by
      by_contra hnz
      have hmem : gridUnit k₂ ∈ S₁.coeff.support := Finsupp.mem_support_iff.mpr hnz
      have hzero := hS₁_k₂ _ hmem
      rw [gridUnit_self_tu] at hzero
      omega
    linarith
  have hF₁_deg0 : ∀ n ∈ F₁.coeff.support, n k₁ = 0 := by
    intro n hn
    rcases mem_support_add2 hn with h1 | h2
    · have h1' : n = gridUnit k₂ := by
        by_contra hne_n
        have : (lVar2 k₂).coeff n = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hne_n]
        exact (Finsupp.mem_support_iff.mp h1) this
      rw [h1', gridUnit_ne_tu hne]
    · exact hS₁ n h2
  -- Case 1: S₀ = 0, so F₀ = lVar2 k₁ is a unit
  by_cases hS₀_zero : S₀ = 0
  · refine ⟨lInvVar2 k₁ * B₀, ?_, ?_⟩
    · simp only [hS₀_zero, add_zero]
      rw [mul_comm (lInvVar2 k₁ * B₀), ← mul_assoc, lVar2_mul_lInvVar2, one_mul]
    · have h1 : lVar2 k₁ * B₁ = F₁ * B₀ := by simpa [F₁, hS₀_zero] using hdet
      have h2 := congrArg (fun p => lInvVar2 k₁ * p) h1
      rw [← mul_assoc, lInvVar2_mul_lVar2, one_mul] at h2
      rw [h2]; ring
  -- Case 2: S₀ ≠ 0. Divide B₀ by F₀ in variable k₁!
  have hdiv : ∃ Q R : Laurent2 N, B₀ = F₀ * Q + R ∧ ∃ m₀ : ℤ, ∀ n ∈ R.coeff.support, n k₁ = m₀ := by
    by_cases hB₀ : B₀.coeff.support = ∅
    · have hB₀0 : B₀ = 0 := by
        ext n
        by_contra hnz
        have : n ∈ B₀.coeff.support := Finsupp.mem_support_iff.mpr hnz
        rw [hB₀] at this; exact Finset.notMem_empty n this
      exact ⟨0, 0, by simp [hB₀0], 0, fun _ h => by simp at h⟩
    · have hne_supp : B₀.coeff.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₀
      obtain ⟨nMin, hnMin_mem, hnMin⟩ := B₀.coeff.support.exists_min_image (fun n => n k₁) hne_supp
      obtain ⟨nMax, hnMax_mem, hnMax⟩ := B₀.coeff.support.exists_max_image (fun n => n k₁) hne_supp
      have hle : nMin k₁ ≤ nMax k₁ := hnMin nMax hnMax_mem
      let deg : ℕ := (nMax k₁ - nMin k₁).toNat
      obtain ⟨Q, R, hQR, hR⟩ := slice_div2 k₁ S₀ hS₀ (nMin k₁) deg B₀ (fun n hn => by
        have h1 := hnMin n hn
        have h2 := hnMax n hn
        dsimp only [deg]
        omega)
      exact ⟨Q, R, hQR, nMin k₁, hR⟩
  obtain ⟨Q, R, hB₀_eq, m₀, hR_deg⟩ := hdiv
  let W : Laurent2 N := B₁ - F₁ * Q
  have hFW : F₀ * W = F₁ * R := by
    dsimp only [W]
    rw [mul_sub]
    have : F₀ * B₁ = F₁ * (F₀ * Q + R) := by rw [← hB₀_eq]; exact hdet
    linear_combination this
  have hFR_deg : ∀ n ∈ (F₁ * R).coeff.support, n k₁ = m₀ := by
    intro n hn
    rcases mem_support_mul2 hn with ⟨a, ha, b, hb, rfl⟩
    simp only [Pi.add_apply, hF₁_deg0 a ha, hR_deg b hb, zero_add]
  have hW_zero : W = 0 := by
    by_contra hW_ne
    have hW_supp : W.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      apply hW_ne
      ext n
      by_contra hnz
      have : n ∈ W.coeff.support := Finsupp.mem_support_iff.mpr hnz
      rw [hem] at this; exact Finset.notMem_empty n this
    obtain ⟨nMin, hnMin_mem, hnMin⟩ := W.coeff.support.exists_min_image (fun n => n k₁) hW_supp
    obtain ⟨nMax, hnMax_mem, hnMax⟩ := W.coeff.support.exists_max_image (fun n => n k₁) hW_supp
    -- Top slice of F₀ * W at k₁-degree nMax k₁ + 1 is lVar2 k₁ * W_top ≠ 0
    let W_top := lFilter2 W (fun n => n k₁ = nMax k₁)
    have hWtop_ne : W_top ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Laurent2 N => p.coeff nMax) h0
      dsimp only [W_top] at hc
      rw [coeff_lFilter2_of_pos W (fun n => n k₁ = nMax k₁) rfl] at hc
      exact (Finsupp.mem_support_iff.mp hnMax_mem) hc
    have hTop_eq : lFilter2 (F₀ * W) (fun n => n k₁ = nMax k₁ + 1) = lVar2 k₁ * W_top := by
      ext n
      by_cases hdeg : n k₁ = nMax k₁ + 1
      · rw [coeff_lFilter2_of_pos _ _ hdeg]
        dsimp only [F₀]
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_lVar2_mul]
        have hSW0 : (S₀ * W).coeff n = 0 := by
          by_contra hnz
          rcases mem_support_mul2 (Finsupp.mem_support_iff.mpr hnz) with ⟨a, ha, b, hb, rfl⟩
          have ha0 := hS₀ a ha
          have hb_le := hnMax b hb
          simp only [Pi.add_apply] at hdeg
          omega
        rw [hSW0, add_zero, coeff_lVar2_mul, coeff_lFilter2_of_pos]
        simp [gridUnit_self_tu, hdeg]
      · rw [coeff_lFilter2_of_neg _ _ hdeg]
        symm
        by_contra hnz
        rw [coeff_lVar2_mul] at hnz
        have hmem := (mem_support_lFilter2 W _).mp (Finsupp.mem_support_iff.mpr hnz)
        have hsub : (n - gridUnit k₁) k₁ = n k₁ - 1 := by simp [gridUnit_self_tu]
        omega
    have hTop_ne : lFilter2 (F₀ * W) (fun n => n k₁ = nMax k₁ + 1) ≠ 0 := by
      rw [hTop_eq]
      intro h0
      have h1 := congrArg (fun p => lInvVar2 k₁ * p) h0
      rw [← mul_assoc, lInvVar2_mul_lVar2, one_mul, mul_zero] at h1
      exact hWtop_ne h1
    have hexTop : ∃ n ∈ (F₀ * W).coeff.support, n k₁ = nMax k₁ + 1 := by
      by_contra hnot; push_neg at hnot
      apply hTop_ne
      ext n
      by_cases hdeg : n k₁ = nMax k₁ + 1
      · rw [coeff_lFilter2_of_pos _ _ hdeg]
        by_contra hnz
        exact hnot n (Finsupp.mem_support_iff.mpr hnz) hdeg
      · rw [coeff_lFilter2_of_neg _ _ hdeg]; rfl
    -- Bottom slice of F₀ * W at k₁-degree nMin k₁ is S₀ * W_bot ≠ 0 (by NoZeroDivisors)
    let W_bot := lFilter2 W (fun n => n k₁ = nMin k₁)
    have hWbot_ne : W_bot ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Laurent2 N => p.coeff nMin) h0
      dsimp only [W_bot] at hc
      rw [coeff_lFilter2_of_pos W (fun n => n k₁ = nMin k₁) rfl] at hc
      exact (Finsupp.mem_support_iff.mp hnMin_mem) hc
    have hBot_eq : lFilter2 (F₀ * W) (fun n => n k₁ = nMin k₁) = S₀ * W_bot := by
      ext n
      by_cases hdeg : n k₁ = nMin k₁
      · rw [coeff_lFilter2_of_pos _ _ hdeg]
        dsimp only [F₀]
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_lVar2_mul]
        have hLW0 : W.coeff (n - gridUnit k₁) = 0 := by
          by_contra hnz
          have hb_ge := hnMin (n - gridUnit k₁) (Finsupp.mem_support_iff.mpr hnz)
          simp only [Pi.sub_apply, gridUnit_self_tu] at hb_ge
          omega
        rw [hLW0, zero_add]
        have hWsplit : W_bot + lFilter2 W (fun m => ¬ m k₁ = nMin k₁) = W := lFilter2_add_not W _
        rw [← hWsplit, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have hRest0 : (S₀ * lFilter2 W (fun m => ¬ m k₁ = nMin k₁)).coeff n = 0 := by
          by_contra hnz
          rcases mem_support_mul2 (Finsupp.mem_support_iff.mpr hnz) with ⟨a, ha, b, hb, rfl⟩
          have ha0 := hS₀ a ha
          have hb' := (mem_support_lFilter2 W _).mp hb
          have hb_ge := hnMin b hb'.1
          simp only [Pi.add_apply] at hdeg
          omega
        rw [hRest0, add_zero]
      · rw [coeff_lFilter2_of_neg _ _ hdeg]
        symm
        by_contra hnz
        rcases mem_support_mul2 (Finsupp.mem_support_iff.mpr hnz) with ⟨a, ha, b, hb, rfl⟩
        have ha0 := hS₀ a ha
        have hb0 := ((mem_support_lFilter2 W _).mp hb).2
        apply hdeg
        simp [ha0, hb0]
    have hBot_ne : lFilter2 (F₀ * W) (fun n => n k₁ = nMin k₁) ≠ 0 := by
      rw [hBot_eq]
      exact mul_ne_zero hS₀_zero hWbot_ne
    have hexBot : ∃ n ∈ (F₀ * W).coeff.support, n k₁ = nMin k₁ := by
      by_contra hnot; push_neg at hnot
      apply hBot_ne
      ext n
      by_cases hdeg : n k₁ = nMin k₁
      · rw [coeff_lFilter2_of_pos _ _ hdeg]
        by_contra hnz
        exact hnot n (Finsupp.mem_support_iff.mpr hnz) hdeg
      · rw [coeff_lFilter2_of_neg _ _ hdeg]; rfl
    obtain ⟨nT, hnT_supp, hnT_deg⟩ := hexTop
    obtain ⟨nB, hnB_supp, hnB_deg⟩ := hexBot
    rw [hFW] at hnT_supp hnB_supp
    have h1 := hFR_deg nT hnT_supp
    have h2 := hFR_deg nB hnB_supp
    have h3 : nMin k₁ ≤ nMax k₁ := hnMin nMax hnMax_mem
    omega
  have hFR0 : F₁ * R = 0 := by rw [← hFW, hW_zero, mul_zero]
  have hR0 : R = 0 := (mul_eq_zero.mp hFR0).resolve_left hF₁_ne
  refine ⟨Q, ?_, ?_⟩
  · rw [hB₀_eq, hR0, add_zero, mul_comm]
  · have : B₁ = F₁ * Q := sub_eq_zero.mp hW_zero
    rw [this, mul_comm]

/-- Factorization of `det2 F_J B = 0` for `F_J = ∑_{k ∈ J} planarCol k • lVar2 k` (`J` nonempty). -/
private lemma factor_det2_FJ {N : ℕ} (J : Finset (Fin N)) (hJne : J.Nonempty)
    (B : Fin 2 → Laurent2 N)
    (hdet : det2 (fun j => ∑ k ∈ J, cL2 (planarCol k j) * lVar2 k) B = 0) :
    ∃ L : Laurent2 N, ∀ j : Fin 2,
      B j = L * (∑ k ∈ J, cL2 (planarCol k j) * lVar2 k) := by
  let FJ : Fin 2 → Laurent2 N := fun j => ∑ k ∈ J, cL2 (planarCol k j) * lVar2 k
  by_cases hcard : J.card = 1
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hFJ0 : FJ 0 = lVar2 i₀ := by
      simp only [FJ, Finset.sum_singleton, planarCol, Matrix.cons_val_zero]
      exact one_mul (lVar2 i₀)
    have hFJ1 : FJ 1 = cL2 (i₀.1 : ℝ) * lVar2 i₀ := by
      simp [FJ, planarCol]
    have hdet' : lVar2 i₀ * B 1 - cL2 (i₀.1 : ℝ) * lVar2 i₀ * B 0 = 0 := by
      simpa [det2, FJ, hFJ0, hFJ1] using hdet
    refine ⟨lInvVar2 i₀ * B 0, fun j => ?_⟩
    fin_cases j
    · change B 0 = lInvVar2 i₀ * B 0 * FJ 0
      rw [hFJ0, mul_comm (lInvVar2 i₀ * B 0), ← mul_assoc, lVar2_mul_lInvVar2, one_mul]
    · change B 1 = lInvVar2 i₀ * B 0 * FJ 1
      rw [hFJ1]
      have hB1 : lVar2 i₀ * B 1 = cL2 (i₀.1 : ℝ) * lVar2 i₀ * B 0 := sub_eq_zero.mp hdet'
      have h2 := congrArg (fun p => lInvVar2 i₀ * p) hB1
      rw [← mul_assoc, lInvVar2_mul_lVar2, one_mul] at h2
      rw [h2]; ring
  · have hge2 : 1 < J.card := lt_of_le_of_ne (Finset.one_le_card.mpr hJne) (Ne.symm hcard)
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hge2
    let z₁ : ℝ := (k₁.1 : ℝ)
    let z₂ : ℝ := (k₂.1 : ℝ)
    have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr fun h => hne (Fin.ext (Nat.cast_injective h).symm)
    -- Invertible 2×2 change of basis:
    -- G₀ = (z₂ * FJ 0 - FJ 1) / (z₂ - z₁) = lVar2 k₁ + S₀
    -- G₁ = (-z₁ * FJ 0 + FJ 1) / (z₂ - z₁) = lVar2 k₂ + S₁
    let α : ℝ := (z₂ - z₁)⁻¹
    let G₀ : Laurent2 N := cL2 (α * z₂) * FJ 0 - cL2 α * FJ 1
    let G₁ : Laurent2 N := cL2 (-α * z₁) * FJ 0 + cL2 α * FJ 1
    let C₀ : Laurent2 N := cL2 (α * z₂) * B 0 - cL2 α * B 1
    let C₁ : Laurent2 N := cL2 (-α * z₁) * B 0 + cL2 α * B 1
    let J' : Finset (Fin N) := (J.erase k₁).erase k₂
    let S₀ : Laurent2 N := ∑ k ∈ J', cL2 (α * (z₂ - (k.1 : ℝ))) * lVar2 k
    let S₁ : Laurent2 N := ∑ k ∈ J', cL2 (α * ((k.1 : ℝ) - z₁)) * lVar2 k
    have hG₀_eq : G₀ = lVar2 k₁ + S₀ := by
      dsimp only [G₀, FJ, S₀]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin N,
          cL2 (α * z₂) * (cL2 (planarCol k 0) * lVar2 k) -
            cL2 α * (cL2 (planarCol k 1) * lVar2 k) =
          cL2 (α * (z₂ - (k.1 : ℝ))) * lVar2 k := fun k => by
        simp only [planarCol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [← mul_assoc, ← mul_assoc, ← cL2_mul, ← cL2_mul, ← sub_mul, ← cL2_sub]
        congr 2; ring
      simp_rw [hterm]
      rw [← Finset.add_sum_erase J _ hk₁]
      have hk₂' : k₂ ∈ J.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, hk₂⟩
      rw [← Finset.add_sum_erase (J.erase k₁) _ hk₂']
      have hc1 : cL2 (α * (z₂ - (k₁.1 : ℝ))) = (1 : Laurent2 N) := by
        have : α * (z₂ - (k₁.1 : ℝ)) = 1 := inv_mul_cancel₀ hdz
        rw [this]; rfl
      have hc2 : cL2 (α * (z₂ - (k₂.1 : ℝ))) = (0 : Laurent2 N) := by
        have : α * (z₂ - (k₂.1 : ℝ)) = 0 := by dsimp only [z₂]; ring
        rw [this]; ext n; simp [cL2]
      rw [hc1, one_mul, hc2, zero_mul, zero_add]
    have hG₁_eq : G₁ = lVar2 k₂ + S₁ := by
      dsimp only [G₁, FJ, S₁]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ k : Fin N,
          cL2 (-α * z₁) * (cL2 (planarCol k 0) * lVar2 k) +
            cL2 α * (cL2 (planarCol k 1) * lVar2 k) =
          cL2 (α * ((k.1 : ℝ) - z₁)) * lVar2 k := fun k => by
        simp only [planarCol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [← mul_assoc, ← mul_assoc, ← cL2_mul, ← cL2_mul, ← add_mul, ← cL2_add]
        congr 2; ring
      simp_rw [hterm]
      rw [← Finset.add_sum_erase J _ hk₁]
      have hk₂' : k₂ ∈ J.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, hk₂⟩
      rw [← Finset.add_sum_erase (J.erase k₁) _ hk₂']
      have hc1 : cL2 (α * ((k₁.1 : ℝ) - z₁)) = (0 : Laurent2 N) := by
        have : α * ((k₁.1 : ℝ) - z₁) = 0 := by dsimp only [z₁]; ring
        rw [this]; ext n; simp [cL2]
      have hc2 : cL2 (α * ((k₂.1 : ℝ) - z₁)) = (1 : Laurent2 N) := by
        have : α * ((k₂.1 : ℝ) - z₁) = 1 := inv_mul_cancel₀ hdz
        rw [this]; rfl
      rw [hc1, zero_mul, zero_add, hc2, one_mul]
    have hS₀_k₁ : ∀ n ∈ S₀.coeff.support, n k₁ = 0 := by
      intro n hn
      rcases mem_support_finset_sum2 J' _ hn with ⟨k, hk, hnk⟩
      have hne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Finsupp.mem_support_iff, coeff_cL2_mul] at hnk
      have hn_eq : n = gridUnit k := by
        by_contra hneq
        have : (lVar2 k).coeff n = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hneq]
        rw [this, mul_zero] at hnk; exact hnk rfl
      rw [hn_eq, gridUnit_ne_tu hne1.symm]
    have hS₁_k₁ : ∀ n ∈ S₁.coeff.support, n k₁ = 0 := by
      intro n hn
      rcases mem_support_finset_sum2 J' _ hn with ⟨k, hk, hnk⟩
      have hne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Finsupp.mem_support_iff, coeff_cL2_mul] at hnk
      have hn_eq : n = gridUnit k := by
        by_contra hneq
        have : (lVar2 k).coeff n = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hneq]
        rw [this, mul_zero] at hnk; exact hnk rfl
      rw [hn_eq, gridUnit_ne_tu hne1.symm]
    have hS₁_k₂ : ∀ n ∈ S₁.coeff.support, n k₂ = 0 := by
      intro n hn
      rcases mem_support_finset_sum2 J' _ hn with ⟨k, hk, hnk⟩
      have hne2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
      rw [Finsupp.mem_support_iff, coeff_cL2_mul] at hnk
      have hn_eq : n = gridUnit k := by
        by_contra hneq
        have : (lVar2 k).coeff n = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hneq]
        rw [this, mul_zero] at hnk; exact hnk rfl
      rw [hn_eq, gridUnit_ne_tu hne2.symm]
    have hdetGC : (lVar2 k₁ + S₀) * C₁ = (lVar2 k₂ + S₁) * C₀ := by
      rw [← hG₀_eq, ← hG₁_eq]
      have hdet0 : FJ 0 * B 1 - FJ 1 * B 0 = 0 := hdet
      have hdiff : G₀ * C₁ - G₁ * C₀ =
          (cL2 (α * z₂) * cL2 α + cL2 (-α * z₁) * cL2 α) * (FJ 0 * B 1 - FJ 1 * B 0) := by
        dsimp only [G₀, G₁, C₀, C₁]; ring
      rw [hdet0, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    obtain ⟨L, hC₀, hC₁⟩ := div_by_two_linear_forms hne S₀ S₁ C₀ C₁ hS₀_k₁ hS₁_k₁ hS₁_k₂ hdetGC
    rw [← hG₀_eq] at hC₀
    rw [← hG₁_eq] at hC₁
    -- Recover B 0 = C₀ + C₁ and B 1 = z₁ * C₀ + z₂ * C₁
    have hB0_rec : B 0 = C₀ + C₁ := by
      dsimp only [C₀, C₁]
      have h1 : cL2 (α * z₂) + cL2 (-α * z₁) = (1 : Laurent2 N) := by
        rw [← cL2_add]
        have : α * z₂ + -α * z₁ = 1 := by
          have := inv_mul_cancel₀ hdz; linear_combination this
        rw [this]; rfl
      linear_combination (B 0) * h1.symm
    have hFJ0_rec : FJ 0 = G₀ + G₁ := by
      dsimp only [G₀, G₁]
      have h1 : cL2 (α * z₂) + cL2 (-α * z₁) = (1 : Laurent2 N) := by
        rw [← cL2_add]
        have : α * z₂ + -α * z₁ = 1 := by
          have := inv_mul_cancel₀ hdz; linear_combination this
        rw [this]; rfl
      linear_combination (FJ 0) * h1.symm
    have hB1_rec : B 1 = cL2 z₁ * C₀ + cL2 z₂ * C₁ := by
      dsimp only [C₀, C₁]
      have h1 : cL2 z₁ * cL2 (α * z₂) + cL2 z₂ * cL2 (-α * z₁) = (0 : Laurent2 N) := by
        rw [← cL2_mul, ← cL2_mul, ← cL2_add]
        have : z₁ * (α * z₂) + z₂ * (-α * z₁) = 0 := by ring
        rw [this]; ext n; simp [cL2]
      have h2 : cL2 z₂ * cL2 α - cL2 z₁ * cL2 α = (1 : Laurent2 N) := by
        rw [← cL2_mul, ← cL2_mul, ← cL2_sub]
        have : z₂ * α - z₁ * α = 1 := by
          have := inv_mul_cancel₀ hdz; linear_combination this
        rw [this]; rfl
      linear_combination -(B 0) * h1 - (B 1) * h2
    have hFJ1_rec : FJ 1 = cL2 z₁ * G₀ + cL2 z₂ * G₁ := by
      dsimp only [G₀, G₁]
      have h1 : cL2 z₁ * cL2 (α * z₂) + cL2 z₂ * cL2 (-α * z₁) = (0 : Laurent2 N) := by
        rw [← cL2_mul, ← cL2_mul, ← cL2_add]
        have : z₁ * (α * z₂) + z₂ * (-α * z₁) = 0 := by ring
        rw [this]; ext n; simp [cL2]
      have h2 : cL2 z₂ * cL2 α - cL2 z₁ * cL2 α = (1 : Laurent2 N) := by
        rw [← cL2_mul, ← cL2_mul, ← cL2_sub]
        have : z₂ * α - z₁ * α = 1 := by
          have := inv_mul_cancel₀ hdz; linear_combination this
        rw [this]; rfl
      linear_combination -(FJ 0) * h1 - (FJ 1) * h2
    refine ⟨L, fun j => ?_⟩
    fin_cases j
    · change B 0 = L * FJ 0
      rw [hB0_rec, hFJ0_rec, hC₀, hC₁]; ring
    · change B 1 = L * FJ 1
      rw [hB1_rec, hFJ1_rec, hC₀, hC₁]; ring

end Laurent2D

section DescendingRecurrence

/-- Descending recurrence `H_i(n)` on `{n | x i ∈ missedSet K X Q t_n}` with top cutoff `M_top`. -/
private noncomputable def H_rec {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (g : (Fin N → ℤ) → (Fin 2 → ℝ))
    (M_top : ℤ) (i : Fin N) (n : Fin N → ℤ) : ℝ :=
  if hlt : n i < M_top then
    if x i ∈ missedSet K X Q (gridPoint w x n) then
      g n 0 - ∑ k ∈ (Finset.univ.erase i).attach,
        H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k.1)
    else 0
  else 0
termination_by (M_top - n i).toNat
decreasing_by
  have hki : k.1 ≠ i := (Finset.mem_erase.mp k.2).1
  have hcoord : (n + gridUnit i - gridUnit k.1) i = n i + 1 := by
    simp [gridUnit_self_tu, gridUnit_ne_tu hki.symm]
  omega

private lemma H_rec_unfold {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (g : (Fin N → ℤ) → (Fin 2 → ℝ))
    (M_top : ℤ) (i : Fin N) (n : Fin N → ℤ) :
    H_rec K X Q w x g M_top i n =
      if n i < M_top then
        if x i ∈ missedSet K X Q (gridPoint w x n) then
          g n 0 - ∑ k ∈ Finset.univ.erase i,
            H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k)
        else 0
      else 0 := by
  conv_lhs => rw [H_rec]
  by_cases hlt : n i < M_top
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases hmiss : x i ∈ missedSet K X Q (gridPoint w x n)
    · simp only [hmiss, ↓reduceIte]
      congr 1
      exact Finset.sum_attach (Finset.univ.erase i)
        (fun k => H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k))
    · simp [hmiss]
  · simp [hlt]

private lemma H_rec_eq_zero_of_ge {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (g : (Fin N → ℤ) → (Fin 2 → ℝ))
    (M_top : ℤ) (i : Fin N) (n : Fin N → ℤ) (hge : M_top ≤ n i) :
    H_rec K X Q w x g M_top i n = 0 := by
  rw [H_rec_unfold]
  simp [not_lt.mpr hge]

private lemma H_rec_eq_zero_of_not_missed {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (g : (Fin N → ℤ) → (Fin 2 → ℝ))
    (M_top : ℤ) (i : Fin N) (n : Fin N → ℤ)
    (hnot : x i ∉ missedSet K X Q (gridPoint w x n)) :
    H_rec K X Q w x g M_top i n = 0 := by
  rw [H_rec_unfold]
  by_cases hlt : n i < M_top
  · simp [hlt, hnot]
  · simp [hlt]

/-- Eq. (9.1) (`plane`): for every `n` with `x i ∈ missedSet K X Q t_n`,
`g n = ∑ k, H_i(n + e_i - e_k) • v_k`. -/
private lemma H_rec_plane {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ frontier K)
    {w : EuclideanSpace ℝ (Fin d)} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ X \ Q)
    {g : (Fin N → ℤ) → (Fin 2 → ℝ)}
    (hdet_g : ∀ m : Fin N → ℤ,
      gridPoint w x m ∉ (⋃ q ∈ Q, (fun p => p + q) '' interior K) →
      ∑ k : Fin N, det2 (planarCol k) (g (m - gridUnit k)) = 0)
    (M_top : ℤ) (i : Fin N) (hM : ∀ n, g n ≠ 0 → n i < M_top) :
    ∀ (steps : ℕ) (n : Fin N → ℤ),
      (M_top - n i).toNat ≤ steps →
      x i ∈ missedSet K X Q (gridPoint w x n) →
      ∀ j : Fin 2, g n j =
        ∑ k : Fin N, H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k) * planarCol k j := by
  intro steps
  induction steps with
  | zero =>
      intro n hst _ j
      have hge : M_top ≤ n i := by omega
      have hgn0 : g n = 0 := by
        by_contra hne
        exact absurd (hM n hne) (not_lt.mpr hge)
      rw [hgn0, Pi.zero_apply]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk_ge : M_top ≤ (n + gridUnit i - gridUnit k) i := by
        by_cases hki : k = i
        · subst hki; simp [hge]
        · have : (n + gridUnit i - gridUnit k) i = n i + 1 := by
            simp [gridUnit_self_tu, gridUnit_ne_tu (Ne.symm hki)]
          omega
      rw [H_rec_eq_zero_of_ge _ _ _ _ _ _ _ _ _ hk_ge, zero_mul]
  | succ steps ih =>
      intro n hst hmiss j
      by_cases hge : M_top ≤ n i
      · exact ih n (by omega) hmiss j
      have hlt : n i < M_top := not_le.mp hge
      have hcoord0 : g n 0 =
          ∑ k : Fin N, H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k) * planarCol k 0 := by
        simp only [planarCol, Matrix.cons_val_zero, mul_one]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hself : n + gridUnit i - gridUnit i = n := add_sub_cancel_right n (gridUnit i)
        rw [hself, H_rec_unfold]
        simp only [hlt, hmiss, ↓reduceIte]
        ring
      fin_cases j
      · exact hcoord0
      · -- Coordinate 1 via determinant equation at m = n + e_i and antisymmetry of det2
        have hnotUQ : gridPoint w x (n + gridUnit i) ∉
            (⋃ q ∈ Q, (fun p => p + q) '' interior K) :=
          gridPoint_add_not_mem_UQ_of_missed hmiss
        have hdet0 := hdet_g (n + gridUnit i) hnotUQ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at hdet0
        have hih_k : ∀ k ∈ Finset.univ.erase i,
            ∀ j' : Fin 2, g (n + gridUnit i - gridUnit k) j' =
              ∑ l : Fin N,
                H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k + gridUnit i - gridUnit l) *
                  planarCol l j' := by
          intro k hk j'
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hstep_k : (M_top - (n + gridUnit i - gridUnit k) i).toNat ≤ steps := by
            have : (n + gridUnit i - gridUnit k) i = n i + 1 := by
              simp [gridUnit_self_tu, gridUnit_ne_tu hki.symm]
            omega
          exact ih (n + gridUnit i - gridUnit k) hstep_k
            (missedSet_shift_preserve hK hX hx hmiss k) j'
        have hdet_erased :
            ∑ k ∈ Finset.univ.erase i, det2 (planarCol k) (g (n + gridUnit i - gridUnit k)) =
            ∑ k ∈ Finset.univ.erase i, ∑ l : Fin N,
              H_rec K X Q w x g M_top i (n + gridUnit i + gridUnit i - gridUnit k - gridUnit l) *
                det2 (planarCol k) (planarCol l) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have h0 := hih_k k hk 0
          have h1 := hih_k k hk 1
          dsimp only [det2]
          rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hidx : n + gridUnit i - gridUnit k + gridUnit i - gridUnit l =
              n + gridUnit i + gridUnit i - gridUnit k - gridUnit l := by abel
          rw [hidx]; ring
        -- Antisymmetry: ∑_k ∑_l H(n + 2 e_i - e_k - e_l) * det2(v_k, v_l) = 0
        have hantisym :
            ∑ k : Fin N, ∑ l : Fin N,
              H_rec K X Q w x g M_top i (n + gridUnit i + gridUnit i - gridUnit k - gridUnit l) *
                det2 (planarCol k) (planarCol l) = 0 := by
          set S := ∑ k : Fin N, ∑ l : Fin N,
            H_rec K X Q w x g M_top i (n + gridUnit i + gridUnit i - gridUnit k - gridUnit l) *
              det2 (planarCol k) (planarCol l)
          have hneg : S = -S := by
            dsimp only [S]
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hidx : n + gridUnit i + gridUnit i - gridUnit l - gridUnit k =
                n + gridUnit i + gridUnit i - gridUnit k - gridUnit l := by abel
            have hd2 : det2 (planarCol l) (planarCol k) = -det2 (planarCol k) (planarCol l) := by
              dsimp only [det2]; ring
            rw [hidx, hd2]; ring
          linarith
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hantisym
        have hi_term :
            ∑ l : Fin N,
              H_rec K X Q w x g M_top i (n + gridUnit i + gridUnit i - gridUnit i - gridUnit l) *
                det2 (planarCol i) (planarCol l) =
            det2 (planarCol i)
              (fun j' => ∑ l : Fin N,
                H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit l) * planarCol l j') := by
          dsimp only [det2]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hidx : n + gridUnit i + gridUnit i - gridUnit i - gridUnit l =
              n + gridUnit i - gridUnit l := by abel
          rw [hidx]; ring
        have hdet_eq : det2 (planarCol i) (g n) =
            det2 (planarCol i)
              (fun j' => ∑ l : Fin N,
                H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit l) * planarCol l j') := by
          linarith
        dsimp only [det2] at hdet_eq
        have hcoord0' : g n 0 =
            ∑ l : Fin N, H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit l) * planarCol l 0 :=
          hcoord0
        simp only [planarCol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          one_mul, mul_one] at hdet_eq hcoord0'
        rw [hcoord0'] at hdet_eq
        have h1 : g n 1 =
            ∑ l : Fin N, H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit l) * (l.1 : ℝ) := by
          linear_combination hdet_eq
        simpa [planarCol] using h1

/-- Step 2: `H_i(m) ≠ 0` traces forward by nonnegative integer combinations of `e_i - e_l` to
some `n' ∈ supp g`. -/
private lemma H_rec_ne_zero_trace {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (g : (Fin N → ℤ) → (Fin 2 → ℝ))
    (M_top : ℤ) (i : Fin N) :
    ∀ (steps : ℕ) (m : Fin N → ℤ),
      (M_top - m i).toNat ≤ steps →
      H_rec K X Q w x g M_top i m ≠ 0 →
      ∃ (n' : Fin N → ℤ) (c : Fin N → ℕ),
        g n' ≠ 0 ∧ n' = m + ∑ l : Fin N, (c l : ℤ) • (gridUnit i - gridUnit l) := by
  intro steps
  induction steps with
  | zero =>
      intro m hst hne
      have hge : M_top ≤ m i := by omega
      exact absurd (H_rec_eq_zero_of_ge _ _ _ _ _ _ _ _ _ hge) hne
  | succ steps ih =>
      intro m hst hne
      by_cases hge : M_top ≤ m i
      · exact absurd (H_rec_eq_zero_of_ge _ _ _ _ _ _ _ _ _ hge) hne
      have hlt : m i < M_top := not_le.mp hge
      by_cases hgm : g m ≠ 0
      · exact ⟨m, fun _ => 0, hgm, by simp⟩
      have hgm0 : g m 0 = 0 := by rw [not_not.mp hgm]; rfl
      rw [H_rec_unfold] at hne
      have hmiss : x i ∈ missedSet K X Q (gridPoint w x m) := by
        by_contra hnot; simp [hlt, hnot] at hne
      simp only [hlt, hmiss, ↓reduceIte, hgm0, zero_sub, neg_ne_zero] at hne
      have hex : ∃ k ∈ Finset.univ.erase i,
          H_rec K X Q w x g M_top i (m + gridUnit i - gridUnit k) ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hne (Finset.sum_eq_zero hall)
      obtain ⟨k, hk, hne_k⟩ := hex
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hstep_k : (M_top - (m + gridUnit i - gridUnit k) i).toNat ≤ steps := by
        have : (m + gridUnit i - gridUnit k) i = m i + 1 := by
          simp [gridUnit_self_tu, gridUnit_ne_tu hki.symm]
        omega
      obtain ⟨n', c, hgn', hn'eq⟩ := ih (m + gridUnit i - gridUnit k) hstep_k hne_k
      refine ⟨n', Function.update c k (c k + 1), hgn', ?_⟩
      rw [hn'eq]
      have hsum_upd :
          ∑ l : Fin N, ((Function.update c k (c k + 1) l : ℕ) : ℤ) • (gridUnit i - gridUnit l) =
          (gridUnit i - gridUnit k) + ∑ l : Fin N, (c l : ℤ) • (gridUnit i - gridUnit l) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase (Finset.univ) (fun l => (c l : ℤ) • (gridUnit i - gridUnit l))
            (Finset.mem_univ k)]
        have hrest : ∑ l ∈ Finset.univ.erase k,
            ((Function.update c k (c k + 1) l : ℕ) : ℤ) • (gridUnit i - gridUnit l) =
            ∑ l ∈ Finset.univ.erase k, (c l : ℤ) • (gridUnit i - gridUnit l) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          simp [Function.update_of_ne (Finset.mem_erase.mp hl).1]
        rw [hrest, Function.update_self, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rw [hsum_upd]
      abel

/-- Step 2 consequence: `H_i(n + e_i - e_k) ≠ 0` implies `t_n - x_k` illuminates `x_i`. -/
private lemma illuminates_of_H_rec_ne_zero {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ frontier K)
    {w : EuclideanSpace ℝ (Fin d)} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ X \ Q)
    {g : (Fin N → ℤ) → (Fin 2 → ℝ)}
    (hg_int : ∀ n, g n ≠ 0 → gridPoint w x n ∈ interior K)
    (M_top : ℤ) {i k : Fin N} {n : Fin N → ℤ}
    (hne : H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k) ≠ 0) :
    Illuminates K (gridPoint w x n - x k) (x i) := by
  obtain ⟨n', c, hgn', hn'eq⟩ :=
    H_rec_ne_zero_trace K X Q w x g M_top i
      (M_top - (n + gridUnit i - gridUnit k) i).toNat (n + gridUnit i - gridUnit k) le_rfl hne
  have htn'_int : gridPoint w x n' ∈ interior K := hg_int n' hgn'
  have htn'_eq : gridPoint w x n' =
      gridPoint w x n + (x i - x k) + ∑ l : Fin N, (c l : ℝ) • (x i - x l) := by
    rw [hn'eq, gridPoint_add_tu, gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
    have hsum_eq :
        ∑ p : Fin N, ((∑ l : Fin N, (c l : ℤ) • (gridUnit i - gridUnit l)) p : ℝ) • x p =
        ∑ l : Fin N, (c l : ℝ) • (x i - x l) := by
      have hcoord : ∀ p : Fin N,
          ((∑ l : Fin N, (c l : ℤ) • (gridUnit i - gridUnit l)) p : ℝ) =
          ∑ l : Fin N, (c l : ℝ) * ((gridUnit i p : ℝ) - (gridUnit l p : ℝ)) := by
        intro p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sum,
          Int.cast_mul, Int.cast_natCast, Int.cast_sub]
      simp_rw [hcoord, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib]
      have hs : ∀ q : Fin N, ∑ p : Fin N, (gridUnit q p : ℝ) • x p = x q := fun q => by
        rw [Finset.sum_eq_single q]
        · rw [gridUnit_self_tu, Int.cast_one, one_smul]
        · intro p _ hpq; rw [gridUnit_ne_tu hpq, Int.cast_zero, zero_smul]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      rw [← Finset.smul_sum, ← Finset.smul_sum, hs i, hs l]
    rw [hsum_eq]; abel
  set S : ℝ := 1 + ∑ l : Fin N, (c l : ℝ)
  have hS_pos : 0 < S := by
    dsimp only [S]
    have : 0 ≤ ∑ l : Fin N, (c l : ℝ) := Finset.sum_nonneg fun l _ => Nat.cast_nonneg _
    linarith
  refine ⟨1 / S, by positivity, ?_⟩
  have hid : x i + (1 / S) • (gridPoint w x n - x k) =
      (1 / S) • gridPoint w x n' + ∑ l : Fin N, ((c l : ℝ) / S) • x l := by
    have h1 : S • (x i + (1 / S) • (gridPoint w x n - x k)) =
        gridPoint w x n' + ∑ l : Fin N, (c l : ℝ) • x l := by
      rw [smul_add, smul_smul, mul_one_div_cancel (ne_of_gt hS_pos), one_smul, htn'_eq]
      dsimp only [S]
      rw [add_smul, one_smul, Finset.sum_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      abel
    have h2 := congrArg (fun z => (1 / S) • z) h1
    rw [smul_smul, one_div_mul_cancel (ne_of_gt hS_pos), one_smul, smul_add, Finset.smul_sum] at h2
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, one_div_mul_eq_div]
  rw [hid]
  set C : ℝ := ∑ l : Fin N, (c l : ℝ)
  by_cases hC0 : C = 0
  · have hc0 : ∀ l : Fin N, (c l : ℝ) = 0 := fun l => by
      have hle := Finset.single_le_sum (fun m _ => (Nat.cast_nonneg (c m) : (0 : ℝ) ≤ c m))
        (Finset.mem_univ l)
      linarith [Nat.cast_nonneg (α := ℝ) (c l)]
    have hS1 : S = 1 := by dsimp only [S]; linarith
    simp [hS1, hc0, htn'_int]
  · have hC_pos : 0 < C := lt_of_le_of_ne
      (Finset.sum_nonneg fun l _ => Nat.cast_nonneg _) (Ne.symm hC0)
    set y : EuclideanSpace ℝ (Fin d) := ∑ l : Fin N, ((c l : ℝ) / C) • x l
    have hyK : y ∈ K := by
      apply hK.1.sum_mem
      · intro l _; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hC_pos)
      · rw [← Finset.sum_div, div_self (ne_of_gt hC_pos)]
      · intro l _; exact hK.frontier_subset (hX (Finset.mem_sdiff.mp (hx l)).1)
    have hmem : (1 / S) • gridPoint w x n' + (C / S) • y ∈ openSegment ℝ (gridPoint w x n') y := by
      refine ⟨1 / S, C / S, by positivity, by positivity, ?_, rfl⟩
      rw [← add_div, div_self (ne_of_gt hS_pos)]
    have hy_eq : ∑ l : Fin N, ((c l : ℝ) / S) • x l = (C / S) • y := by
      dsimp only [y]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul]
      congr 1
      have hCne : C ≠ 0 := ne_of_gt hC_pos
      field_simp
    rw [hy_eq]
    exact hK.1.openSegment_interior_closure_subset_interior htn'_int (subset_closure hyK) hmem

end DescendingRecurrence

section ConeFiniteness

/-- Step 3: On a witness cone `Γ_i = {n | ∀ q, 0 ≤ ⟨u q, t_n - q⟩}`, `H_i` has finite support. -/
private lemma H_rec_finite_support_on_cone {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ frontier K)
    {w : EuclideanSpace ℝ (Fin d)} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ X \ Q)
    {g : (Fin N → ℤ) → (Fin 2 → ℝ)}
    (hg_fin : (Function.support g).Finite)
    (hdet_g : ∀ m : Fin N → ℤ,
      gridPoint w x m ∉ (⋃ q ∈ Q, (fun p => p + q) '' interior K) →
      ∑ k : Fin N, det2 (planarCol k) (g (m - gridUnit k)) = 0)
    (M_top : ℤ) (i : Fin N) (hM : ∀ n, g n ≠ 0 → n i < M_top)
    (u : ↥Q → EuclideanSpace ℝ (Fin d))
    (hu : ∀ q : ↥Q, IsUnitOutwardNormal K (x i) (u q)) :
    {n : Fin N → ℤ | (∀ q : ↥Q, 0 ≤ inner ℝ (u q) (gridPoint w x n - q.1)) ∧
      H_rec K X Q w x g M_top i n ≠ 0}.Finite := by
  let inCone (n : Fin N → ℤ) : Prop :=
    ∀ q : ↥Q, 0 ≤ inner ℝ (u q) (gridPoint w x n - q.1)
  let τ (n : Fin N → ℤ) : ↥Q → ℝ :=
    fun q => inner ℝ (u q) (gridPoint w x n - q.1)
  let ht (n : Fin N → ℤ) : ℝ := ∑ q : ↥Q, τ n q
  let Di (k : Fin N) (q : ↥Q) : ℝ := inner ℝ (u q) (x i - x k)
  let δ (k : Fin N) : ℝ := ∑ q : ↥Q, Di k q
  have hDi_nn : ∀ k q, 0 ≤ Di k q := fun k q => by
    dsimp only [Di]
    rw [inner_sub_right]
    have hxkK : x k ∈ K := hK.frontier_subset (hX (Finset.mem_sdiff.mp (hx k)).1)
    linarith [(hu q).2.2 (x k) hxkK]
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k => Finset.sum_nonneg fun q _ => hDi_nn k q
  have hτ_shift : ∀ n k, ∀ q, τ (n + gridUnit i - gridUnit k) q = τ n q + Di k q := by
    intro n k q
    dsimp only [τ, Di]
    rw [gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
    have : gridPoint w x n + x i - x k - q.1 = (gridPoint w x n - q.1) + (x i - x k) := by abel
    rw [this, inner_add_right]
  have hht_shift : ∀ n k, ht (n + gridUnit i - gridUnit k) = ht n + δ k := by
    intro n k
    dsimp only [ht, δ]
    simp_rw [hτ_shift]
    exact Finset.sum_add_distrib
  have hht_add_sub : ∀ s k, ht (s + gridUnit k) = ht (s + gridUnit i) - δ k := by
    intro s k
    have h1 := hht_shift (s + gridUnit k) k
    have hidx : s + gridUnit k + gridUnit i - gridUnit k = s + gridUnit i := by abel
    rw [hidx] at h1
    linarith
  have hτ_add_sub : ∀ s k q, τ (s + gridUnit k) q = τ (s + gridUnit i) q - Di k q := by
    intro s k q
    have h1 := hτ_shift (s + gridUnit k) k q
    have hidx : s + gridUnit k + gridUnit i - gridUnit k = s + gridUnit i := by abel
    rw [hidx] at h1
    linarith
  let J : Finset (Fin N) := Finset.univ.filter fun k => δ k = 0
  have hiJ : i ∈ J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    simp [δ, Di]
  have hJ_Di0 : ∀ k ∈ J, ∀ q, Di k q = 0 := by
    intro k hk q
    have h0 : ∑ q' : ↥Q, Di k q' = 0 := (Finset.mem_filter.mp hk).2
    have hle := Finset.single_le_sum (fun q' _ => hDi_nn k q') (Finset.mem_univ q)
    linarith [hDi_nn k q]
  have hnotJ_pos : ∀ k, k ∉ J → 0 < δ k := by
    intro k hk
    have hne : δ k ≠ 0 := fun h0 => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0⟩)
    exact lt_of_le_of_ne (hδ_nn k) (Ne.symm hne)
  have hinCone_miss : ∀ n, inCone n → x i ∈ missedSet K X Q (gridPoint w x n) := fun n hn =>
    mem_missedSet_of_witnessMap (hx i) (fun q => ⟨hu q, hn q⟩)
  -- Laurent setup
  let F : Fin 2 → Laurent2 N := fun j => ∑ k : Fin N, cL2 (planarCol k j) * lVar2 k
  let FJ : Fin 2 → Laurent2 N := fun j => ∑ k ∈ J, cL2 (planarCol k j) * lVar2 k
  let gL : Fin 2 → Laurent2 N := fun j =>
    ∑ n ∈ hg_fin.toFinset, AddMonoidAlgebra.single n (g n j)
  have hgL_coeff : ∀ j n, (gL j).coeff n = g n j := by
    intro j n
    dsimp only [gL]
    rw [coeff_sum_apply2]
    by_cases hmem : n ∈ hg_fin.toFinset
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Finsupp.single_apply, hbn.symm]
      · intro hnot; exact absurd hmem hnot
    · have hgn0 : g n = 0 := by
        by_contra hnz
        exact hmem (hg_fin.mem_toFinset.mpr hnz)
      rw [hgn0, Pi.zero_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbn : b ≠ n := fun h => hmem (h ▸ hb)
      simp [Finsupp.single_apply, hbn]
  have hdet_coeff : ∀ (G : Fin 2 → Laurent2 N) (m : Fin N → ℤ),
      (det2 F G).coeff m =
        ∑ k : Fin N, det2 (planarCol k) (fun j => (G j).coeff (m - gridUnit k)) := by
    intro G m
    dsimp only [det2, F]
    rw [Finset.sum_mul, Finset.sum_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_sum_apply2, coeff_sum_apply2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, mul_assoc, coeff_cL2_mul, coeff_cL2_mul, coeff_lVar2_mul, coeff_lVar2_mul]
  have hdet_gL : ∀ m, inCone (m - gridUnit i) → (det2 F gL).coeff m = 0 := by
    intro m hm
    rw [hdet_coeff]
    have hmiss := hinCone_miss (m - gridUnit i) hm
    have hnotUQ : gridPoint w x m ∉ (⋃ q ∈ Q, (fun p => p + q) '' interior K) := by
      have h := gridPoint_add_not_mem_UQ_of_missed hmiss
      rwa [sub_add_cancel] at h
    convert hdet_g m hnotUQ using 2 with k
    dsimp only [det2]; simp [hgL_coeff]
  -- Support of a vector G : Fin 2 → Laurent2 N inside Γ_i
  let coneSupp (G : Fin 2 → Laurent2 N) : Finset (Fin N → ℤ) :=
    ((G 0).coeff.support ∪ (G 1).coeff.support).filter inCone
  have hmem_coneSupp : ∀ G n, n ∈ coneSupp G ↔ inCone n ∧ ((G 0).coeff n ≠ 0 ∨ (G 1).coeff n ≠ 0) := by
    intro G n
    simp [coneSupp, Finsupp.mem_support_iff, and_comm]
  -- Build finite reachable height set AllH
  let Jc : Finset (Fin N) := Finset.univ \ J
  let H_init : Finset ℝ := (coneSupp gL).image ht
  let AllH : Finset ℝ :=
    if hJc : Jc.Nonempty then
      let δ_min : ℝ := Jc.inf' hJc δ
      let h_top : ℝ := if hne : H_init.Nonempty then H_init.max' hne else 0
      let B : ℕ := Nat.ceil (h_top / δ_min) + 1
      let Cs : Finset (Fin N → ℕ) := Fintype.piFinset fun _ : Fin N => Finset.range (B + 1)
      ((H_init ×ˢ Cs).image fun p => p.1 - ∑ k ∈ Jc, (p.2 k : ℝ) * δ k).filter (fun h => 0 ≤ h)
    else H_init
  have hAllH_init : ∀ n ∈ coneSupp gL, ht n ∈ AllH := by
    intro n hn
    have hmem_init : ht n ∈ H_init := Finset.mem_image.mpr ⟨n, hn, rfl⟩
    have hht_nn : 0 ≤ ht n := Finset.sum_nonneg fun q _ => (hmem_coneSupp gL n).mp hn |>.1 q
    dsimp only [AllH]
    by_cases hJc : Jc.Nonempty
    · rw [dif_pos hJc]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(ht n, fun _ => 0), ?_, by simp⟩, hht_nn⟩
      refine Finset.mem_product.mpr ⟨hmem_init, ?_⟩
      simp [Fintype.mem_piFinset]
    · rw [dif_neg hJc]
      exact hmem_init
  have hAllH_step : ∀ h ∈ AllH, ∀ k ∈ Jc, 0 ≤ h - δ k → h - δ k ∈ AllH := by
    intro h hh k hk hnn
    have hJc : Jc.Nonempty := ⟨k, hk⟩
    dsimp only [AllH] at hh ⊢
    rw [dif_pos hJc] at hh ⊢
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hh).1 with ⟨⟨h₀, c⟩, hmem_prod, rfl⟩
    have hh₀_in : h₀ ∈ H_init := (Finset.mem_product.mp hmem_prod).1
    have hc_in : ∀ l, c l < (Nat.ceil ((if hne : H_init.Nonempty then H_init.max' hne else 0) /
        Jc.inf' hJc δ) + 1) + 1 := by
      intro l
      have := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_prod).2) l
      exact Finset.mem_range.mp this
    let δ_min : ℝ := Jc.inf' hJc δ
    have hδ_min_pos : 0 < δ_min := by
      obtain ⟨k₀, hk₀, hEq⟩ := Finset.exists_mem_eq_inf' hJc δ
      rw [show δ_min = δ k₀ from hEq]
      exact hnotJ_pos k₀ (Finset.mem_sdiff.mp hk₀).2
    have hδk_ge : δ_min ≤ δ k := Finset.inf'_le δ hk
    let c' : Fin N → ℕ := Function.update c k (c k + 1)
    have hsum_c' : ∑ l ∈ Jc, (c' l : ℝ) * δ l = (∑ l ∈ Jc, (c l : ℝ) * δ l) + δ k := by
      rw [← Finset.add_sum_erase Jc _ hk, ← Finset.add_sum_erase Jc (fun l => (c l : ℝ) * δ l) hk]
      have hrest : ∑ l ∈ Jc.erase k, (c' l : ℝ) * δ l = ∑ l ∈ Jc.erase k, (c l : ℝ) * δ l := by
        refine Finset.sum_congr rfl fun l hl => ?_
        simp [c', Function.update_of_ne (Finset.mem_erase.mp hl).1]
      rw [hrest]
      simp only [c', Function.update_self, Nat.cast_add, Nat.cast_one]
      ring
    have hh₀_le_top : h₀ ≤ if hne : H_init.Nonempty then H_init.max' hne else 0 := by
      have hne : H_init.Nonempty := ⟨h₀, hh₀_in⟩
      rw [dif_pos hne]
      exact Finset.le_max' H_init h₀ hh₀_in
    have hck_bound : (c k + 1 : ℝ) * δ_min ≤ h₀ := by
      have h1 : (c' k : ℝ) * δ k ≤ ∑ l ∈ Jc, (c' l : ℝ) * δ l :=
        Finset.single_le_sum (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hδ_nn l)) hk
      have h2 : (c' k : ℝ) = (c k + 1 : ℝ) := by simp [c']
      rw [h2] at h1
      have h3 : (c k + 1 : ℝ) * δ_min ≤ (c k + 1 : ℝ) * δ k :=
        mul_le_mul_of_nonneg_left hδk_ge (by positivity)
      linarith
    have hck_lt : c k + 1 < (Nat.ceil ((if hne : H_init.Nonempty then H_init.max' hne else 0) /
        δ_min) + 1) + 1 := by
      have hdiv : (c k + 1 : ℝ) ≤ (if hne : H_init.Nonempty then H_init.max' hne else 0) / δ_min := by
        rw [le_div_iff₀ hδ_min_pos]; linarith
      have hceil : c k + 1 ≤ Nat.ceil ((if hne : H_init.Nonempty then H_init.max' hne else 0) / δ_min) :=
        Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans hdiv h
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(h₀, c'), ?_, ?_⟩, hnn⟩
    · refine Finset.mem_product.mpr ⟨hh₀_in, Fintype.mem_piFinset.mpr fun l => Finset.mem_range.mpr ?_⟩
      by_cases hlk : l = k
      · subst hlk; simpa [c'] using hck_lt
      · simpa [c', Function.update_of_ne hlk] using hc_in l
    · dsimp only
      rw [hsum_c']
      ring
  -- Induction on number of active heights in AllH to clear G on Γ_i
  have hclear : ∀ (steps : ℕ) (G : Fin 2 → Laurent2 N),
      (∀ m, inCone (m - gridUnit i) → (det2 F G).coeff m = 0) →
      (∀ n ∈ coneSupp G, ht n ∈ AllH) →
      (AllH.filter fun h => ∃ n ∈ coneSupp G, h ≤ ht n).card ≤ steps →
      ∃ P : Laurent2 N, ∀ n, inCone n → ∀ j : Fin 2, (G j - P * F j).coeff n = 0 := by
    intro steps
    induction steps with
    | zero =>
        intro G _ hG_AllH hcard0
        refine ⟨0, fun n hn j => ?_⟩
        simp only [zero_mul, sub_zero]
        by_contra hnz
        have hn_supp : n ∈ coneSupp G := (hmem_coneSupp G n).mpr ⟨hn, by
          fin_cases j
          · exact Or.inl hnz
          · exact Or.inr hnz⟩
        have hmem : ht n ∈ AllH.filter (fun h => ∃ m ∈ coneSupp G, h ≤ ht m) :=
          Finset.mem_filter.mpr ⟨hG_AllH n hn_supp, n, hn_supp, le_rfl⟩
        have hpos : 0 < (AllH.filter fun h => ∃ m ∈ coneSupp G, h ≤ ht m).card :=
          Finset.card_pos.mpr ⟨ht n, hmem⟩
        omega
    | succ steps ih =>
        intro G hdet_G hG_AllH hcard
        by_cases hem : coneSupp G = ∅
        · refine ⟨0, fun n hn j => ?_⟩
          simp only [zero_mul, sub_zero]
          by_contra hnz
          have hn_supp : n ∈ coneSupp G := (hmem_coneSupp G n).mpr ⟨hn, by
            fin_cases j
            · exact Or.inl hnz
            · exact Or.inr hnz⟩
          rw [hem] at hn_supp; exact Finset.notMem_empty n hn_supp
        have hne_G : (coneSupp G).Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
        obtain ⟨nMax, hnMax_mem, hnMax⟩ := (coneSupp G).exists_max_image ht hne_G
        let h_max : ℝ := ht nMax
        let B : Fin 2 → Laurent2 N := fun j =>
          lFilter2 (G j) (fun n => inCone n ∧ ht n = h_max)
        -- Claim 3a: det2 FJ B = 0 identically
        have hdet_B : det2 FJ B = 0 := by
          ext m
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hcoeff : (det2 FJ B).coeff m =
              ∑ k ∈ J, det2 (planarCol k) (fun j => (B j).coeff (m - gridUnit k)) := by
            dsimp only [det2, FJ]
            rw [Finset.sum_mul, Finset.sum_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
              coeff_sum_apply2, coeff_sum_apply2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_assoc, mul_assoc, coeff_cL2_mul, coeff_cL2_mul, coeff_lVar2_mul, coeff_lVar2_mul]
          rw [hcoeff]
          by_cases hexJ : ∃ k₀ ∈ J, inCone (m - gridUnit k₀) ∧ ht (m - gridUnit k₀) = h_max
          · obtain ⟨k₀, hk₀J, hk₀_cone, hk₀_ht⟩ := hexJ
            -- Then m - e_i has the exact same margin tuple as m - e_{k₀}!
            have hm_i_eq : ∀ q, τ (m - gridUnit i) q = τ (m - gridUnit k₀) q := fun q => by
              have h1 := hτ_add_sub (m - gridUnit i - gridUnit k₀) k₀ q
              have h2 := hτ_add_sub (m - gridUnit i - gridUnit k₀) i q
              have hidx1 : m - gridUnit i - gridUnit k₀ + gridUnit k₀ = m - gridUnit i := by abel
              have hidx2 : m - gridUnit i - gridUnit k₀ + gridUnit i = m - gridUnit k₀ := by abel
              rw [hidx1] at h1
              have h3 := hτ_shift (m - gridUnit k₀) k₀ q
              have hidx3 : m - gridUnit k₀ + gridUnit i - gridUnit k₀ =
                  m - gridUnit i + gridUnit i - gridUnit k₀ + gridUnit i - gridUnit k₀ := by abel
              -- Simpler direct computation:
              have hshift := hτ_shift (m - gridUnit i) k₀ q
              have hidx_s : m - gridUnit i + gridUnit i - gridUnit k₀ = m - gridUnit k₀ := by abel
              rw [hidx_s, hJ_Di0 k₀ hk₀J q, add_zero] at hshift
              exact hshift.symm
            have hm_i_cone : inCone (m - gridUnit i) := fun q => by
              change 0 ≤ τ (m - gridUnit i) q; rw [hm_i_eq q]; exact hk₀_cone q
            have hm_i_ht : ht (m - gridUnit i) = h_max := by
              have : ht (m - gridUnit i) = ht (m - gridUnit k₀) :=
                Finset.sum_congr rfl fun q _ => hm_i_eq q
              rw [this, hk₀_ht]
            have hdet_m := hdet_G m hm_i_cone
            rw [hdet_coeff] at hdet_m
            rw [← hdet_m]
            symm
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun k hkJ => ?_
              have hmk_cone : inCone (m - gridUnit k) := fun q => by
                have hs := hτ_shift (m - gridUnit i) k q
                rw [show m - gridUnit i + gridUnit i - gridUnit k = m - gridUnit k by abel] at hs
                change 0 ≤ τ (m - gridUnit k) q
                rw [hs]; linarith [hm_i_cone q, hDi_nn k q]
              have hmk_ht : ht (m - gridUnit k) = h_max := by
                have hs := hht_shift (m - gridUnit i) k
                rw [show m - gridUnit i + gridUnit i - gridUnit k = m - gridUnit k by abel] at hs
                rw [hs, hm_i_ht, (Finset.mem_filter.mp hkJ).2, add_zero]
              have hB_eq : ∀ j, (B j).coeff (m - gridUnit k) = (G j).coeff (m - gridUnit k) :=
                fun j => coeff_lFilter2_of_pos (G j) _ ⟨hmk_cone, hmk_ht⟩
              simp [det2, hB_eq]
            · intro k _ hk_notJ
              have hmk_cone : inCone (m - gridUnit k) := fun q => by
                have hs := hτ_shift (m - gridUnit i) k q
                rw [show m - gridUnit i + gridUnit i - gridUnit k = m - gridUnit k by abel] at hs
                change 0 ≤ τ (m - gridUnit k) q
                rw [hs]; linarith [hm_i_cone q, hDi_nn k q]
              have hmk_ht_gt : h_max < ht (m - gridUnit k) := by
                have hs := hht_shift (m - gridUnit i) k
                rw [show m - gridUnit i + gridUnit i - gridUnit k = m - gridUnit k by abel] at hs
                rw [hs, hm_i_ht]; linarith [hnotJ_pos k hk_notJ]
              have hG0 : ∀ j, (G j).coeff (m - gridUnit k) = 0 := fun j => by
                by_contra hnz
                have hmem : m - gridUnit k ∈ coneSupp G :=
                  (hmem_coneSupp G _).mpr ⟨hmk_cone, by
                    fin_cases j
                    · exact Or.inl hnz
                    · exact Or.inr hnz⟩
                linarith [hnMax (m - gridUnit k) hmem]
              simp [det2, hG0]
          · push_neg at hexJ
            refine Finset.sum_eq_zero fun k hkJ => ?_
            have hnot : ¬ (inCone (m - gridUnit k) ∧ ht (m - gridUnit k) = h_max) :=
              fun ⟨h1, h2⟩ => hexJ k hkJ h1 h2
            have hB0 : ∀ j, (B j).coeff (m - gridUnit k) = 0 := fun j =>
              coeff_lFilter2_of_neg (G j) (fun n => inCone n ∧ ht n = h_max) hnot
            simp [det2, hB0]
        -- Claim 3b: Factor B = L * FJ and check every s ∈ supp L has s + e_i ∈ Γ_i and ht(s + e_i) = h_max
        obtain ⟨L, hBL⟩ := factor_det2_FJ J ⟨i, hiJ⟩ B hdet_B
        have hFJ0_ne : FJ 0 ≠ 0 := by
          intro h0
          have hc := congrArg (fun p : Laurent2 N => p.coeff (gridUnit i)) h0
          dsimp only [FJ] at hc
          rw [coeff_sum_apply2, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          rw [Finset.sum_eq_single i] at hc
          · simp [planarCol, cL2, lVar2] at hc
          · intro k _ hki
            rw [coeff_cL2_mul]
            have hne_u : gridUnit k ≠ gridUnit i := by
              intro hEq
              have := congrFun hEq i
              simp [gridUnit_self_tu, gridUnit_ne_tu hki.symm] at this
            have : (lVar2 k).coeff (gridUnit i) = 0 := by
              simp [lVar2, Finsupp.single_apply, hne_u]
            rw [this, mul_zero]
          · intro hni; exact absurd hiJ hni
        have hL_supp : ∀ s ∈ L.coeff.support, inCone (s + gridUnit i) ∧ ht (s + gridUnit i) = h_max := by
          intro s hs
          let τ₀ : ↥Q → ℝ := τ (s + gridUnit i)
          let L_slice : Laurent2 N := lFilter2 L (fun s' => τ (s' + gridUnit i) = τ₀)
          have hLs_ne : L_slice ≠ 0 := by
            intro h0
            have hc := congrArg (fun p : Laurent2 N => p.coeff s) h0
            dsimp only [L_slice] at hc
            rw [coeff_lFilter2_of_pos L (fun s' => τ (s' + gridUnit i) = τ₀) rfl] at hc
            exact (Finsupp.mem_support_iff.mp hs) hc
          have hprod_ne : L_slice * FJ 0 ≠ 0 := mul_ne_zero hLs_ne hFJ0_ne
          have hprod_supp : (L_slice * FJ 0).coeff.support.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hem; apply hprod_ne; ext m
            by_contra hnz
            have : m ∈ (L_slice * FJ 0).coeff.support := Finsupp.mem_support_iff.mpr hnz
            rw [hem] at this; exact Finset.notMem_empty m this
          obtain ⟨m, hm_supp⟩ := hprod_supp
          -- Show τ m = τ₀ and (B 0).coeff m = (L_slice * FJ 0).coeff m ≠ 0!
          have hτm : τ m = τ₀ := by
            rcases mem_support_mul2 hm_supp with ⟨s', hs', e, he, rfl⟩
            have hs'_τ : τ (s' + gridUnit i) = τ₀ := ((mem_support_lFilter2 L _).mp hs').2
            rcases mem_support_finset_sum2 J _ he with ⟨k, hkJ, hek⟩
            rw [Finsupp.mem_support_iff, coeff_cL2_mul] at hek
            have he_eq : e = gridUnit k := by
              by_contra hne_e
              have : (lVar2 k).coeff e = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hne_e]
              rw [this, mul_zero] at hek; exact hek rfl
            rw [he_eq]
            ext q
            rw [hτ_add_sub s' k q, hJ_Di0 k hkJ q, sub_zero]
            exact congrFun hs'_τ q
          have hB0_m : (B 0).coeff m = (L_slice * FJ 0).coeff m := by
            rw [hBL 0]
            have hLsplit : L_slice + lFilter2 L (fun s' => ¬ τ (s' + gridUnit i) = τ₀) = L :=
              lFilter2_add_not L _
            rw [← hLsplit, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
            have hrest0 : (lFilter2 L (fun s' => ¬ τ (s' + gridUnit i) = τ₀) * FJ 0).coeff m = 0 := by
              by_contra hnz
              rcases mem_support_mul2 (Finsupp.mem_support_iff.mpr hnz) with ⟨s', hs', e, he, hEq⟩
              have hs'_not : τ (s' + gridUnit i) ≠ τ₀ := ((mem_support_lFilter2 L _).mp hs').2
              rcases mem_support_finset_sum2 J _ he with ⟨k, hkJ, hek⟩
              rw [Finsupp.mem_support_iff, coeff_cL2_mul] at hek
              have he_eq : e = gridUnit k := by
                by_contra hne_e
                have : (lVar2 k).coeff e = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hne_e]
                rw [this, mul_zero] at hek; exact hek rfl
              apply hs'_not
              rw [← hτm, ← hEq, he_eq]
              ext q
              rw [hτ_add_sub s' k q, hJ_Di0 k hkJ q, sub_zero]
            rw [hrest0, add_zero]
          have hm_B0 : m ∈ (B 0).coeff.support := by
            rw [Finsupp.mem_support_iff, hB0_m]
            exact Finsupp.mem_support_iff.mp hm_supp
          have hm_cond := ((mem_support_lFilter2 (G 0) _).mp hm_B0).2
          refine ⟨fun q => ?_, ?_⟩
          · change 0 ≤ τ₀ q; rw [← hτm]; exact hm_cond.1 q
          · change ∑ q : ↥Q, τ₀ q = h_max; rw [← hτm]; exact hm_cond.2
        -- Step: G' = G - L * F
        let G' : Fin 2 → Laurent2 N := fun j => G j - L * F j
        have hdet_G' : ∀ m, inCone (m - gridUnit i) → (det2 F G').coeff m = 0 := by
          intro m hm
          have heq : det2 F G' = det2 F G := by
            dsimp only [det2, G']; ring
          rw [heq]; exact hdet_G m hm
        have hG'_lt_and_AllH : ∀ n ∈ coneSupp G', ht n < h_max ∧ ht n ∈ AllH := by
          intro n hn
          have hn_cone : inCone n := ((hmem_coneSupp G' n).mp hn).1
          have hn_nz : (G' 0).coeff n ≠ 0 ∨ (G' 1).coeff n ≠ 0 := ((hmem_coneSupp G' n).mp hn).2
          -- G' j = (G j - B j) - L * (F j - FJ j)
          have hG'_decomp : ∀ j, G' j = (G j - B j) - L * (F j - FJ j) := fun j => by
            dsimp only [G']; rw [hBL j]; ring
          have hcase : (∃ j, n ∈ (G j - B j).coeff.support) ∨
              (∃ j, n ∈ (L * (F j - FJ j)).coeff.support) := by
            rcases hn_nz with h0 | h1
            · rw [hG'_decomp 0] at h0
              rcases mem_support_sub2 (Finsupp.mem_support_iff.mpr h0) with ha | hb
              · exact Or.inl ⟨0, ha⟩
              · exact Or.inr ⟨0, hb⟩
            · rw [hG'_decomp 1] at h1
              rcases mem_support_sub2 (Finsupp.mem_support_iff.mpr h1) with ha | hb
              · exact Or.inl ⟨1, ha⟩
              · exact Or.inr ⟨1, hb⟩
          rcases hcase with ⟨j, hj⟩ | ⟨j, hj⟩
          · have hj' : (G j).coeff n ≠ 0 ∧ ¬ (inCone n ∧ ht n = h_max) := by
              rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hj
              by_cases hcond : inCone n ∧ ht n = h_max
              · rw [coeff_lFilter2_of_pos (G j) _ hcond, sub_self] at hj
                exact absurd rfl hj
              · rw [coeff_lFilter2_of_neg (G j) _ hcond, sub_zero] at hj
                exact ⟨hj, hcond⟩
            have hn_G : n ∈ coneSupp G :=
              (hmem_coneSupp G n).mpr ⟨hn_cone, by
                fin_cases j
                · exact Or.inl hj'.1
                · exact Or.inr hj'.1⟩
            have hle : ht n ≤ h_max := hnMax n hn_G
            have hne_ht : ht n ≠ h_max := fun heq => hj'.2 ⟨hn_cone, heq⟩
            exact ⟨lt_of_le_of_ne hle hne_ht, hG_AllH n hn_G⟩
          · rcases mem_support_mul2 hj with ⟨s, hs, e, he, rfl⟩
            have hs_cond := hL_supp s hs
            have hFsub : F j - FJ j = ∑ k ∈ Jc, cL2 (planarCol k j) * lVar2 k := by
              dsimp only [F, FJ, Jc]
              rw [sub_eq_iff_eq_add, Finset.sum_sdiff (Finset.subset_univ J)]
            rw [hFsub] at he
            rcases mem_support_finset_sum2 Jc _ he with ⟨k, hkJc, hek⟩
            rw [Finsupp.mem_support_iff, coeff_cL2_mul] at hek
            have he_eq : e = gridUnit k := by
              by_contra hne_e
              have : (lVar2 k).coeff e = 0 := by simp [lVar2, Finsupp.single_apply, Ne.symm hne_e]
              rw [this, mul_zero] at hek; exact hek rfl
            rw [he_eq]
            have hht_eq : ht (s + gridUnit k) = h_max - δ k := by
              rw [hht_add_sub s k, hs_cond.2]
            have hδk_pos : 0 < δ k := hnotJ_pos k (Finset.mem_sdiff.mp hkJc).2
            have hht_nn : 0 ≤ h_max - δ k := by
              rw [← hht_eq, ← he_eq]
              exact Finset.sum_nonneg fun q _ => hn_cone q
            refine ⟨by linarith, ?_⟩
            rw [hht_eq]
            exact hAllH_step h_max (hG_AllH nMax hnMax_mem) k hkJc hht_nn
        have hcard' : (AllH.filter fun h => ∃ n ∈ coneSupp G', h ≤ ht n).card ≤ steps := by
          have hsub : (AllH.filter fun h => ∃ n ∈ coneSupp G', h ≤ ht n) ⊂
              (AllH.filter fun h => ∃ n ∈ coneSupp G, h ≤ ht n) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun h hh => ?_, fun hEq => ?_⟩
            · rcases Finset.mem_filter.mp hh with ⟨hhAll, n, hnG', hle⟩
              exact Finset.mem_filter.mpr
                ⟨hhAll, nMax, hnMax_mem, le_trans hle (le_of_lt (hG'_lt_and_AllH n hnG').1)⟩
            · have hmax_in : h_max ∈ AllH.filter (fun h => ∃ n ∈ coneSupp G, h ≤ ht n) :=
                Finset.mem_filter.mpr ⟨hG_AllH nMax hnMax_mem, nMax, hnMax_mem, le_rfl⟩
              rw [← hEq] at hmax_in
              rcases (Finset.mem_filter.mp hmax_in).2 with ⟨n, hnG', hle⟩
              linarith [(hG'_lt_and_AllH n hnG').1]
          have hlt_card := Finset.card_lt_card hsub
          omega
        obtain ⟨P', hP'⟩ := ih G' hdet_G' (fun n hn => (hG'_lt_and_AllH n hn).2) hcard'
        refine ⟨L + P', fun n hn j => ?_⟩
        have : G j - (L + P') * F j = G' j - P' * F j := by dsimp only [G']; ring
        rw [this]
        exact hP' n hn j
  -- Apply hclear to gL!
  obtain ⟨P, hP⟩ := hclear AllH.card gL hdet_gL hAllH_init
    (Finset.card_le_card (Finset.filter_subset _ _))
  -- Claim 3d: H_rec n = P.coeff (n - e_i) for all n ∈ Γ_i!
  let P_i_vals : Finset ℤ := P.coeff.support.image fun s => s i
  let M_all : ℤ := max M_top ((if hne : P_i_vals.Nonempty then P_i_vals.max' hne else 0) + 2)
  have hP_zero_hi : ∀ s, M_all - 1 ≤ s i → P.coeff s = 0 := by
    intro s hs
    by_contra hnz
    have hmem : s i ∈ P_i_vals := Finset.mem_image.mpr ⟨s, Finsupp.mem_support_iff.mpr hnz, rfl⟩
    have hne : P_i_vals.Nonempty := ⟨s i, hmem⟩
    have hle : s i ≤ P_i_vals.max' hne := Finset.le_max' P_i_vals (s i) hmem
    have : (if hne' : P_i_vals.Nonempty then P_i_vals.max' hne' else 0) + 2 ≤ M_all := le_max_right _ _
    rw [dif_pos hne] at this
    omega
  have hH_eq_P : ∀ (steps : ℕ) (n : Fin N → ℤ),
      (M_all - n i).toNat ≤ steps →
      inCone n →
      H_rec K X Q w x g M_top i n = P.coeff (n - gridUnit i) := by
    intro steps
    induction steps with
    | zero =>
        intro n hst _
        have hge : M_all ≤ n i := by omega
        have hgeM : M_top ≤ n i := le_trans (le_max_left _ _) hge
        rw [H_rec_eq_zero_of_ge _ _ _ _ _ _ _ _ _ hgeM]
        symm
        apply hP_zero_hi
        simp [gridUnit_self_tu]; omega
    | succ steps ih =>
        intro n hst hn
        by_cases hge : M_all ≤ n i
        · exact ih n (by omega) hn
        have hlt_all : n i < M_all := not_le.mp hge
        have h0 := hP n hn 0
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hgL_coeff] at h0
        have hPF0 : (P * F 0).coeff n = ∑ k : Fin N, P.coeff (n - gridUnit k) := by
          dsimp only [F]
          rw [Finset.mul_sum, coeff_sum_apply2]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [planarCol, Matrix.cons_val_zero]
          have hc1 : (cL2 (1 : ℝ) : Laurent2 N) = 1 := rfl
          rw [hc1, one_mul, mul_comm, coeff_lVar2_mul]
        rw [hPF0] at h0
        have hgn0 : g n 0 = ∑ k : Fin N, P.coeff (n - gridUnit k) := sub_eq_zero.mp h0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hgn0
        -- Compare with H_rec equation!
        have hH_sum : g n 0 = H_rec K X Q w x g M_top i n +
            ∑ k ∈ Finset.univ.erase i, H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k) := by
          have hpl := H_rec_plane hK hX hx (fun m hm => hdet_g m hm) M_top i hM
            (M_top - n i).toNat n le_rfl (hinCone_miss n hn) 0
          simp only [planarCol, Matrix.cons_val_zero, mul_one] at hpl
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at hpl
          exact hpl
        have hterm_eq : ∀ k ∈ Finset.univ.erase i,
            H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k) =
            P.coeff (n - gridUnit k) := by
          intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hcone_k : inCone (n + gridUnit i - gridUnit k) := fun q => by
            change 0 ≤ τ (n + gridUnit i - gridUnit k) q
            rw [hτ_shift]; linarith [hn q, hDi_nn k q]
          have hstep_k : (M_all - (n + gridUnit i - gridUnit k) i).toNat ≤ steps := by
            have : (n + gridUnit i - gridUnit k) i = n i + 1 := by
              simp [gridUnit_self_tu, gridUnit_ne_tu hki.symm]
            omega
          have heq := ih (n + gridUnit i - gridUnit k) hstep_k hcone_k
          have hidx : n + gridUnit i - gridUnit k - gridUnit i = n - gridUnit k := by abel
          rwa [hidx] at heq
        rw [Finset.sum_congr rfl hterm_eq] at hH_sum
        linarith
  -- Therefore {n ∈ Γ_i | H_i n ≠ 0} ⊆ (· + e_i) '' P.coeff.support, which is finite!
  refine ((P.coeff.support.image fun s => s + gridUnit i) : Set (Fin N → ℤ)).toFinite.subset ?_
  rintro n ⟨hn, hnz⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨n - gridUnit i, Finsupp.mem_support_iff.mpr ?_, sub_add_cancel n (gridUnit i)⟩
  rw [← hH_eq_P (M_all - n i).toNat n le_rfl hn]
  exact hnz

end ConeFiniteness

/-- Proof of Theorem 9.1 (`multi`). -/
theorem theorem_9_1_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X) (hQne : Q.Nonempty)
    (hm : Q.card + 2 ≤ minLights K X)
    (hconn : ∀ t ∈ interior K, WitnessGraphConnected K X Q t) :
    volumeRatio K Q + 2 ≤ volumeRatio K X := by
  by_contra hlt
  push_neg at hlt
  have hV : volumeRatio K X - volumeRatio K Q < (2 : ℝ) := by linarith
  let R : Finset (EuclideanSpace ℝ (Fin d)) := X \ Q
  have hcard_le : minLights K X ≤ X.card := minLights_le_card hK X
  have hX_card : X.card = Q.card + R.card := by
    have := Finset.card_sdiff_add_card_eq_card hQ
    dsimp only [R]; omega
  let N : ℕ := R.card
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  let eFin : Fin N ≃ ↥R := (Fintype.equivFinOfCardEq (show Fintype.card ↥R = N by simp [N])).symm
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun k => (eFin k).1
  have hx : ∀ k, x k ∈ X \ Q := fun k => (eFin k).2
  have hx_inj : Function.Injective x := fun k₁ k₂ h => eFin.injective (Subtype.ext h)
  have hx_surj : ∀ y ∈ X \ Q, ∃ k : Fin N, x k = y := fun y hy =>
    ⟨eFin.symm ⟨y, hy⟩, by simp [x]⟩
  -- Apply Lemma 7.1 (grid) with r = 2 and v_perp = planarPerp
  obtain ⟨w, g, hg_fin, ⟨n₀, hgn₀⟩, hg_int, hg_orth⟩ :=
    lemma_7_1_grid hK hQ (r := 2) (by omega) hV x hx planarPerp
  have hdet_g : ∀ m : Fin N → ℤ,
      gridPoint w x m ∉ (⋃ q ∈ Q, (fun p => p + q) '' interior K) →
      ∑ k : Fin N, det2 (planarCol k) (g (m - gridUnit k)) = 0 := by
    intro m hmUQ
    have h := hg_orth m hmUQ
    simpa only [sum_planarPerp_eq_det2] using h
  -- Global top bound M_top strictly above all coordinates of supp g
  let allCoords : Finset ℤ :=
    (hg_fin.toFinset ×ˢ (Finset.univ : Finset (Fin N))).image fun p => p.1 p.2
  let M_top : ℤ := (if hne : allCoords.Nonempty then allCoords.max' hne else 0) + 1
  have hM : ∀ i n, g n ≠ 0 → n i < M_top := by
    intro i n hnz
    have hmem : n i ∈ allCoords := Finset.mem_image.mpr
      ⟨(n, i), Finset.mem_product.mpr ⟨hg_fin.mem_toFinset.mpr hnz, Finset.mem_univ i⟩, rfl⟩
    have hne : allCoords.Nonempty := ⟨n i, hmem⟩
    have hle : n i ≤ allCoords.max' hne := Finset.le_max' allCoords (n i) hmem
    dsimp only [M_top]
    rw [dif_pos hne]
    omega
  -- Let t₀ = gridPoint w x n₀ ∈ interior K
  let t₀ : EuclideanSpace ℝ (Fin d) := gridPoint w x n₀
  have ht₀_int : t₀ ∈ interior K := hg_int n₀ hgn₀
  -- Step 4a: W(t₀) is nonempty and cannot be illuminated by any single light!
  have hW_blocked : ∀ v : EuclideanSpace ℝ (Fin d),
      ∃ y ∈ missedSet K X Q t₀, ¬ Illuminates K v y := by
    intro v
    by_contra hall
    push_neg at hall
    let L : Finset (EuclideanSpace ℝ (Fin d)) := (Q.image fun q => t₀ - q) ∪ {v}
    have hL_card : L.card ≤ Q.card + 1 := by
      have h1 : L.card ≤ (Q.image fun q => t₀ - q).card + ({v} : Finset _).card :=
        Finset.card_union_le _ _
      have h2 : (Q.image fun q => t₀ - q).card ≤ Q.card := Finset.card_image_le
      have h3 : ({v} : Finset (EuclideanSpace ℝ (Fin d))).card = 1 := Finset.card_singleton v
      omega
    have hL_illum : IlluminatesSet K L X := by
      intro y hyX
      by_cases hyQ : y ∈ Q
      · refine ⟨t₀ - y, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyQ, rfl⟩),
          illuminates_of_mem_interior ht₀_int⟩
      · by_cases hyMiss : y ∈ missedSet K X Q t₀
        · exact ⟨v, Finset.mem_union_right _ (Finset.mem_singleton_self v), hall y hyMiss⟩
        · have hyR : y ∈ X \ Q := Finset.mem_sdiff.mpr ⟨hyX, hyQ⟩
          simp only [missedSet, Finset.mem_filter, hyR, true_and, not_forall, not_not] at hyMiss
          obtain ⟨q, hqQ, hil⟩ := hyMiss
          exact ⟨t₀ - q, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hqQ, rfl⟩), hil⟩
    have hm_le := minLights_le_of_illuminatesSet hL_illum
    omega
  have hW_ne : (missedSet K X Q t₀).Nonempty := by
    obtain ⟨y, hy, _⟩ := hW_blocked 0
    exact ⟨y, hy⟩
  -- Step 4b: Along every edge WitnessAdj K X Q t₀ (x i) (x j), H_i and H_j agree at n₀!
  have hedge_agree : ∀ i j : Fin N, WitnessAdj K X Q t₀ (x i) (x j) →
      ∀ k : Fin N,
        H_rec K X Q w x g M_top i (n₀ + gridUnit i - gridUnit k) =
        H_rec K X Q w x g M_top j (n₀ + gridUnit j - gridUnit k) := by
    intro i j hadj
    rcases hadj with ⟨_, _, _, u_i, u_j, hui, huj, hmin_card⟩
    by_contra hdiff
    -- Apply lemma_7_2_pareto with r = 2, ι = ↥Q ⊕ ↥Q
    let D : Fin N → (↥Q ⊕ ↥Q) → ℝ := fun k c =>
      match c with
      | Sum.inl q => inner ℝ (u_i q) (x i - x k)
      | Sum.inr q => inner ℝ (u_j q) (x j - x k)
    let b : (Fin N → ℤ) → (↥Q ⊕ ↥Q) → ℝ := fun n c =>
      match c with
      | Sum.inl q => inner ℝ (u_i q) (gridPoint w x n - q.1)
      | Sum.inr q => inner ℝ (u_j q) (gridPoint w x n - q.1)
    let a : (Fin N → ℤ) → Fin N → ℝ := fun n k =>
      H_rec K X Q w x g M_top i (n + gridUnit i - gridUnit k)
    let a' : (Fin N → ℤ) → Fin N → ℝ := fun n k =>
      H_rec K X Q w x g M_top j (n + gridUnit j - gridUnit k)
    have hb : ∀ n k l, b (n + gridUnit l - gridUnit k) = fun c => b n c + D k c - D l c := by
      intro n k l
      ext c
      rcases c with q | q
      · dsimp only [b, D]
        rw [gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
        have : gridPoint w x n + x l - x k - q.1 =
            (gridPoint w x n - q.1) + (x i - x k) - (x i - x l) := by abel
        rw [this, inner_sub_right, inner_add_right]
      · dsimp only [b, D]
        rw [gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
        have : gridPoint w x n + x l - x k - q.1 =
            (gridPoint w x n - q.1) + (x j - x k) - (x j - x l) := by abel
        rw [this, inner_sub_right, inner_add_right]
    have hrep : ∀ n, (∀ c, 0 ≤ b n c) →
        (fun j' => ∑ k, a n k * planarCol k j') = (fun j' => ∑ k, a' n k * planarCol k j') := by
      intro n hbn
      ext j'
      have hmi : x i ∈ missedSet K X Q (gridPoint w x n) :=
        mem_missedSet_of_witnessMap (hx i) (fun q => ⟨(hui q).1, hbn (Sum.inl q)⟩)
      have hmj : x j ∈ missedSet K X Q (gridPoint w x n) :=
        mem_missedSet_of_witnessMap (hx j) (fun q => ⟨(huj q).1, hbn (Sum.inr q)⟩)
      rw [← H_rec_plane hK hX hx hdet_g M_top i (hM i) (M_top - n i).toNat n le_rfl hmi j',
          ← H_rec_plane hK hX hx hdet_g M_top j (hM j) (M_top - n j).toNat n le_rfl hmj j']
    have hfin_i := H_rec_finite_support_on_cone hK hX hx hg_fin hdet_g M_top i (hM i) u_i
      (fun q => (hui q).1)
    have hfin_j := H_rec_finite_support_on_cone hK hX hx hg_fin hdet_g M_top j (hM j) u_j
      (fun q => (huj q).1)
    have hfin : {n : Fin N → ℤ | (∀ c, 0 ≤ b n c) ∧ a n ≠ a' n}.Finite := by
      let Si : Set (Fin N → ℤ) :=
        ⋃ k : Fin N, (fun m => m - gridUnit i + gridUnit k) ''
          {m : Fin N → ℤ | (∀ q : ↥Q, 0 ≤ inner ℝ (u_i q) (gridPoint w x m - q.1)) ∧
            H_rec K X Q w x g M_top i m ≠ 0}
      let Sj : Set (Fin N → ℤ) :=
        ⋃ k : Fin N, (fun m => m - gridUnit j + gridUnit k) ''
          {m : Fin N → ℤ | (∀ q : ↥Q, 0 ≤ inner ℝ (u_j q) (gridPoint w x m - q.1)) ∧
            H_rec K X Q w x g M_top j m ≠ 0}
      have hSi_fin : Si.Finite := Set.finite_iUnion fun _ => hfin_i.image _
      have hSj_fin : Sj.Finite := Set.finite_iUnion fun _ => hfin_j.image _
      refine (hSi_fin.union hSj_fin).subset ?_
      rintro n ⟨hbn, hne⟩
      have hex : ∃ k : Fin N, a n k ≠ 0 ∨ a' n k ≠ 0 := by
        by_contra hall; push_neg at hall
        apply hne; ext k; rw [(hall k).1, (hall k).2]
      obtain ⟨k, hki | hkj⟩ := hex
      · left
        refine Set.mem_iUnion.mpr ⟨k, n + gridUnit i - gridUnit k, ⟨fun q => ?_, hki⟩, by abel⟩
        have hxkK : x k ∈ K := hK.frontier_subset (hX (Finset.mem_sdiff.mp (hx k)).1)
        have h1 : 0 ≤ inner ℝ (u_i q) (x i - x k) := by
          rw [inner_sub_right]; linarith [(hui q).1.2.2 (x k) hxkK]
        rw [gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
        have : gridPoint w x n + x i - x k - q.1 =
            (gridPoint w x n - q.1) + (x i - x k) := by abel
        rw [this, inner_add_right]
        linarith [hbn (Sum.inl q)]
      · right
        refine Set.mem_iUnion.mpr ⟨k, n + gridUnit j - gridUnit k, ⟨fun q => ?_, hkj⟩, by abel⟩
        have hxkK : x k ∈ K := hK.frontier_subset (hX (Finset.mem_sdiff.mp (hx k)).1)
        have h1 : 0 ≤ inner ℝ (u_j q) (x j - x k) := by
          rw [inner_sub_right]; linarith [(huj q).1.2.2 (x k) hxkK]
        rw [gridPoint_sub_unit_tu, gridPoint_add_unit_tu]
        have : gridPoint w x n + x j - x k - q.1 =
            (gridPoint w x n - q.1) + (x j - x k) := by abel
        rw [this, inner_add_right]
        linarith [hbn (Sum.inr q)]
    have hmove : ∀ n k l, (∀ c, 0 ≤ b n c) → (∀ c, 0 ≤ b (n + gridUnit l - gridUnit k) c) →
        a (n + gridUnit l - gridUnit k) l - a' (n + gridUnit l - gridUnit k) l =
          a n k - a' n k := by
      intro n k l _ _
      dsimp only [a, a']
      have hi_idx : n + gridUnit l - gridUnit k + gridUnit i - gridUnit l =
          n + gridUnit i - gridUnit k := by abel
      have hj_idx : n + gridUnit l - gridUnit k + gridUnit j - gridUnit l =
          n + gridUnit j - gridUnit k := by abel
      rw [hi_idx, hj_idx]
    have hne0 : ∃ n, (∀ c, 0 ≤ b n c) ∧ a n ≠ a' n := by
      refine ⟨n₀, fun c => ?_, fun hEq => hdiff (fun k => congrFun hEq k)⟩
      rcases c with q | q
      · exact (hui q).2
      · exact (huj q).2
    have hpareto := lemma_7_2_pareto (r := 2) hN2 planarCol linearIndependent_planarCol
      D b hb a a' hrep hfin hmove hne0
    -- Show {τ ∈ range D | minimal} has the same ncard as minimalWitnessTuples Q (X \ Q) (x i) (x j) u_i u_j!
    let φ : ((↥Q ⊕ ↥Q) → ℝ) ≃ (↥Q → ℝ × ℝ) :=
      { toFun := fun f q => (f (Sum.inl q), f (Sum.inr q))
        invFun := fun g c => match c with | Sum.inl q => (g q).1 | Sum.inr q => (g q).2
        left_inv := fun f => by ext c; rcases c with q | q <;> rfl
        right_inv := fun g => by ext q <;> rfl }
    have hφ_D : ∀ k : Fin N, φ (D k) = combinedWitnessTuple Q (x i) (x j) u_i u_j (x k) := by
      intro k; ext q <;> rfl
    have hrange_eq : φ '' Set.range D = combinedWitnessTuple Q (x i) (x j) u_i u_j '' ((X \ Q : Finset _) : Set _) := by
      ext τ
      constructor
      · rintro ⟨σ, ⟨k, rfl⟩, rfl⟩
        exact ⟨x k, hx k, (hφ_D k).symm⟩
      · rintro ⟨y, hyR, rfl⟩
        obtain ⟨k, rfl⟩ := hx_surj y hyR
        exact ⟨D k, ⟨k, rfl⟩, hφ_D k⟩
    have hmin_eq :
        φ '' {τ ∈ Set.range D | ∀ τ' ∈ Set.range D, (∀ c, τ' c ≤ τ c) → τ' = τ} =
        minimalWitnessTuples Q (X \ Q) (x i) (x j) u_i u_j := by
      ext τ
      simp only [Set.mem_image, Set.mem_setOf_eq, minimalWitnessTuples]
      constructor
      · rintro ⟨σ, ⟨hσ_in, hσ_min⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have : φ σ ∈ φ '' Set.range D := ⟨σ, hσ_in, rfl⟩
          rwa [hrange_eq] at this
        · intro τ' hτ'_in hle
          have hτ'_in' : τ' ∈ φ '' Set.range D := by rwa [hrange_eq]
          rcases hτ'_in' with ⟨σ', hσ'_in, rfl⟩
          have hσ'_le : ∀ c, σ' c ≤ σ c := fun c => by
            rcases c with q | q
            · exact (hle q).1
            · exact (hle q).2
          rw [hσ_min σ' hσ'_in hσ'_le]
      · rintro ⟨hτ_in, hτ_min⟩
        have hτ_in' : τ ∈ φ '' Set.range D := by rwa [hrange_eq]
        rcases hτ_in' with ⟨σ, hσ_in, rfl⟩
        refine ⟨σ, ⟨hσ_in, fun σ' hσ'_in hle => ?_⟩, rfl⟩
        have hσ'_img : φ σ' ∈ combinedWitnessTuple Q (x i) (x j) u_i u_j '' ((X \ Q : Finset _) : Set _) := by
          rw [← hrange_eq]; exact ⟨σ', hσ'_in, rfl⟩
        have hφ_eq := hτ_min (φ σ') hσ'_img (fun q => ⟨hle (Sum.inl q), hle (Sum.inr q)⟩)
        exact φ.injective hφ_eq
    have hcard_eq :
        {τ ∈ Set.range D | ∀ τ' ∈ Set.range D, (∀ c, τ' c ≤ τ c) → τ' = τ}.ncard =
        (minimalWitnessTuples Q (X \ Q) (x i) (x j) u_i u_j).ncard := by
      rw [← hmin_eq, Set.ncard_image_of_injective _ φ.injective]
    omega
  -- Step 4c: By WitnessGraphConnected, all targets in W(t₀) share the same list at n₀!
  obtain ⟨y₀, hy₀_miss⟩ := hW_ne
  obtain ⟨i₀, hi₀_eq⟩ := hx_surj y₀ (Finset.mem_filter.mp hy₀_miss).1
  have hi₀_miss : x i₀ ∈ missedSet K X Q t₀ := hi₀_eq.symm ▸ hy₀_miss
  -- Since g n₀ ≠ 0, some k₀ has H_{i₀}(n₀ + e_{i₀} - e_{k₀}) ≠ 0
  have hex_k₀ : ∃ k₀ : Fin N, H_rec K X Q w x g M_top i₀ (n₀ + gridUnit i₀ - gridUnit k₀) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hgn₀
    ext j'
    rw [H_rec_plane hK hX hx hdet_g M_top i₀ (hM i₀) (M_top - n₀ i₀).toNat n₀ le_rfl hi₀_miss j']
    simp [hall]
  obtain ⟨k₀, hk₀_ne⟩ := hex_k₀
  -- Every target y ∈ W(t₀) is illuminated by the single light t₀ - x k₀!
  have hall_illum : ∀ y ∈ missedSet K X Q t₀, Illuminates K (t₀ - x k₀) y := by
    intro y hy_miss
    have hpath : Relation.ReflTransGen (WitnessAdj K X Q t₀) (x i₀) y :=
      hconn t₀ ht₀_int (x i₀) hi₀_miss y hy_miss
    have hsame : ∀ z, Relation.ReflTransGen (WitnessAdj K X Q t₀) (x i₀) z →
        ∀ j : Fin N, x j = z →
          H_rec K X Q w x g M_top i₀ (n₀ + gridUnit i₀ - gridUnit k₀) =
          H_rec K X Q w x g M_top j (n₀ + gridUnit j - gridUnit k₀) := by
      intro z hp
      induction hp with
      | refl =>
          intro j hj
          have : j = i₀ := hx_inj hj
          subst this; rfl
      | tail hp' hadj ih =>
          intro j hj
          rename_i mid dst
          obtain ⟨m, hm_eq⟩ := hx_surj mid (Finset.mem_filter.mp hadj.1).1
          rw [ih m hm_eq]
          rw [← hm_eq, ← hj] at hadj
          exact hedge_agree m j hadj k₀
    obtain ⟨j, hj_eq⟩ := hx_surj y (Finset.mem_filter.mp hy_miss).1
    have hj_ne : H_rec K X Q w x g M_top j (n₀ + gridUnit j - gridUnit k₀) ≠ 0 := by
      rw [← hsame y hpath j hj_eq]; exact hk₀_ne
    rw [← hj_eq]
    exact illuminates_of_H_rec_ne_zero hK hX hx hg_int M_top hj_ne
  obtain ⟨y, hy_miss, hnot⟩ := hW_blocked (t₀ - x k₀)
  exact hnot (hall_illum y hy_miss)

end HadwigerThreeClasses
