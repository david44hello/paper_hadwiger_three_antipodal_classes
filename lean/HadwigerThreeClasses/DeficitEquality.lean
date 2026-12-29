-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.OrderThreeLevel
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Minimal-Vector Preference Deficit Framework and Order Condition (1) (Sections 6.2–6.3)

Proves:
- **Theorem 6.1 (`theorem_6_1_proof`):** Bound (1.3) and reserved-light equality criterion (1.4),
- **Theorem 1.7 under `OrderCond1` (`theorem_1_7_cond1_proof`):** Normalized closure reduction
  to Theorem 6.1.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped ENNReal Classical

variable {d : ℕ}

/-! ### Helper lemmas for deficitViolation, boundary cones, and volume accounting -/

private lemma supportingSlack_pos_on_interior_de
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (hf : IsSupportingSlack K f) {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ interior K) :
    0 < f t := by
  rcases hf with ⟨hne, hnn, x₀, hx₀K, hfx₀⟩
  have hmax : ∀ z ∈ K, (-f.linear) z ≤ (-f.linear) x₀ := by
    intro z hz
    have h1 := f.map_vadd x₀ (z - x₀)
    simp only [vadd_eq_add, sub_add_cancel, hfx₀, add_zero] at h1
    have h2 : f.linear z - f.linear x₀ = f z := by rw [← map_sub, ← h1]
    simp only [LinearMap.neg_apply]; linarith [hnn z hz]
  have hlt := linear_lt_of_mem_interior ht hmax (neg_ne_zero.mpr hne)
  have h1 := f.map_vadd x₀ (t - x₀)
  simp only [vadd_eq_add, sub_add_cancel, hfx₀, add_zero] at h1
  have h2 : f.linear t - f.linear x₀ = f t := by rw [← map_sub, ← h1]
  simp only [LinearMap.neg_apply] at hlt
  linarith

private lemma missedSet_collision_closure_de
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ frontier K)
    {t s i j : EuclideanSpace ℝ (Fin d)}
    (hi : i ∈ missedSet K X Q t) (hj : j ∈ missedSet K X Q s)
    (hsum : t + i = s + j) :
    i ∈ missedSet K X Q s ∧ j ∈ missedSet K X Q t := by
  have hstep : ∀ {a b u v : EuclideanSpace ℝ (Fin d)},
      u ∈ missedSet K X Q a → v ∈ missedSet K X Q b → a + u = b + v →
      v ∈ missedSet K X Q a := by
    intro a b u v hu hv hab
    have huX : u ∈ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have hvXQ : v ∈ X \ Q := (Finset.mem_filter.mp hv).1
    refine Finset.mem_filter.mpr ⟨hvXQ, fun q hqQ hila => ?_⟩
    rcases hila with ⟨ε, hεpos, hεint⟩
    have hpos1 : 0 < 1 + ε := by linarith
    have hcomb : v + (ε / (1 + ε)) • (b - q) =
        (1 / (1 + ε)) • (v + ε • (a - q)) + (ε / (1 + ε)) • u := by
      have hba : b = a + u - v := eq_sub_of_add_eq hab.symm
      rw [hba]
      have hne : 1 + ε ≠ 0 := ne_of_gt hpos1
      calc
        v + (ε / (1 + ε)) • (a + u - v - q)
            = ((1 : ℝ) - ε / (1 + ε)) • v + (ε / (1 + ε)) • (a - q) + (ε / (1 + ε)) • u := by
          rw [sub_smul, one_smul]
          have : a + u - v - q = (a - q) + u - v := by abel
          rw [this, smul_sub, smul_add]; abel
        _ = (1 / (1 + ε)) • v + ((1 / (1 + ε)) * ε) • (a - q) + (ε / (1 + ε)) • u := by
          congr 2
          · congr 1; field_simp; ring
          · congr 1; field_simp
        _ = (1 / (1 + ε)) • (v + ε • (a - q)) + (ε / (1 + ε)) • u := by
          rw [smul_add, smul_smul]
    have hopen : v + (ε / (1 + ε)) • (b - q) ∈ openSegment ℝ (v + ε • (a - q)) u :=
      ⟨1 / (1 + ε), ε / (1 + ε), by positivity, by positivity, by field_simp, hcomb.symm⟩
    have hv_il : Illuminates K (b - q) v :=
      ⟨ε / (1 + ε), by positivity,
        hK.1.openSegment_interior_closure_subset_interior hεint
          (subset_closure (hK.frontier_subset (hX huX))) hopen⟩
    exact (Finset.mem_filter.mp hv).2 q hqQ hv_il
  exact ⟨hstep hj hi hsum.symm, hstep hi hj hsum⟩

private lemma missedSet_avoids_UQ_de
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Q : Finset (EuclideanSpace ℝ (Fin d))}
    {t i : EuclideanSpace ℝ (Fin d)}
    (hi : i ∈ missedSet K X Q t) :
    t + i ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K := by
  intro hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hqQ, u, huInt, hqu⟩
  have hil : Illuminates K (t - q) i := ⟨1, zero_lt_one, by
    have : i + (1 : ℝ) • (t - q) = u := by
      rw [one_smul]
      calc i + (t - q) = (t + i) - q := by abel
        _ = (u + q) - q := by rw [← hqu]
        _ = u := by abel
    rwa [this]⟩
  exact (Finset.mem_filter.mp hi).2 q hqQ hil

private lemma measurableSet_mem_missedSet_de
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {t : EuclideanSpace ℝ (Fin d) | x ∈ missedSet K X Q t} := by
  by_cases hx : x ∈ X \ Q
  · have heq : {t : EuclideanSpace ℝ (Fin d) | x ∈ missedSet K X Q t} =
        ⋂ q ∈ Q, {t | ¬ Illuminates K (t - q) x} := by
      ext t; simp [missedSet, hx]
    rw [heq]
    exact MeasurableSet.biInter Q.countable_toSet fun q _ =>
      ((isOpen_illuminates x).measurableSet.preimage (measurable_sub_const q)).compl
  · have heq : {t : EuclideanSpace ℝ (Fin d) | x ∈ missedSet K X Q t} = ∅ := by
      ext t; simp [missedSet, hx]
    rw [heq]; exact MeasurableSet.empty

private lemma volume_add_pieces_le_de
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q R : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q ⊆ X) (hR : R ⊆ X)
    (A : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (hA_meas : ∀ i ∈ R, MeasurableSet (A i))
    (hA_sub : ∀ i ∈ R, A i ⊆ interior K)
    (hA_disj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      Disjoint ((fun t => t + i) '' A i) ((fun t => t + j) '' A j))
    (hA_avoid : ∀ i ∈ R, Disjoint ((fun t => t + i) '' A i)
      (⋃ q ∈ Q, (fun p => p + q) '' interior K)) :
    volume (translateUnion K Q) + ∑ i ∈ R, volume (A i) ≤ volume (translateUnion K X) := by
  let UQ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ q ∈ Q, (fun p => p + q) '' interior K
  have hUQ_vol : volume UQ = volume (translateUnion K Q) :=
    (volume_translateUnion_eq_interior hK Q).symm
  have hpw : (R : Set _).PairwiseDisjoint (fun i => (fun t => t + i) '' A i) :=
    fun i hi j hj hne => hA_disj i hi j hj hne
  have hmeas_tr : ∀ i ∈ R, MeasurableSet ((fun t => t + i) '' A i) := fun i hi =>
    (Homeomorph.addRight i).toMeasurableEquiv.measurableSet_image.mpr (hA_meas i hi)
  have hdisj_UQ : Disjoint UQ (⋃ i ∈ R, (fun t => t + i) '' A i) := by
    rw [Set.disjoint_right]
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hiR, hyi⟩
    exact Set.disjoint_left.mp (hA_avoid i hiR) hyi
  have hunion_sub : UQ ∪ (⋃ i ∈ R, (fun t => t + i) '' A i) ⊆ translateUnion K X := by
    rintro y (hyQ | hyR)
    · rcases Set.mem_iUnion₂.mp hyQ with ⟨q, hqQ, p, hpInt, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨q, hQ hqQ, p, interior_subset hpInt, rfl⟩
    · rcases Set.mem_iUnion₂.mp hyR with ⟨i, hiR, t, htA, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hR hiR, t, interior_subset (hA_sub i hiR htA), rfl⟩
  have hU_meas : MeasurableSet (⋃ i ∈ R, (fun t => t + i) '' A i) :=
    MeasurableSet.biUnion R.countable_toSet hmeas_tr
  calc
    volume (translateUnion K Q) + ∑ i ∈ R, volume (A i)
        = volume UQ + ∑ i ∈ R, volume ((fun t => t + i) '' A i) := by
      rw [hUQ_vol]; congr 1
      refine Finset.sum_congr rfl fun i _ => by simp [image_add_right]
    _ = volume UQ + volume (⋃ i ∈ R, (fun t => t + i) '' A i) := by
      rw [measure_biUnion_finset hpw hmeas_tr]
    _ = volume (UQ ∪ ⋃ i ∈ R, (fun t => t + i) '' A i) :=
      (measure_union hdisj_UQ hU_meas).symm
    _ ≤ volume (translateUnion K X) := measure_mono hunion_sub

private lemma sSup_neg_inner_attained
    {S : Set (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty) (hcomp : IsCompact S)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∃ u ∈ S, -inner ℝ u v = sSup ((fun u => -inner ℝ u v) '' S)) ∧
      (∀ u ∈ S, -inner ℝ u v ≤ sSup ((fun u => -inner ℝ u v) '' S)) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) => -inner ℝ u v) :=
    (continuous_id.inner continuous_const).neg
  obtain ⟨u₀, hu₀S, hu₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hbdd : BddAbove ((fun u => -inner ℝ u v) '' S) :=
    ⟨-inner ℝ u₀ v, by rintro _ ⟨u, hu, rfl⟩; exact hu₀_max hu⟩
  have hsup_eq : sSup ((fun u => -inner ℝ u v) '' S) = -inner ℝ u₀ v :=
    le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hu₀_max hu))
      (le_csSup hbdd ⟨u₀, hu₀S, rfl⟩)
  exact ⟨⟨u₀, hu₀S, hsup_eq.symm⟩, fun u hu => hsup_eq.symm ▸ hu₀_max hu⟩

private lemma continuous_deficitViolation
    (D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d))
    (hne : (D k).Nonempty) (hcomp : IsCompact (D k)) :
    Continuous (fun v => deficitViolation D k v) := by
  obtain ⟨u₀, hu₀, hu₀_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  let M : ℝ := ‖u₀‖ + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ u ∈ D k, ‖u‖ ≤ M := fun u hu => le_trans (hu₀_max hu) (by dsimp [M]; linarith)
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / M, div_pos hε hM_pos, fun w hvw => ?_⟩
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin d),
      deficitViolation D k a - deficitViolation D k b ≤ M * ‖a - b‖ := by
    intro a b
    obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained hne hcomp a
    obtain ⟨_, hb_le⟩ := sSup_neg_inner_attained hne hcomp b
    have hdiff : -inner ℝ u a - (-inner ℝ u b) ≤ M * ‖a - b‖ := by
      have h1 : -inner ℝ u a - (-inner ℝ u b) = inner ℝ u (b - a) := by
        rw [inner_sub_right]; ring
      rw [h1]
      calc inner ℝ u (b - a) ≤ |inner ℝ u (b - a)| := le_abs_self _
        _ ≤ ‖u‖ * ‖b - a‖ := abs_real_inner_le_norm u (b - a)
        _ = ‖u‖ * ‖a - b‖ := by rw [norm_sub_rev]
        _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right (hM_bound u hu) (norm_nonneg _)
    unfold deficitViolation
    rw [← hu_eq]
    have h1 : max 0 (-inner ℝ u a) ≤ max 0 (-inner ℝ u b) + M * ‖a - b‖ := by
      have hnn : 0 ≤ M * ‖a - b‖ := mul_nonneg (le_of_lt hM_pos) (norm_nonneg _)
      exact max_le (by linarith [le_max_left (0 : ℝ) (-inner ℝ u b)])
        (by linarith [le_max_right (0 : ℝ) (-inner ℝ u b)])
    have h2 : max 0 (-inner ℝ u b) ≤ max 0 (sSup ((fun u => -inner ℝ u b) '' D k)) :=
      max_le_max_left 0 (hb_le u hu)
    linarith
  rw [Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hvw
  have h1 := hlip w v
  have h2 := hlip v w
  rw [norm_sub_rev] at h2
  have hmul : M * ‖w - v‖ < ε := by
    have := (lt_div_iff₀ hM_pos).mp hvw
    linarith
  constructor <;> linarith

private lemma deficitViolation_midpoint_strict
    (D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d))
    (hne : (D k).Nonempty) (hcomp : IsCompact (D k))
    (v w : EuclideanSpace ℝ (Fin d))
    (hlt : deficitViolation D k (v + w) < deficitViolation D k v) :
    deficitViolation D k v < deficitViolation D k (v - w) := by
  have hpos : 0 < deficitViolation D k v :=
    lt_of_le_of_lt (le_max_left 0 _) hlt
  obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained hne hcomp v
  have hv_eq : deficitViolation D k v = -inner ℝ u v := by
    unfold deficitViolation at hpos ⊢
    rw [← hu_eq] at hpos ⊢
    exact max_eq_right (le_of_lt (by
      by_contra hle; push Not at hle
      rw [max_eq_left hle] at hpos; exact lt_irrefl 0 hpos))
  obtain ⟨_, hplus_le⟩ := sSup_neg_inner_attained hne hcomp (v + w)
  obtain ⟨_, hminus_le⟩ := sSup_neg_inner_attained hne hcomp (v - w)
  have h1 : -inner ℝ u (v + w) ≤ deficitViolation D k (v + w) :=
    (hplus_le u hu).trans (le_max_right 0 _)
  have h2 : -inner ℝ u (v - w) ≤ deficitViolation D k (v - w) :=
    (hminus_le u hu).trans (le_max_right 0 _)
  have hsum : -inner ℝ u (v + w) + (-inner ℝ u (v - w)) = 2 * (-inner ℝ u v) := by
    rw [inner_add_right, inner_sub_right]; ring
  linarith

private lemma deficitPreferred_of_violation_lt
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {R : Finset (EuclideanSpace ℝ (Fin d))}
    {D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hD : ValidDeficitFamilies K R D)
    {𝒩 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {i j k : EuclideanSpace ℝ (Fin d)} (hkR : k ∈ R)
    (hjk : (j, k) ∉ 𝒩) (hik : (i, k) ∉ 𝒩)
    {v : EuclideanSpace ℝ (Fin d)}
    (hil_i : Illuminates K v i)
    (hlt : deficitViolation D k (v + (j - i)) < deficitViolation D k v) :
    DeficitPreferred R D 𝒩 v i j := by
  obtain ⟨hne, hcomp, hsup⟩ := hD.1 k hkR
  have hpos : 0 < deficitViolation D k v := lt_of_le_of_lt (le_max_left 0 _) hlt
  refine ⟨k, hkR, Or.inr ⟨hjk, hik, hpos, fun u huD humax => ?_⟩⟩
  obtain ⟨_, hplus_le⟩ := sSup_neg_inner_attained hne hcomp (v + (j - i))
  have h1 : -inner ℝ u (v + (j - i)) ≤ deficitViolation D k (v + (j - i)) :=
    (hplus_le u huD).trans (le_max_right 0 _)
  have hinner_pos : 0 < inner ℝ u (j - i) := by
    rw [inner_add_right] at h1; linarith
  have hlt_ij : inner ℝ u (i - k) < inner ℝ u (j - k) := by
    have : inner ℝ u (j - k) - inner ℝ u (i - k) = inner ℝ u (j - i) := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hpos_ik : 0 < inner ℝ u (i - k) := by
    rcases hil_i with ⟨s, hspos, hsint⟩
    have hpos_s : 0 < slackOfInwardNormal k u (i + s • v) :=
      supportingSlack_pos_on_interior_de (hsup u huD) hsint
    change 0 < inner ℝ u (i + s • v - k) at hpos_s
    have h2 : inner ℝ u (i + s • v - k) = inner ℝ u (i - k) + s * inner ℝ u v := by
      have : i + s • v - k = (i - k) + s • v := by abel
      rw [this, inner_add_right, inner_smul_right]
    rw [h2] at hpos_s
    nlinarith
  exact ⟨hpos_ik, hlt_ij⟩

private lemma volume_zero_boundary_cone
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {k : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty) (hcomp : IsCompact S)
    (hsup : ∀ u ∈ S, IsSupportingSlack K (slackOfInwardNormal k u))
    (i : EuclideanSpace ℝ (Fin d)) :
    volume {t : EuclideanSpace ℝ (Fin d) | sSup ((fun u => -inner ℝ u (t - i)) '' S) = 0} = 0 := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := {v | ∀ u ∈ S, 0 ≤ inner ℝ u v}
  have hC_conv : Convex ℝ C := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb _ u hu
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hv₁ u hu)) (mul_nonneg hb (hv₂ u hu))
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ u ∈ S, {v | 0 ≤ inner ℝ u v} := by ext v; simp [C]
    rw [heq]
    exact isClosed_biInter fun u _ => isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hsub : {t : EuclideanSpace ℝ (Fin d) | sSup ((fun u => -inner ℝ u (t - i)) '' S) = 0} ⊆
      (fun v => v + i) '' frontier C := by
    intro t ht
    refine ⟨t - i, ?_, by abel⟩
    rw [hC_closed.frontier_eq]
    obtain ⟨⟨u₀, hu₀S, hu₀_eq⟩, hall_le⟩ := sSup_neg_inner_attained hne hcomp (t - i)
    refine ⟨fun u hu => by have := hall_le u hu; rw [ht] at this; linarith, fun hint => ?_⟩
    obtain ⟨p₀, hp₀⟩ := hK.2.2
    have hp₀_pos : 0 < inner ℝ u₀ (p₀ - k) := supportingSlack_pos_on_interior_de (hsup u₀ hu₀S) hp₀
    obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (t - i) hint
    have hpk_ne : p₀ - k ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at hp₀_pos; exact lt_irrefl 0 hp₀_pos
    have hnorm_pos : 0 < ‖p₀ - k‖ := norm_pos_iff.mpr hpk_ne
    set ε : ℝ := r / (2 * ‖p₀ - k‖)
    have hεpos : 0 < ε := by positivity
    have hmem : (t - i) - ε • (p₀ - k) ∈ C := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : (t - i) - ε • (p₀ - k) - (t - i) = -(ε • (p₀ - k)) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hεpos)]
      dsimp [ε]; have : r / (2 * ‖p₀ - k‖) * ‖p₀ - k‖ = r / 2 := by field_simp
      rw [this]; linarith))
    have hnn := hmem u₀ hu₀S
    rw [inner_sub_right, inner_smul_right] at hnn
    have hu₀_zero : inner ℝ u₀ (t - i) = 0 := by linarith [hu₀_eq.trans ht]
    nlinarith
  have hfront0 : volume (frontier C) = 0 := hC_conv.addHaar_frontier volume
  have himg0 : volume ((fun v => v + i) '' frontier C) = 0 := by
    simp [image_add_right, hfront0]
  exact measure_mono_null hsub himg0

/-- Proof of Theorem 6.1 (`deficit`). -/
theorem theorem_6_1_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X) (hRne : (X \ Q).Nonempty)
    (D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (hD : ValidDeficitFamilies K (X \ Q) D)
    (𝒩 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (h𝒩 : ∀ p ∈ 𝒩, p.1 ∈ X \ Q ∧ p.2 ∈ X \ Q ∧ p.1 ≠ p.2 ∧ ¬ Compatible K p.1 p.2)
    (hpref : ∀ i ∈ X \ Q, ∀ j ∈ X \ Q, i ≠ j →
      ∀ v, Illuminates K v i → Illuminates K v j →
        ¬ (DeficitPreferred (X \ Q) D 𝒩 v i j ∧ DeficitPreferred (X \ Q) D 𝒩 v j i)) :
    volumeRatio K Q + max 0 ((minLights K X : ℝ) - (Q.card : ℝ)) ≤ volumeRatio K X ∧
      (Q = ∅ →
        ((minLights K X : ℝ) = volumeRatio K X ↔
          PairwiseAntipodal K (hullVertices X) ∧
            translateUnion K (hullVertices X) = translateUnion K X)) := by
  -- Reusable Part (a) core for any (X₀, Q₀, D₀, 𝒩₀)
  have hcore : ∀ (X₀ Q₀ : Finset (EuclideanSpace ℝ (Fin d)))
      (hX₀ : (X₀ : Set _) ⊆ frontier K) (hQ₀ : Q₀ ⊆ X₀)
      (D₀ : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
      (hD₀ : ValidDeficitFamilies K (X₀ \ Q₀) D₀)
      (𝒩₀ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (h𝒩₀ : ∀ p ∈ 𝒩₀, p.1 ∈ X₀ \ Q₀ ∧ p.2 ∈ X₀ \ Q₀ ∧ p.1 ≠ p.2 ∧ ¬ Compatible K p.1 p.2)
      (hpref₀ : ∀ i ∈ X₀ \ Q₀, ∀ j ∈ X₀ \ Q₀, i ≠ j →
        ∀ v, Illuminates K v i → Illuminates K v j →
          ¬ (DeficitPreferred (X₀ \ Q₀) D₀ 𝒩₀ v i j ∧ DeficitPreferred (X₀ \ Q₀) D₀ 𝒩₀ v j i)),
      volumeRatio K Q₀ + max 0 ((minLights K X₀ : ℝ) - (Q₀.card : ℝ)) ≤ volumeRatio K X₀ := by
    intro X₀ Q₀ hX₀ hQ₀ D₀ hD₀ 𝒩₀ h𝒩₀ hpref₀
    by_cases hle : minLights K X₀ ≤ Q₀.card
    · have hmax : max (0 : ℝ) ((minLights K X₀ : ℝ) - (Q₀.card : ℝ)) = 0 := by
        apply max_eq_left
        have : (minLights K X₀ : ℝ) ≤ (Q₀.card : ℝ) := by exact_mod_cast hle
        linarith
      rw [hmax, add_zero]
      unfold volumeRatio
      apply div_le_div_of_nonneg_right _ (le_of_lt hK.volume_toReal_pos)
      have hfinX : volume (translateUnion K X₀) ≠ ⊤ :=
        ne_of_lt (X₀.isCompact_biUnion fun x _ => hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
      exact ENNReal.toReal_mono hfinX (measure_mono (Set.iUnion₂_mono' fun x hx => ⟨x, hQ₀ hx, Subset.rfl⟩))
    · have hgt : Q₀.card < minLights K X₀ := by omega
      have hmax : max (0 : ℝ) ((minLights K X₀ : ℝ) - (Q₀.card : ℝ)) =
          (minLights K X₀ : ℝ) - (Q₀.card : ℝ) := by
        apply max_eq_right
        have : (Q₀.card : ℝ) < (minLights K X₀ : ℝ) := by exact_mod_cast hgt
        linarith
      rw [hmax]
      let R₀ := X₀ \ Q₀
      let eR : ↥R₀ ≃ Fin R₀.card := R₀.equivFin
      let ord (x : EuclideanSpace ℝ (Fin d)) : ℕ := if h : x ∈ R₀ then (eR ⟨x, h⟩).1 else R₀.card
      have hord_inj : ∀ i ∈ R₀, ∀ j ∈ R₀, ord i = ord j → i = j := by
        intro i hi j hj hEq
        simp only [ord, hi, hj, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (eR.injective (Fin.ext hEq))
      -- Null boundary set Z = ⋃ i ∈ R₀, ⋃ k ∈ R₀, Z_{i,k}
      let Z : Set (EuclideanSpace ℝ (Fin d)) :=
        ⋃ i ∈ R₀, ⋃ k ∈ R₀, {t | sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k) = 0}
      have hZ_null : volume Z = 0 := by
        refine le_antisymm ?_ zero_le
        calc
          volume Z ≤ ∑ i ∈ R₀, volume (⋃ k ∈ R₀, {t | sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k) = 0}) :=
            measure_biUnion_finset_le R₀ _
          _ ≤ ∑ i ∈ R₀, ∑ k ∈ R₀, volume {t | sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k) = 0} :=
            Finset.sum_le_sum fun i _ => measure_biUnion_finset_le R₀ _
          _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk => ?_
            exact volume_zero_boundary_cone hK (hD₀.1 k hk).1 (hD₀.1 k hk).2.1 (hD₀.1 k hk).2.2 i
      have hZ_meas : MeasurableSet Z := by
        refine MeasurableSet.biUnion R₀.countable_toSet fun i _ =>
          MeasurableSet.biUnion R₀.countable_toSet fun k hk => ?_
        -- sSup (-⟨u, t - i⟩) is continuous in t (same Lipschitz argument as deficitViolation, or closedness)
        have hcont : Continuous (fun t : EuclideanSpace ℝ (Fin d) =>
            sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k)) := by
          obtain ⟨u₀, hu₀, hu₀_max⟩ := (hD₀.1 k hk).2.1.exists_isMaxOn (hD₀.1 k hk).1 continuous_norm.continuousOn
          let M : ℝ := ‖u₀‖ + 1
          have hM_pos : 0 < M := by positivity
          rw [Metric.continuous_iff]
          intro t ε hε
          refine ⟨ε / M, div_pos hε hM_pos, fun s hts => ?_⟩
          have hlip : ∀ a b : EuclideanSpace ℝ (Fin d),
              sSup ((fun u => -inner ℝ u (a - i)) '' D₀ k) -
                sSup ((fun u => -inner ℝ u (b - i)) '' D₀ k) ≤ M * ‖a - b‖ := by
            intro a b
            obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained (hD₀.1 k hk).1 (hD₀.1 k hk).2.1 (a - i)
            obtain ⟨_, hb_le⟩ := sSup_neg_inner_attained (hD₀.1 k hk).1 (hD₀.1 k hk).2.1 (b - i)
            have h1 : -inner ℝ u (a - i) - (-inner ℝ u (b - i)) = inner ℝ u (b - a) := by
              rw [← inner_neg_right, ← inner_neg_right, ← inner_sub_right]; congr 1; abel
            have h2 : inner ℝ u (b - a) ≤ M * ‖a - b‖ := by
              calc inner ℝ u (b - a) ≤ |inner ℝ u (b - a)| := le_abs_self _
                _ ≤ ‖u‖ * ‖b - a‖ := abs_real_inner_le_norm _ _
                _ = ‖u‖ * ‖a - b‖ := by rw [norm_sub_rev]
                _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right
                    (le_trans (hu₀_max hu) (by dsimp [M]; linarith)) (norm_nonneg _)
            linarith [hb_le u hu]
          rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hts
          have h1 := hlip s t; have h2 := hlip t s; rw [norm_sub_rev] at h2
          have hmul : M * ‖s - t‖ < ε := by have := (lt_div_iff₀ hM_pos).mp hts; linarith
          constructor <;> linarith
        exact (isClosed_eq hcont continuous_const).measurableSet
      let U' : Set (EuclideanSpace ℝ (Fin d)) := interior K \ Z
      have hU'_meas : MeasurableSet U' := isOpen_interior.measurableSet.diff hZ_meas
      have hU'_vol : volume U' = volume K := by
        rw [measure_diff_null hZ_null, hK.volume_interior_eq]
      -- Deficit vectors A(i, t, k) : WithTop ℝ
      let A (i t k : EuclideanSpace ℝ (Fin d)) : WithTop ℝ :=
        if (i, k) ∈ 𝒩₀ then ⊤ else (deficitViolation D₀ k (t - i) : WithTop ℝ)
      let Ale (i j t : EuclideanSpace ℝ (Fin d)) : Prop := ∀ k ∈ R₀, A i t k ≤ A j t k
      let Aeq (i j t : EuclideanSpace ℝ (Fin d)) : Prop := ∀ k ∈ R₀, A i t k = A j t k
      let Sel (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
        (missedSet K X₀ Q₀ t).filter fun i =>
          (∀ j ∈ missedSet K X₀ Q₀ t, Ale j i t → Aeq j i t) ∧
          (∀ j ∈ missedSet K X₀ Q₀ t, Aeq j i t → ord i ≤ ord j)
      -- Existence of a selected label dominating any j ∈ W(t):
      have hex_sel : ∀ t, ∀ j ∈ missedSet K X₀ Q₀ t, ∃ i ∈ Sel t, Ale i j t := by
        intro t j hjW
        -- Induct on #{l ∈ W(t) | Ale l y t ∧ ¬ Aeq l y t}
        suffices ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin d)), y ∈ missedSet K X₀ Q₀ t →
            ((missedSet K X₀ Q₀ t).filter fun l => Ale l y t ∧ ¬ Aeq l y t).card ≤ m →
            ∃ i ∈ Sel t, Ale i y t by
          exact this (missedSet K X₀ Q₀ t).card j hjW (Finset.card_le_card (Finset.filter_subset _ _))
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro y hyW hm
          by_cases hmin : ∀ l ∈ missedSet K X₀ Q₀ t, Ale l y t → Aeq l y t
          · -- Among {l ∈ W(t) | Aeq l y t}, pick the one with minimum ord!
            let Ties := (missedSet K X₀ Q₀ t).filter fun l => Aeq l y t
            have hTies_ne : Ties.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyW, fun _ _ => rfl⟩⟩
            obtain ⟨i, hiT, himin⟩ := Ties.exists_min_image ord hTies_ne
            have hiW : i ∈ missedSet K X₀ Q₀ t := (Finset.mem_filter.mp hiT).1
            have hieq : Aeq i y t := (Finset.mem_filter.mp hiT).2
            refine ⟨i, Finset.mem_filter.mpr ⟨hiW, ?_, ?_⟩, fun k hk => (hieq k hk).le⟩
            · intro l hlW hle
              have hle' : Ale l y t := fun k hk => (hle k hk).trans (hieq k hk).le
              have heq' : Aeq l y t := hmin l hlW hle'
              exact fun k hk => (heq' k hk).trans (hieq k hk).symm
            · intro l hlW hleq
              exact himin l (Finset.mem_filter.mpr ⟨hlW, fun k hk => (hleq k hk).trans (hieq k hk)⟩)
          · push Not at hmin
            obtain ⟨l, hlW, hle, hneq⟩ := hmin
            have hlt : ((missedSet K X₀ Q₀ t).filter fun z => Ale z l t ∧ ¬ Aeq z l t).card <
                ((missedSet K X₀ Q₀ t).filter fun z => Ale z y t ∧ ¬ Aeq z y t).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => ?_, fun hEq => ?_⟩
              · rcases Finset.mem_filter.mp hz with ⟨hzW, hzl, hzne⟩
                refine Finset.mem_filter.mpr ⟨hzW, fun k hk => (hzl k hk).trans (hle k hk), fun hzy => ?_⟩
                apply hzne; intro k hk
                exact le_antisymm (hzl k hk) ((hle k hk).trans (hzy k hk).symm.le)
              · have hl_in : l ∈ (missedSet K X₀ Q₀ t).filter fun z => Ale z y t ∧ ¬ Aeq z y t :=
                  Finset.mem_filter.mpr ⟨hlW, hle, hneq⟩
                rw [← hEq] at hl_in
                exact (Finset.mem_filter.mp hl_in).2.2 (fun _ _ => rfl)
            obtain ⟨i, hiS, hil⟩ := ih _ (lt_of_lt_of_le hlt hm) l hlW le_rfl
            exact ⟨i, hiS, fun k hk => (hil k hk).trans (hle k hk)⟩
      -- Coverage on U': minLights K X₀ ≤ Q₀.card + (Sel t).card!
      have hcov : ∀ t ∈ U', minLights K X₀ ≤ Q₀.card + (Sel t).card := by
        intro t htU'
        have htU : t ∈ interior K := htU'.1
        have htnotZ : t ∉ Z := htU'.2
        -- For each i ∈ Sel t, ValidDeficitFamilies gives a single light w_i covering Y_i = {k ∈ R₀ | A i t k = 0}!
        have hlight_i : ∀ i ∈ Sel t, ∃ w : EuclideanSpace ℝ (Fin d),
            ∀ k ∈ R₀, A i t k = (0 : WithTop ℝ) → Illuminates K w k := by
          intro i hiS
          have hiR : i ∈ R₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hiS).1).1
          let Yi : Finset (EuclideanSpace ℝ (Fin d)) := R₀.filter fun k => A i t k = (0 : WithTop ℝ)
          have hpos_all : ∀ k ∈ Yi, ∀ u ∈ D₀ k, 0 < inner ℝ u (t - i) := by
            intro k hkY u huD
            have hkR : k ∈ R₀ := (Finset.mem_filter.mp hkY).1
            have hA0 : A i t k = (0 : WithTop ℝ) := (Finset.mem_filter.mp hkY).2
            have hnotN : (i, k) ∉ 𝒩₀ := fun hN => by
              dsimp [A] at hA0; rw [if_pos hN] at hA0; exact WithTop.top_ne_coe hA0
            have hd0 : deficitViolation D₀ k (t - i) = 0 := by
              dsimp [A] at hA0; rw [if_neg hnotN] at hA0
              exact WithTop.coe_inj.mp hA0
            have hsup_le : sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k) ≤ 0 := by
              unfold deficitViolation at hd0
              have := le_max_right (0 : ℝ) (sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k))
              linarith
            have hsup_ne0 : sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k) ≠ 0 := fun h0 =>
              htnotZ (Set.mem_iUnion₂.mpr ⟨i, hiR, Set.mem_iUnion₂.mpr ⟨k, hkR, h0⟩⟩)
            have hsup_lt : sSup ((fun u => -inner ℝ u (t - i)) '' D₀ k) < 0 :=
              lt_of_le_of_ne hsup_le hsup_ne0
            obtain ⟨_, hle_s⟩ := sSup_neg_inner_attained (hD₀.1 k hkR).1 (hD₀.1 k hkR).2.1 (t - i)
            have := hle_s u huD
            linarith
          obtain ⟨w, hw⟩ := hD₀.2 Yi (Finset.filter_subset _ _) ⟨t - i, hpos_all⟩
          exact ⟨w, fun k hkR hA0 => hw k (Finset.mem_filter.mpr ⟨hkR, hA0⟩)⟩
        choose wSel hwSel using hlight_i
        let VQ : Finset (EuclideanSpace ℝ (Fin d)) := Q₀.image fun q => t - q
        let VS : Finset (EuclideanSpace ℝ (Fin d)) := (Sel t).attach.image fun i => wSel i.1 i.2
        have hall : IlluminatesSet K (VQ ∪ VS) (X₀ : Set _) := by
          intro x hx
          have hxX : x ∈ X₀ := Finset.mem_coe.mp hx
          by_cases hxQ : x ∈ Q₀
          · exact ⟨t - x, Finset.mem_union_left VS (Finset.mem_image_of_mem _ hxQ),
              illuminates_of_mem_interior htU⟩
          · by_cases hxW : x ∈ missedSet K X₀ Q₀ t
            · obtain ⟨i, hiS, hle_ix⟩ := hex_sel t x hxW
              have hxR : x ∈ R₀ := (Finset.mem_filter.mp hxW).1
              have hnotN_xx : (x, x) ∉ 𝒩₀ := fun h => (h𝒩₀ (x, x) h).2.2.1 rfl
              have hAxx : A x t x = (0 : WithTop ℝ) := by
                dsimp [A]; rw [if_neg hnotN_xx]
                congr 1; unfold deficitViolation
                apply max_eq_left
                obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained (hD₀.1 x hxR).1 (hD₀.1 x hxR).2.1 (t - x)
                rw [← hu_eq]
                have hpos := supportingSlack_pos_on_interior_de ((hD₀.1 x hxR).2.2 u hu) htU
                change 0 < inner ℝ u (t - x) at hpos; linarith
              have hAix_le : A i t x ≤ (0 : WithTop ℝ) := hAxx ▸ hle_ix x hxR
              have hAix_ge : (0 : WithTop ℝ) ≤ A i t x := by
                dsimp [A]; split_ifs
                · exact le_top
                · exact WithTop.coe_le_coe.mpr (le_max_left 0 _)
              have hAix0 : A i t x = (0 : WithTop ℝ) := le_antisymm hAix_le hAix_ge
              exact ⟨wSel i hiS, Finset.mem_union_right VQ
                (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨i, hiS⟩)),
                hwSel i hiS x hxR hAix0⟩
            · have hex : ∃ q ∈ Q₀, Illuminates K (t - q) x := by
                by_contra hno; push Not at hno
                exact hxW (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX, hxQ⟩, hno⟩)
              obtain ⟨q, hqQ, hqil⟩ := hex
              exact ⟨t - q, Finset.mem_union_left VS (Finset.mem_image_of_mem _ hqQ), hqil⟩
        calc
          minLights K X₀ ≤ (VQ ∪ VS).card := minLights_le_of_illuminatesSet hall
          _ ≤ VQ.card + VS.card := Finset.card_union_le VQ VS
          _ ≤ Q₀.card + (Sel t).card := by
            have h1 : VQ.card ≤ Q₀.card := Finset.card_image_le
            have h2 : VS.card ≤ (Sel t).card :=
              Finset.card_image_le.trans (by simp)
            omega
      -- Pieces P_i = {t ∈ U' | i ∈ Sel t}
      let Piece (i : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
        {t ∈ U' | i ∈ Sel t}
      have hAle_meas : ∀ i ∈ R₀, ∀ j ∈ R₀, MeasurableSet {t : EuclideanSpace ℝ (Fin d) | Ale j i t} := by
        intro i _ j _
        have heq : {t : EuclideanSpace ℝ (Fin d) | Ale j i t} =
            ⋂ k ∈ R₀, {t | A j t k ≤ A i t k} := by ext t; simp [Ale]
        rw [heq]
        refine MeasurableSet.biInter R₀.countable_toSet fun k hk => ?_
        dsimp [A]
        by_cases hN1 : (j, k) ∈ 𝒩₀ <;> by_cases hN2 : (i, k) ∈ 𝒩₀
        · simp [hN1, hN2]
        · simp [hN1, hN2]
        · simp [hN1, hN2]
        · simp only [hN1, hN2, ↓reduceIte, WithTop.coe_le_coe]
          have hc1 : Continuous (fun t : EuclideanSpace ℝ (Fin d) => deficitViolation D₀ k (t - j)) :=
            (continuous_deficitViolation D₀ k (hD₀.1 k hk).1 (hD₀.1 k hk).2.1).comp
              (continuous_id.sub continuous_const)
          have hc2 : Continuous (fun t : EuclideanSpace ℝ (Fin d) => deficitViolation D₀ k (t - i)) :=
            (continuous_deficitViolation D₀ k (hD₀.1 k hk).1 (hD₀.1 k hk).2.1).comp
              (continuous_id.sub continuous_const)
          exact (isClosed_le hc1 hc2).measurableSet
      have hAeq_meas : ∀ i ∈ R₀, ∀ j ∈ R₀, MeasurableSet {t : EuclideanSpace ℝ (Fin d) | Aeq j i t} := by
        intro i hi j hj
        have heq : {t : EuclideanSpace ℝ (Fin d) | Aeq j i t} =
            {t | Ale j i t} ∩ {t | Ale i j t} := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Aeq, Ale]
          exact ⟨fun h => ⟨fun k hk => (h k hk).le, fun k hk => (h k hk).symm.le⟩,
            fun ⟨h1, h2⟩ k hk => le_antisymm (h1 k hk) (h2 k hk)⟩
        rw [heq]; exact (hAle_meas i hi j hj).inter (hAle_meas j hj i hi)
      have hPiece_meas : ∀ i ∈ R₀, MeasurableSet (Piece i) := by
        intro i hi
        have heq : Piece i = U' ∩ {t | i ∈ missedSet K X₀ Q₀ t} ∩
            (⋂ j ∈ R₀, {t | j ∉ missedSet K X₀ Q₀ t} ∪ {t | ¬ Ale j i t} ∪ {t | Aeq j i t}) ∩
            (⋂ j ∈ R₀.filter (fun j => ord j < ord i),
              {t | j ∉ missedSet K X₀ Q₀ t} ∪ {t | ¬ Aeq j i t}) := by
          ext t
          simp only [Piece, Sel, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨htU', hiW, hmin, hord⟩
            refine ⟨⟨⟨htU', hiW⟩, fun j _ => ?_⟩, fun j ⟨_, hlt⟩ => ?_⟩
            · by_cases hjW : j ∈ missedSet K X₀ Q₀ t
              · by_cases hle : Ale j i t
                · exact Or.inr (hmin j hjW hle)
                · exact Or.inl (Or.inr hle)
              · exact Or.inl (Or.inl hjW)
            · by_cases hjW : j ∈ missedSet K X₀ Q₀ t
              · right; intro heq; have := hord j hjW heq; omega
              · exact Or.inl hjW
          · rintro ⟨⟨⟨htU', hiW⟩, h1⟩, h2⟩
            refine ⟨htU', hiW, fun j hjW hle => ?_, fun j hjW heq => ?_⟩
            · rcases h1 j (Finset.mem_filter.mp hjW).1 with (hnotW | hnotLe) | hEq
              · exact absurd hjW hnotW
              · exact absurd hle hnotLe
              · exact hEq
            · by_contra hgt
              rcases h2 j ⟨(Finset.mem_filter.mp hjW).1, by omega⟩ with hnotW | hnotEq
              · exact hnotW hjW
              · exact hnotEq heq
        rw [heq]
        refine ((hU'_meas.inter (measurableSet_mem_missedSet_de K X₀ Q₀ i)).inter
          (MeasurableSet.biInter R₀.countable_toSet fun j hj =>
            ((measurableSet_mem_missedSet_de K X₀ Q₀ j).compl.union (hAle_meas i hi j hj).compl).union
              (hAeq_meas i hi j hj))).inter
          (MeasurableSet.biInter (R₀.filter _).countable_toSet fun j hj =>
            (measurableSet_mem_missedSet_de K X₀ Q₀ j).compl.union
              (hAeq_meas i hi j (Finset.mem_filter.mp hj).1).compl)
      -- Collision-freeness on U'!
      have hPiece_disj : ∀ i ∈ R₀, ∀ j ∈ R₀, i ≠ j →
          Disjoint ((fun t => t + i) '' Piece i) ((fun t => t + j) '' Piece j) := by
        intro i hiR j hjR hij
        rw [Set.disjoint_left]
        rintro y ⟨t, htP, rfl⟩ ⟨s, hsP, hts⟩
        have hclos := missedSet_collision_closure_de hK hX₀
          (Finset.mem_filter.mp htP.2).1 (Finset.mem_filter.mp hsP.2).1 hts.symm
        let v : EuclideanSpace ℝ (Fin d) := t - j
        have hv_eq : s - i = v := by
          dsimp [v]; have : t + i = s + j := hts.symm
          calc s - i = (s + j) - j - i := by abel
            _ = (t + i) - j - i := by rw [← this]
            _ = t - j := by abel
        have hv_il_i : Illuminates K v i := ⟨1, zero_lt_one, by
          rw [one_smul, ← hv_eq, add_sub_cancel]; exact hsP.1.1⟩
        have hv_il_j : Illuminates K v j := ⟨1, zero_lt_one, by
          rw [one_smul]; dsimp [v]; rw [add_sub_cancel]; exact htP.1.1⟩
        have hti_eq : t - i = v + (j - i) := by dsimp [v]; abel
        have hsj_eq : s - j = v - (j - i) := by
          have : s - j = (s - i) - (j - i) := by abel
          rw [this, hv_eq]
        -- Helper: A i t k < A j t k ⇒ DeficitPreferred R₀ D₀ 𝒩₀ v i j
        have hpref_ij_of_lt : (∃ k ∈ R₀, A i t k < A j t k) → DeficitPreferred R₀ D₀ 𝒩₀ v i j := by
          rintro ⟨k, hkR, hlt⟩
          dsimp [A] at hlt
          by_cases hjk : (j, k) ∈ 𝒩₀
          · by_cases hik : (i, k) ∈ 𝒩₀
            · rw [if_pos hik, if_pos hjk] at hlt; exact absurd hlt (lt_irrefl _)
            · exact ⟨k, hkR, Or.inl ⟨hjk, hik⟩⟩
          · by_cases hik : (i, k) ∈ 𝒩₀
            · rw [if_pos hik, if_neg hjk] at hlt; exact absurd hlt not_top_lt
            · rw [if_neg hik, if_neg hjk, WithTop.coe_lt_coe, hti_eq] at hlt
              exact deficitPreferred_of_violation_lt hD₀ hkR hjk hik hv_il_i hlt
        have hpref_ji_of_lt : (∃ k ∈ R₀, A j s k < A i s k) → DeficitPreferred R₀ D₀ 𝒩₀ v j i := by
          rintro ⟨k, hkR, hlt⟩
          dsimp [A] at hlt
          by_cases hik : (i, k) ∈ 𝒩₀
          · by_cases hjk : (j, k) ∈ 𝒩₀
            · rw [if_pos hjk, if_pos hik] at hlt; exact absurd hlt (lt_irrefl _)
            · exact ⟨k, hkR, Or.inl ⟨hik, hjk⟩⟩
          · by_cases hjk : (j, k) ∈ 𝒩₀
            · rw [if_pos hjk, if_neg hik] at hlt; exact absurd hlt not_top_lt
            · rw [if_neg hjk, if_neg hik, WithTop.coe_lt_coe, hv_eq] at hlt
              have hsj' : s - j = v + (i - j) := by rw [hsj_eq]; abel
              rw [hsj'] at hlt
              exact deficitPreferred_of_violation_lt hD₀ hkR hik hjk hv_il_j hlt
        -- Check if Aeq i j t or Aeq j i s:
        by_cases htie_t : Aeq i j t
        · -- A i t = A j t ⇒ Ale i j s (by convexity!) ⇒ Aeq i j s ⇒ tie-breaking contradiction!
          have hle_s : Ale i j s := by
            intro k hkR
            by_contra hlt_s
            push Not at hlt_s
            have heqk := htie_t k hkR
            dsimp [A] at hlt_s heqk
            by_cases hik : (i, k) ∈ 𝒩₀ <;> by_cases hjk : (j, k) ∈ 𝒩₀
            · rw [if_pos hjk, if_pos hik] at hlt_s; exact lt_irrefl _ hlt_s
            · rw [if_pos hik, if_neg hjk] at heqk; exact WithTop.top_ne_coe heqk
            · rw [if_pos hjk, if_neg hik] at hlt_s; exact not_top_lt hlt_s
            · rw [if_neg hjk, if_neg hik, WithTop.coe_lt_coe, hv_eq, hsj_eq] at hlt_s
              rw [if_neg hik, if_neg hjk, WithTop.coe_inj, hti_eq] at heqk
              have hmid := deficitViolation_midpoint_strict D₀ k (hD₀.1 k hkR).1 (hD₀.1 k hkR).2.1
                v (i - j) (by
                  have hsub : v + (i - j) = v - (j - i) := by abel
                  rwa [hsub])
              have : v - (i - j) = v + (j - i) := by abel
              rw [this] at hmid; linarith
          have htie_s : Aeq i j s := (Finset.mem_filter.mp hsP.2).2.1 i hclos.1 hle_s
          have hord1 := (Finset.mem_filter.mp htP.2).2.2 j hclos.2 (fun k hk => (htie_t k hk).symm)
          have hord2 := (Finset.mem_filter.mp hsP.2).2.2 i hclos.1 htie_s
          exact hij (hord_inj i hiR j hjR (le_antisymm hord1 hord2))
        · by_cases htie_s : Aeq j i s
          · -- Symmetrically, A j s = A i s ⇒ Ale j i t ⇒ Aeq j i t, contradicting htie_t!
            have hle_t : Ale j i t := by
              intro k hkR
              by_contra hlt_t
              push Not at hlt_t
              have heqk := htie_s k hkR
              dsimp [A] at hlt_t heqk
              by_cases hik : (i, k) ∈ 𝒩₀ <;> by_cases hjk : (j, k) ∈ 𝒩₀
              · rw [if_pos hik, if_pos hjk] at hlt_t; exact lt_irrefl _ hlt_t
              · rw [if_pos hik, if_neg hjk] at hlt_t; exact not_top_lt hlt_t
              · rw [if_pos hjk, if_neg hik] at heqk; exact WithTop.top_ne_coe heqk
              · rw [if_neg hik, if_neg hjk, WithTop.coe_lt_coe, hti_eq] at hlt_t
                rw [if_neg hjk, if_neg hik, WithTop.coe_inj, hsj_eq, hv_eq] at heqk
                have hmid := deficitViolation_midpoint_strict D₀ k (hD₀.1 k hkR).1 (hD₀.1 k hkR).2.1
                  v (j - i) hlt_t
                linarith
            have heq_t := (Finset.mem_filter.mp htP.2).2.1 j hclos.2 hle_t
            exact htie_t fun k hk => (heq_t k hk).symm
          · -- Neither is tied: minimality at t gives k₁ with A i t k₁ < A j t k₁, and at s gives k₂ with A j s k₂ < A i s k₂!
            have hlt1 : ∃ k ∈ R₀, A i t k < A j t k := by
              by_contra hno; push Not at hno
              exact htie_t fun k hk => ((Finset.mem_filter.mp htP.2).2.1 j hclos.2 hno k hk).symm
            have hlt2 : ∃ k ∈ R₀, A j s k < A i s k := by
              by_contra hno; push Not at hno
              exact htie_s fun k hk => ((Finset.mem_filter.mp hsP.2).2.1 i hclos.1 hno k hk).symm
            exact hpref₀ i hiR j hjR hij v hv_il_i hv_il_j ⟨hpref_ij_of_lt hlt1, hpref_ji_of_lt hlt2⟩
      have hPiece_avoid : ∀ i ∈ R₀, Disjoint ((fun t => t + i) '' Piece i)
          (⋃ q ∈ Q₀, (fun p => p + q) '' interior K) := by
        intro i _
        rw [Set.disjoint_left]
        rintro y ⟨t, htP, rfl⟩ hyQ
        exact missedSet_avoids_UQ_de (Finset.mem_filter.mp htP.2).1 hyQ
      -- Sum volumes over R₀
      have hsum_P : ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞) * volume K ≤ ∑ i ∈ R₀, volume (Piece i) := by
        have hlint_sum : ∀ (s : Finset (EuclideanSpace ℝ (Fin d)))
            (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
            (∀ k ∈ s, Measurable (f k)) →
            ∫⁻ t, (∑ k ∈ s, f k t) ∂volume = ∑ k ∈ s, ∫⁻ t, f k t ∂volume := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
              ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
        let indP (i : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          Set.indicator (Piece i) fun _ => (1 : ℝ≥0∞)
        have hsum_eq : ∑ i ∈ R₀, volume (Piece i) = ∫⁻ t, (∑ i ∈ R₀, indP i t) ∂volume := by
          rw [hlint_sum R₀ indP fun i hi => Measurable.indicator measurable_const (hPiece_meas i hi)]
          refine Finset.sum_congr rfl fun i hi => ?_
          dsimp [indP]; rw [lintegral_indicator (hPiece_meas i hi), lintegral_one, Measure.restrict_apply_univ]
        rw [hsum_eq]
        have hLHS_eq : ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞) * volume K =
            ∫⁻ t, Set.indicator U' (fun _ => ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞)) t ∂volume := by
          rw [lintegral_indicator hU'_meas, lintegral_const, Measure.restrict_apply_univ, hU'_vol]
        rw [hLHS_eq]
        refine lintegral_mono fun t => ?_
        by_cases htU' : t ∈ U'
        · rw [Set.indicator_of_mem htU']
          have hcard_eq : (∑ i ∈ R₀, indP i t) = ((Sel t).card : ℝ≥0∞) := by
            have h1 : ∀ i ∈ R₀, indP i t = if i ∈ Sel t then (1 : ℝ≥0∞) else 0 := fun i _ => by
              dsimp [indP]; rw [Set.indicator_apply]; simp [Piece, htU']
            have hsubS : Sel t ⊆ R₀ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsubS, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hcard_eq]
          exact Nat.cast_le.mpr (by have := hcov t htU'; omega)
        · rw [Set.indicator_of_notMem htU']; exact zero_le
      have hvol_le := (add_le_add (le_refl _) hsum_P).trans
        (volume_add_pieces_le_de hK hQ₀ Finset.sdiff_subset Piece hPiece_meas
          (fun _ _ _ h => h.1.1) hPiece_disj hPiece_avoid)
      have hfinX : volume (translateUnion K X₀) ≠ ⊤ :=
        ne_of_lt (X₀.isCompact_biUnion fun x _ =>
          hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
      have hfinQ : volume (translateUnion K Q₀) ≠ ⊤ :=
        ne_of_lt (Q₀.isCompact_biUnion fun x _ =>
          hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
      have hfin_prod : ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞) * volume K ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.volume_ne_top
      have hreal : (volume (translateUnion K Q₀)).toReal +
          ((minLights K X₀ - Q₀.card : ℕ) : ℝ) * (volume K).toReal ≤
          (volume (translateUnion K X₀)).toReal := by
        have h1 := ENNReal.toReal_mono hfinX hvol_le
        rwa [ENNReal.toReal_add hfinQ hfin_prod, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
      rw [Nat.cast_sub (le_of_lt hgt)] at hreal
      unfold volumeRatio
      have hpos := hK.volume_toReal_pos
      have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hpos)
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at hdiv
      exact hdiv
  refine ⟨hcore X Q hX hQ D hD 𝒩 h𝒩 hpref, ?_⟩
  -- Part (b): Q = ∅ equality criterion via equality_criterion_of_hereditary_strict!
  intro hQ0
  subst hQ0
  simp only [Finset.sdiff_empty] at hRne hD h𝒩 hpref
  apply equality_criterion_of_hereditary_strict K hK X hX hRne
  · -- Heredity: hbound for every Y ⊆ X
    intro Y hYX
    let 𝒩Y := {p ∈ 𝒩 | p.1 ∈ Y ∧ p.2 ∈ Y}
    have hDY : ValidDeficitFamilies K (Y \ ∅) D := by
      simp only [Finset.sdiff_empty]
      exact ⟨fun k hk => hD.1 k (hYX hk), fun Z hZY => hD.2 Z (hZY.trans hYX)⟩
    have h𝒩Y : ∀ p ∈ 𝒩Y, p.1 ∈ Y \ ∅ ∧ p.2 ∈ Y \ ∅ ∧ p.1 ≠ p.2 ∧ ¬ Compatible K p.1 p.2 := by
      simp only [Finset.sdiff_empty]
      intro p hp
      exact ⟨hp.2.1, hp.2.2, (h𝒩 p hp.1).2.2.1, (h𝒩 p hp.1).2.2.2⟩
    have hprefY : ∀ i ∈ Y \ ∅, ∀ j ∈ Y \ ∅, i ≠ j →
        ∀ v, Illuminates K v i → Illuminates K v j →
          ¬ (DeficitPreferred (Y \ ∅) D 𝒩Y v i j ∧ DeficitPreferred (Y \ ∅) D 𝒩Y v j i) := by
      simp only [Finset.sdiff_empty]
      intro i hi j hj hij v hvi hvj ⟨hp1, hp2⟩
      have lift : ∀ a b, a ∈ Y → b ∈ Y → DeficitPreferred Y D 𝒩Y v a b → DeficitPreferred X D 𝒩 v a b := by
        intro a b ha hb ⟨k, hkY, hcase⟩
        refine ⟨k, hYX hkY, ?_⟩
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1.1, fun hN => h2 ⟨hN, ha, hkY⟩⟩
        · exact Or.inr ⟨fun hN => h1 ⟨hN, hb, hkY⟩, fun hN => h2 ⟨hN, ha, hkY⟩, h3, h4⟩
      exact hpref i (hYX hi) j (hYX hj) hij v hvi hvj ⟨lift i j hi hj hp1, lift j i hj hi hp2⟩
    have h1 := hcore Y ∅ (fun y hy => hX (hYX hy)) (Finset.empty_subset Y) D hDY 𝒩Y h𝒩Y hprefY
    simp only [volumeRatio_empty, Finset.card_empty, Nat.cast_zero, sub_zero, zero_add] at h1
    exact le_trans (le_max_right 0 _) h1
  · -- Strictness on inclusion-minimal Y ⊆ X with a compatible pair!
    intro Y hYX hYmin ⟨i₀, hi₀Y, j₀, hj₀Y, hcomp₀⟩
    -- Pick a common light v of i₀, j₀ lying off all cone boundaries Z_k = {v | sSup (-⟨u, v⟩) = 0} (k ∈ Y)!
    let OpenLights : Set (EuclideanSpace ℝ (Fin d)) :=
      {v | Illuminates K v i₀} ∩ {v | Illuminates K v j₀}
    have hOL_open : IsOpen OpenLights :=
      (isOpen_illuminates i₀).inter (isOpen_illuminates j₀)
    have hOL_ne : OpenLights.Nonempty := hcomp₀.2
    let BadV : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ k ∈ Y, {v | sSup ((fun u => -inner ℝ u v) '' D k) = 0}
    have hBadV_null : volume BadV = 0 := by
      refine le_antisymm ?_ zero_le
      calc
        volume BadV ≤ ∑ k ∈ Y, volume {v | sSup ((fun u => -inner ℝ u v) '' D k) = 0} :=
          measure_biUnion_finset_le Y _
        _ = 0 := Finset.sum_eq_zero fun k hk => by
          have h := volume_zero_boundary_cone hK (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1
            (hD.1 k (hYX hk)).2.2 (0 : EuclideanSpace ℝ (Fin d))
          simpa using h
    have hv_ex : ∃ v ∈ OpenLights, v ∉ BadV := by
      by_contra hall
      push Not at hall
      have hpos : 0 < volume OpenLights := hOL_open.measure_pos volume hOL_ne
      have h0 : volume OpenLights = 0 := measure_mono_null hall hBadV_null
      rw [h0] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨v, ⟨hvi₀, hvj₀⟩, hv_good⟩ := hv_ex
    -- Restrict 𝒩 to Y × Y; by hpref, WLOG ¬ DeficitPreferred Y D 𝒩Y v j i!
    let 𝒩Y := {p ∈ 𝒩 | p.1 ∈ Y ∧ p.2 ∈ Y}
    have hpref_not_both : ¬ (DeficitPreferred Y D 𝒩Y v i₀ j₀ ∧ DeficitPreferred Y D 𝒩Y v j₀ i₀) := by
      rintro ⟨hp1, hp2⟩
      have lift : ∀ a b, a ∈ Y → b ∈ Y → DeficitPreferred Y D 𝒩Y v a b → DeficitPreferred X D 𝒩 v a b := by
        intro a b ha hb ⟨k, hkY, hcase⟩
        refine ⟨k, hYX hkY, ?_⟩
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1.1, fun hN => h2 ⟨hN, ha, hkY⟩⟩
        · exact Or.inr ⟨fun hN => h1 ⟨hN, hb, hkY⟩, fun hN => h2 ⟨hN, ha, hkY⟩, h3, h4⟩
      exact hpref i₀ (hYX hi₀Y) j₀ (hYX hj₀Y) hcomp₀.1 v hvi₀ hvj₀
        ⟨lift i₀ j₀ hi₀Y hj₀Y hp1, lift j₀ i₀ hj₀Y hi₀Y hp2⟩
    obtain ⟨i, hiY, j, hjY, hij_ne, hvi, hvj, hnot_pref_ji⟩ :
        ∃ i ∈ Y, ∃ j ∈ Y, i ≠ j ∧ Illuminates K v i ∧ Illuminates K v j ∧
          ¬ DeficitPreferred Y D 𝒩Y v j i := by
      by_cases h1 : DeficitPreferred Y D 𝒩Y v j₀ i₀
      · exact ⟨j₀, hj₀Y, i₀, hi₀Y, hcomp₀.1.symm, hvj₀, hvi₀, fun h2 => hpref_not_both ⟨h2, h1⟩⟩
      · exact ⟨i₀, hi₀Y, j₀, hj₀Y, hcomp₀.1, hvi₀, hvj₀, h1⟩
    -- Supporting slack g with g i = 0 and g j > 0 (from inclusion-minimality of Y!)
    have hg_ex : ∃ g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
        IsSupportingSlack K g ∧ g i = 0 ∧ 0 < g j := by
      have hv_sep : ∃ w : EuclideanSpace ℝ (Fin d), Illuminates K w j ∧ ¬ Illuminates K w i := by
        by_contra hall; push Not at hall
        obtain ⟨V, hVcard, hV⟩ := exists_finset_minLights hK (Y.erase i)
        have hallY : IlluminatesSet K V (Y : Set _) := by
          intro x hx
          have hxY : x ∈ Y := Finset.mem_coe.mp hx
          by_cases hxi : x = i
          · subst hxi
            obtain ⟨w, hwV, hwj⟩ := hV j (Finset.mem_erase.mpr ⟨hij_ne.symm, hjY⟩)
            exact ⟨w, hwV, hall w hwj⟩
          · exact hV x (Finset.mem_erase.mpr ⟨hxi, hxY⟩)
        have hle : minLights K Y ≤ minLights K (Y.erase i) := by
          rw [← hVcard]; exact minLights_le_of_illuminatesSet hallY
        have hlt := hYmin (Y.erase i) (Finset.erase_ssubset hiY)
        omega
      obtain ⟨w, ⟨s, hspos, hsint⟩, hnot_i⟩ := hv_sep
      let Ray : Set (EuclideanSpace ℝ (Fin d)) := {z | ∃ r : ℝ, 0 ≤ r ∧ z = i + r • w}
      have hRay_conv : Convex ℝ Ray := by
        rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ a b ha hb hab
        refine ⟨a * r₁ + b * r₂, by positivity, ?_⟩
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        have : a • i + b • i = i := by rw [← add_smul, hab, one_smul]
        calc a • i + (a * r₁) • w + (b • i + (b * r₂) • w)
            = (a • i + b • i) + ((a * r₁) • w + (b * r₂) • w) := by abel
          _ = i + ((a * r₁) • w + (b * r₂) • w) := by rw [this]
      have hdisj : Disjoint (interior K) Ray := by
        rw [Set.disjoint_left]
        rintro z hzInt ⟨r, hr0, rfl⟩
        by_cases hr : r = 0
        · rw [hr, zero_smul, add_zero] at hzInt
          exact (hK.frontier_eq_diff ▸ hX (hYX hiY)).2 hzInt
        · exact hnot_i ⟨r, lt_of_le_of_ne hr0 (Ne.symm hr), hzInt⟩
      obtain ⟨f, c, hf_int, hf_ray⟩ :=
        geometric_hahn_banach_open hK.1.interior isOpen_interior hRay_conv hdisj
      have hf_cl : ∀ z ∈ K, f z ≤ c := by
        intro z hz
        rw [← hK.closure_interior_eq] at hz
        exact (isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr (fun u hu => le_of_lt (hf_int u hu)) hz
      have hfi_eq : f i = c :=
        le_antisymm (hf_cl i (hK.frontier_subset (hX (hYX hiY)))) (hf_ray i ⟨0, le_rfl, by simp⟩)
      have hfw_nn : 0 ≤ f w := by
        have h1 := hf_ray (i + (1 : ℝ) • w) ⟨1, zero_le_one, rfl⟩
        rw [map_add, one_smul, hfi_eq] at h1; linarith
      let g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => f i - f z
          linear := -f.toLinearMap
          map_vadd' := fun z u => by
            simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, map_add]; ring }
      have hgj_pos : 0 < g j := by
        have h1 : f (j + s • w) < c := hf_int _ hsint
        rw [map_add, map_smul, smul_eq_mul, ← hfi_eq] at h1
        dsimp [g]; nlinarith
      have hg_ne : g.linear ≠ 0 := by
        intro h0
        have h1 := g.map_vadd i (j - i)
        simp only [vadd_eq_add, sub_add_cancel, h0, LinearMap.zero_apply, zero_add] at h1
        have : g i = 0 := by simp [g]
        linarith
      exact ⟨g, ⟨hg_ne, fun z hz => by dsimp [g]; linarith [hf_cl z hz],
        i, hK.frontier_subset (hX (hYX hiY)), by simp [g]⟩, by simp [g], hgj_pos⟩
    obtain ⟨g, hg_sup, hgi0, hgj_pos⟩ := hg_ex
    -- Define B = {k ∈ Y | (i, k) ∉ 𝒩Y ∧ deficitViolation D k v = 0}, pick small t₀ = i + ε • v
    let B : Finset (EuclideanSpace ℝ (Fin d)) :=
      Y.filter fun k => (i, k) ∉ 𝒩Y ∧ deficitViolation D k v = 0
    -- For every k ∈ B, sSup (-⟨u, v⟩) < 0 strictly!
    have hB_strict : ∀ k ∈ B, sSup ((fun u => -inner ℝ u v) '' D k) < 0 := by
      intro k hkB
      have hkY : k ∈ Y := (Finset.mem_filter.mp hkB).1
      have hd0 : deficitViolation D k v = 0 := (Finset.mem_filter.mp hkB).2.2
      have hle : sSup ((fun u => -inner ℝ u v) '' D k) ≤ 0 := by
        unfold deficitViolation at hd0; linarith [le_max_right (0 : ℝ) (sSup ((fun u => -inner ℝ u v) '' D k))]
      have hne0 : sSup ((fun u => -inner ℝ u v) '' D k) ≠ 0 := fun h0 =>
        hv_good (Set.mem_iUnion₂.mpr ⟨k, hkY, h0⟩)
      exact lt_of_le_of_ne hle hne0
    -- For every k ∈ Y \ B with (j, k) ∉ 𝒩Y, there exists u_k ∈ D k with ⟨u_k, i - k⟩ ≤ ⟨u_k, j - k⟩ and ⟨u_k, v⟩ < 0!
    have hout_wit : ∀ k ∈ Y \ B, (j, k) ∉ 𝒩Y →
        ∃ u ∈ D k, inner ℝ u (i - k) ≤ inner ℝ u (j - k) ∧ inner ℝ u v < 0 := by
      intro k hk hjk_notN
      have hkY : k ∈ Y := (Finset.mem_sdiff.mp hk).1
      have hknotB : k ∉ B := (Finset.mem_sdiff.mp hk).2
      have hik_notN : (i, k) ∉ 𝒩Y := fun hikN =>
        hnot_pref_ji ⟨k, hkY, Or.inl ⟨hikN, hjk_notN⟩⟩
      have hd_pos : 0 < deficitViolation D k v := by
        have hnn : 0 ≤ deficitViolation D k v := le_max_left 0 _
        refine lt_of_le_of_ne hnn fun h0 => hknotB (Finset.mem_filter.mpr ⟨hkY, hik_notN, h0.symm⟩)
      have hex_u : ∃ u ∈ D k, -inner ℝ u v = deficitViolation D k v ∧
          ¬ (0 < inner ℝ u (j - k) ∧ inner ℝ u (j - k) < inner ℝ u (i - k)) := by
        by_contra hall
        push Not at hall
        exact hnot_pref_ji ⟨k, hkY, Or.inr ⟨hik_notN, hjk_notN, hd_pos, hall⟩⟩
      obtain ⟨u, huD, humax, hnot_strict⟩ := hex_u
      -- Since v illuminates j and -⟨u, v⟩ > 0, 0 < ⟨u, j - k⟩ holds automatically!
      have hpos_jk : 0 < inner ℝ u (j - k) := by
        rcases hvj with ⟨s, hspos, hsint⟩
        have hpos_s : 0 < slackOfInwardNormal k u (j + s • v) :=
          supportingSlack_pos_on_interior_de ((hD.1 k (hYX hkY)).2.2 u huD) hsint
        change 0 < inner ℝ u (j + s • v - k) at hpos_s
        have h2 : inner ℝ u (j + s • v - k) = inner ℝ u (j - k) + s * inner ℝ u v := by
          have : j + s • v - k = (j - k) + s • v := by abel
          rw [this, inner_add_right, inner_smul_right]
        rw [h2] at hpos_s; nlinarith
      have hle : inner ℝ u (i - k) ≤ inner ℝ u (j - k) := by
        by_contra hgt; push Not at hgt; exact hnot_strict ⟨hpos_jk, hgt⟩
      exact ⟨u, huD, hle, by linarith⟩
    -- Choose small ε > 0 so t₀ = i + ε • v ∈ interior K and g.linear (t₀ - j) < 0!
    rcases hvi with ⟨s₁, hs₁, hv₁⟩
    set ε : ℝ := min s₁ (g j / (2 * (|g.linear v| + 1)))
    have hεpos : 0 < ε := lt_min hs₁ (div_pos hgj_pos (by positivity))
    let t₀ : EuclideanSpace ℝ (Fin d) := i + ε • v
    have ht₀_int : t₀ ∈ interior K :=
      illuminates_mono hK.1 (hK.frontier_subset (hX (hYX hiY))) hs₁ hv₁ hεpos (min_le_left _ _)
    have ht₀_gneg : g.linear (t₀ - j) < 0 := by
      have hg_sub : g.linear (i - j) = g i - g j := by
        have h1 := g.map_vadd j (i - j); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
      have h1 : t₀ - j = (i - j) + ε • v := by dsimp [t₀]; abel
      rw [h1, map_add, map_smul, smul_eq_mul, hg_sub, hgi0, zero_sub]
      have h2 : ε * g.linear v ≤ ε * |g.linear v| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hεpos)
      have h3 : ε * (|g.linear v| + 1) ≤ g j / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|g.linear v| + 1))).mp
          (min_le_right s₁ (g j / (2 * (|g.linear v| + 1))))
        linarith
      nlinarith
    -- Open neighborhood O of t₀ where:
    -- (1) t ∈ interior K, (2) g.linear (t - j) < 0 (so i ∈ W_j(t)),
    -- (3) ∀ k ∈ B, sSup (-⟨u, t - i⟩) < 0 (so A i t k = 0),
    -- (4) ∀ k ∈ Y \ B with (j, k) ∉ 𝒩Y, ∃ u ∈ D k, ⟨u, t - j⟩ < 0 (so t - j misses k)!
    let O : Set (EuclideanSpace ℝ (Fin d)) :=
      interior K ∩
      {t | g.linear (t - j) < 0} ∩
      (⋂ k ∈ B, {t | sSup ((fun u => -inner ℝ u (t - i)) '' D k) < 0}) ∩
      (⋂ k ∈ (Y \ B).filter (fun k => (j, k) ∉ 𝒩Y),
        ⋃ u ∈ D k, {t | inner ℝ u (t - j) < 0})
    have hcont_sup : ∀ k ∈ Y, Continuous (fun t : EuclideanSpace ℝ (Fin d) =>
        sSup ((fun u => -inner ℝ u (t - i)) '' D k)) := by
      intro k hk
      obtain ⟨u₀, _, hu₀_max⟩ := (hD.1 k (hYX hk)).2.1.exists_isMaxOn (hD.1 k (hYX hk)).1 continuous_norm.continuousOn
      let M : ℝ := ‖u₀‖ + 1
      have hM_pos : 0 < M := by positivity
      rw [Metric.continuous_iff]
      intro t δ hδ
      refine ⟨δ / M, div_pos hδ hM_pos, fun s hts => ?_⟩
      have hlip : ∀ a b : EuclideanSpace ℝ (Fin d),
          sSup ((fun u => -inner ℝ u (a - i)) '' D k) -
            sSup ((fun u => -inner ℝ u (b - i)) '' D k) ≤ M * ‖a - b‖ := by
        intro a b
        obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1 (a - i)
        obtain ⟨_, hb_le⟩ := sSup_neg_inner_attained (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1 (b - i)
        have h1 : -inner ℝ u (a - i) - (-inner ℝ u (b - i)) = inner ℝ u (b - a) := by
          rw [← inner_neg_right, ← inner_neg_right, ← inner_sub_right]; congr 1; abel
        have h2 : inner ℝ u (b - a) ≤ M * ‖a - b‖ := by
          calc inner ℝ u (b - a) ≤ |inner ℝ u (b - a)| := le_abs_self _
            _ ≤ ‖u‖ * ‖b - a‖ := abs_real_inner_le_norm _ _
            _ = ‖u‖ * ‖a - b‖ := by rw [norm_sub_rev]
            _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right
                (le_trans (hu₀_max hu) (by dsimp [M]; linarith)) (norm_nonneg _)
        linarith [hb_le u hu]
      rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hts
      have h1 := hlip s t; have h2 := hlip t s; rw [norm_sub_rev] at h2
      have hmul : M * ‖s - t‖ < δ := by have := (lt_div_iff₀ hM_pos).mp hts; linarith
      constructor <;> linarith
    have hO_open : IsOpen O := by
      refine ((isOpen_interior.inter
        (isOpen_lt (g.linear.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
          continuous_const)).inter
        (isOpen_biInter_finset fun k hk =>
          isOpen_lt (hcont_sup k (Finset.mem_filter.mp hk).1) continuous_const)).inter
        (isOpen_biInter_finset fun k _ => isOpen_biUnion fun u _ =>
          isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
    have hO_ne : O.Nonempty := by
      refine ⟨t₀, ⟨⟨ht₀_int, ht₀_gneg⟩, ?_⟩, ?_⟩
      · refine Set.mem_iInter₂.mpr fun k hkB => ?_
        change sSup ((fun u => -inner ℝ u (t₀ - i)) '' D k) < 0
        have hkY : k ∈ Y := (Finset.mem_filter.mp hkB).1
        obtain ⟨⟨u, huD, hu_eq⟩, _⟩ :=
          sSup_neg_inner_attained (hD.1 k (hYX hkY)).1 (hD.1 k (hYX hkY)).2.1 (t₀ - i)
        obtain ⟨_, hv_le⟩ := sSup_neg_inner_attained (hD.1 k (hYX hkY)).1 (hD.1 k (hYX hkY)).2.1 v
        have hti : t₀ - i = ε • v := by dsimp [t₀]; abel
        rw [← hu_eq, hti, inner_smul_right]
        have hlt := hB_strict k hkB
        have h1 := hv_le u huD
        nlinarith
      · refine Set.mem_iInter₂.mpr fun k hk => ?_
        obtain ⟨u, huD, hle_ij, huv_neg⟩ := hout_wit k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
        refine Set.mem_iUnion₂.mpr ⟨u, huD, ?_⟩
        change inner ℝ u (t₀ - j) < 0
        have h1 : t₀ - j = ((i - k) - (j - k)) + ε • v := by dsimp [t₀]; abel
        rw [h1, inner_add_right, inner_sub_right, inner_smul_right]
        nlinarith
    -- Now reserve Qj = {j}, run minimal-vector selection over FULL coordinate space Y on U'_Y!
    let Qj : Finset (EuclideanSpace ℝ (Fin d)) := {j}
    let Rj : Finset (EuclideanSpace ℝ (Fin d)) := Y \ Qj
    have hQj_sub : Qj ⊆ Y := Finset.singleton_subset_iff.mpr hjY
    let eR : ↥Rj ≃ Fin Rj.card := Rj.equivFin
    let ord (x : EuclideanSpace ℝ (Fin d)) : ℕ := if h : x ∈ Rj then (eR ⟨x, h⟩).1 else Rj.card
    have hord_inj : ∀ a ∈ Rj, ∀ b ∈ Rj, ord a = ord b → a = b := by
      intro a ha b hb hEq; simp only [ord, ha, hb, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (eR.injective (Fin.ext hEq))
    let ZY : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ a ∈ Y, ⋃ k ∈ Y, {t | sSup ((fun u => -inner ℝ u (t - a)) '' D k) = 0}
    have hZY_null : volume ZY = 0 := by
      refine le_antisymm ?_ zero_le
      calc volume ZY ≤ ∑ a ∈ Y, ∑ k ∈ Y, volume {t | sSup ((fun u => -inner ℝ u (t - a)) '' D k) = 0} :=
            (measure_biUnion_finset_le Y _).trans (Finset.sum_le_sum fun a _ => measure_biUnion_finset_le Y _)
        _ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k hk =>
            volume_zero_boundary_cone hK (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1 (hD.1 k (hYX hk)).2.2 a
    have hZY_meas : MeasurableSet ZY := by
      refine MeasurableSet.biUnion Y.countable_toSet fun a _ =>
        MeasurableSet.biUnion Y.countable_toSet fun k hk => ?_
      have hcont : Continuous (fun t : EuclideanSpace ℝ (Fin d) =>
          sSup ((fun u => -inner ℝ u (t - a)) '' D k)) := by
        obtain ⟨u₀, _, hu₀_max⟩ := (hD.1 k (hYX hk)).2.1.exists_isMaxOn (hD.1 k (hYX hk)).1 continuous_norm.continuousOn
        let M : ℝ := ‖u₀‖ + 1; have hM_pos : 0 < M := by positivity
        rw [Metric.continuous_iff]; intro t δ hδ
        refine ⟨δ / M, div_pos hδ hM_pos, fun s hts => ?_⟩
        have hlip : ∀ p q : EuclideanSpace ℝ (Fin d),
            sSup ((fun u => -inner ℝ u (p - a)) '' D k) -
              sSup ((fun u => -inner ℝ u (q - a)) '' D k) ≤ M * ‖p - q‖ := by
          intro p q
          obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1 (p - a)
          obtain ⟨_, hq_le⟩ := sSup_neg_inner_attained (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1 (q - a)
          have h1 : -inner ℝ u (p - a) - (-inner ℝ u (q - a)) = inner ℝ u (q - p) := by
            rw [← inner_neg_right, ← inner_neg_right, ← inner_sub_right]; congr 1; abel
          have h2 : inner ℝ u (q - p) ≤ M * ‖p - q‖ := by
            calc inner ℝ u (q - p) ≤ |inner ℝ u (q - p)| := le_abs_self _
              _ ≤ ‖u‖ * ‖q - p‖ := abs_real_inner_le_norm _ _
              _ = ‖u‖ * ‖p - q‖ := by rw [norm_sub_rev]
              _ ≤ M * ‖p - q‖ := mul_le_mul_of_nonneg_right
                  (le_trans (hu₀_max hu) (by dsimp [M]; linarith)) (norm_nonneg _)
          linarith [hq_le u hu]
        rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hts
        have h1 := hlip s t; have h2 := hlip t s; rw [norm_sub_rev] at h2
        have hmul : M * ‖s - t‖ < δ := by have := (lt_div_iff₀ hM_pos).mp hts; linarith
        constructor <;> linarith
      exact (isClosed_eq hcont continuous_const).measurableSet
    let U' : Set (EuclideanSpace ℝ (Fin d)) := interior K \ ZY
    have hU'_meas : MeasurableSet U' := isOpen_interior.measurableSet.diff hZY_meas
    have hU'_vol : volume U' = volume K := by rw [measure_diff_null hZY_null, hK.volume_interior_eq]
    let AY (a t k : EuclideanSpace ℝ (Fin d)) : WithTop ℝ :=
      if (a, k) ∈ 𝒩Y then ⊤ else (deficitViolation D k (t - a) : WithTop ℝ)
    let AYle (a b t : EuclideanSpace ℝ (Fin d)) : Prop := ∀ k ∈ Y, AY a t k ≤ AY b t k
    let AYeq (a b t : EuclideanSpace ℝ (Fin d)) : Prop := ∀ k ∈ Y, AY a t k = AY b t k
    let Selj (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
      (missedSet K Y Qj t).filter fun a =>
        (∀ b ∈ missedSet K Y Qj t, AYle b a t → AYeq b a t) ∧
        (∀ b ∈ missedSet K Y Qj t, AYeq b a t → ord a ≤ ord b)
    have hex_selj : ∀ t, ∀ b ∈ missedSet K Y Qj t, ∃ a ∈ Selj t, AYle a b t := by
      intro t b hbW
      suffices ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin d)), y ∈ missedSet K Y Qj t →
          ((missedSet K Y Qj t).filter fun l => AYle l y t ∧ ¬ AYeq l y t).card ≤ m →
          ∃ a ∈ Selj t, AYle a y t by
        exact this (missedSet K Y Qj t).card b hbW (Finset.card_le_card (Finset.filter_subset _ _))
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro y hyW hm
        by_cases hmin : ∀ l ∈ missedSet K Y Qj t, AYle l y t → AYeq l y t
        · let Ties := (missedSet K Y Qj t).filter fun l => AYeq l y t
          have hTies_ne : Ties.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyW, fun _ _ => rfl⟩⟩
          obtain ⟨a, haT, hamin⟩ := Ties.exists_min_image ord hTies_ne
          have haW : a ∈ missedSet K Y Qj t := (Finset.mem_filter.mp haT).1
          have haeq : AYeq a y t := (Finset.mem_filter.mp haT).2
          refine ⟨a, Finset.mem_filter.mpr ⟨haW, ?_, ?_⟩, fun k hk => (haeq k hk).le⟩
          · intro l hlW hle
            have heq' : AYeq l y t := hmin l hlW fun k hk => (hle k hk).trans (haeq k hk).le
            exact fun k hk => (heq' k hk).trans (haeq k hk).symm
          · intro l hlW hleq
            exact hamin l (Finset.mem_filter.mpr ⟨hlW, fun k hk => (hleq k hk).trans (haeq k hk)⟩)
        · push Not at hmin; obtain ⟨l, hlW, hle, hneq⟩ := hmin
          have hlt : ((missedSet K Y Qj t).filter fun z => AYle z l t ∧ ¬ AYeq z l t).card <
              ((missedSet K Y Qj t).filter fun z => AYle z y t ∧ ¬ AYeq z y t).card := by
            apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => ?_, fun hEq => ?_⟩
            · rcases Finset.mem_filter.mp hz with ⟨hzW, hzl, hzne⟩
              refine Finset.mem_filter.mpr ⟨hzW, fun k hk => (hzl k hk).trans (hle k hk), fun hzy => ?_⟩
              apply hzne; intro k hk; exact le_antisymm (hzl k hk) ((hle k hk).trans (hzy k hk).symm.le)
            · have hl_in : l ∈ (missedSet K Y Qj t).filter fun z => AYle z y t ∧ ¬ AYeq z y t :=
                Finset.mem_filter.mpr ⟨hlW, hle, hneq⟩
              rw [← hEq] at hl_in; exact (Finset.mem_filter.mp hl_in).2.2 (fun _ _ => rfl)
          obtain ⟨a, haS, hal⟩ := ih _ (lt_of_lt_of_le hlt hm) l hlW le_rfl
          exact ⟨a, haS, fun k hk => (hal k hk).trans (hle k hk)⟩
    have hlight_a : ∀ t ∈ U', ∀ a ∈ Selj t, ∃ w : EuclideanSpace ℝ (Fin d),
        ∀ k ∈ Y, AY a t k = (0 : WithTop ℝ) → Illuminates K w k := by
      intro t htU' a haS
      have haY : a ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp haS).1).1).1
      let Ya : Finset (EuclideanSpace ℝ (Fin d)) := Y.filter fun k => AY a t k = (0 : WithTop ℝ)
      have hpos_all : ∀ k ∈ Ya, ∀ u ∈ D k, 0 < inner ℝ u (t - a) := by
        intro k hkY u huD
        have hkY' : k ∈ Y := (Finset.mem_filter.mp hkY).1
        have hA0 : AY a t k = (0 : WithTop ℝ) := (Finset.mem_filter.mp hkY).2
        have hnotN : (a, k) ∉ 𝒩Y := fun hN => by dsimp [AY] at hA0; rw [if_pos hN] at hA0; exact WithTop.top_ne_coe hA0
        have hd0 : deficitViolation D k (t - a) = 0 := by
          dsimp [AY] at hA0; rw [if_neg hnotN] at hA0; exact WithTop.coe_inj.mp hA0
        have hsup_le : sSup ((fun u => -inner ℝ u (t - a)) '' D k) ≤ 0 := by
          unfold deficitViolation at hd0; linarith [le_max_right (0 : ℝ) (sSup ((fun u => -inner ℝ u (t - a)) '' D k))]
        have hsup_ne0 : sSup ((fun u => -inner ℝ u (t - a)) '' D k) ≠ 0 := fun h0 =>
          htU'.2 (Set.mem_iUnion₂.mpr ⟨a, haY, Set.mem_iUnion₂.mpr ⟨k, hkY', h0⟩⟩)
        obtain ⟨_, hle_s⟩ := sSup_neg_inner_attained (hD.1 k (hYX hkY')).1 (hD.1 k (hYX hkY')).2.1 (t - a)
        have := hle_s u huD
        have := lt_of_le_of_ne hsup_le hsup_ne0
        linarith
      obtain ⟨w, hw⟩ := hD.2 Ya ((Finset.filter_subset _ _).trans hYX) ⟨t - a, hpos_all⟩
      exact ⟨w, fun k hkY hA0 => hw k (Finset.mem_filter.mpr ⟨hkY, hA0⟩)⟩
    have hcov_all : ∀ t ∈ U', minLights K Y - 1 ≤ (Selj t).card := by
      intro t htU'
      choose wSel hwSel using hlight_a t htU'
      let VS : Finset (EuclideanSpace ℝ (Fin d)) := (Selj t).attach.image fun a => wSel a.1 a.2
      have hall : IlluminatesSet K (insert (t - j) VS) (Y : Set _) := by
        intro x hx
        have hxY : x ∈ Y := Finset.mem_coe.mp hx
        by_cases hxj : Illuminates K (t - j) x
        · exact ⟨t - j, Finset.mem_insert_self _ _, hxj⟩
        · have hx_nej : x ≠ j := fun h => hxj (h ▸ illuminates_of_mem_interior htU'.1)
          have hxW : x ∈ missedSet K Y Qj t :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxY, Finset.mem_singleton.not.mpr hx_nej⟩,
              fun q hq => (Finset.mem_singleton.mp hq) ▸ hxj⟩
          obtain ⟨a, haS, hle_ax⟩ := hex_selj t x hxW
          have hnotN_xx : (x, x) ∉ 𝒩Y := fun h => (h𝒩 (x, x) h.1).2.2.1 rfl
          have hAxx : AY x t x = (0 : WithTop ℝ) := by
            dsimp [AY]; rw [if_neg hnotN_xx]; congr 1; unfold deficitViolation; apply max_eq_left
            obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained (hD.1 x (hYX hxY)).1 (hD.1 x (hYX hxY)).2.1 (t - x)
            rw [← hu_eq]; have hpos := supportingSlack_pos_on_interior_de ((hD.1 x (hYX hxY)).2.2 u hu) htU'.1
            change 0 < inner ℝ u (t - x) at hpos; linarith
          have hAax0 : AY a t x = (0 : WithTop ℝ) := le_antisymm (hAxx ▸ hle_ax x hxY) (by
            dsimp [AY]; split_ifs
            · exact le_top
            · exact WithTop.coe_le_coe.mpr (le_max_left 0 _))
          exact ⟨wSel a haS, Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a, haS⟩)),
            hwSel a haS x hxY hAax0⟩
      have hle : minLights K Y ≤ 1 + (Selj t).card := by
        calc minLights K Y ≤ (insert (t - j) VS).card := minLights_le_of_illuminatesSet hall
          _ ≤ VS.card + 1 := Finset.card_insert_le _ _
          _ ≤ (Selj t).card + 1 := Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1
          _ = 1 + (Selj t).card := Nat.add_comm _ _
      omega
    have hcov_O : ∀ t ∈ O ∩ U', minLights K Y ≤ (Selj t).card := by
      rintro t ⟨⟨⟨⟨htU, hgt_neg⟩, hB_neg⟩, hout_neg⟩, htU'⟩
      -- Show i ∈ missedSet K Y Qj t
      have hi_not_il : ¬ Illuminates K (t - j) i := by
        rintro ⟨s, hspos, hsint⟩
        change g.linear (t - j) < 0 at hgt_neg
        have hpos := supportingSlack_pos_on_interior_de hg_sup hsint
        have h1 := g.map_vadd i (s • (t - j))
        simp only [vadd_eq_add, map_smul, smul_eq_mul, hgi0, add_zero] at h1
        have : s * g.linear (t - j) = g (i + s • (t - j)) := by rw [add_comm, ← h1]
        nlinarith
      have hiW : i ∈ missedSet K Y Qj t :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiY, Finset.mem_singleton.not.mpr hij_ne⟩,
          fun q hq => (Finset.mem_singleton.mp hq) ▸ hi_not_il⟩
      obtain ⟨a₀, ha₀S, hle_a₀i⟩ := hex_selj t i hiW
      choose wSel hwSel using hlight_a t htU'
      let VS : Finset (EuclideanSpace ℝ (Fin d)) := (Selj t).attach.image fun a => wSel a.1 a.2
      have hall : IlluminatesSet K VS (Y : Set _) := by
        intro x hx
        have hxY : x ∈ Y := Finset.mem_coe.mp hx
        by_cases hxj : Illuminates K (t - j) x
        · -- Show x ∈ B!
          have hxB : x ∈ B := by
            by_contra hxnotB
            by_cases hN : (j, x) ∈ 𝒩Y
            · have hnc := (h𝒩 (j, x) hN.1).2.2.2
              have hne := (h𝒩 (j, x) hN.1).2.2.1
              exact hnc ⟨hne, t - j, illuminates_of_mem_interior htU, hxj⟩
            · have hex := Set.mem_iInter₂.mp hout_neg x
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxY, hxnotB⟩, hN⟩)
              rcases Set.mem_iUnion₂.mp hex with ⟨u, huD, huneg⟩
              rcases hxj with ⟨s, hspos, hsint⟩
              have hpos := supportingSlack_pos_on_interior_de ((hD.1 x (hYX hxY)).2.2 u huD) hsint
              change 0 < inner ℝ u (x + s • (t - j) - x) at hpos
              change inner ℝ u (t - j) < 0 at huneg
              have : x + s • (t - j) - x = s • (t - j) := by abel
              rw [this, inner_smul_right] at hpos
              nlinarith
          have hik_notN : (i, x) ∉ 𝒩Y := (Finset.mem_filter.mp hxB).2.1
          have hsup_neg : sSup ((fun u => -inner ℝ u (t - i)) '' D x) < 0 :=
            Set.mem_iInter₂.mp hB_neg x hxB
          have hAix0 : AY i t x = (0 : WithTop ℝ) := by
            dsimp [AY]; rw [if_neg hik_notN]; congr 1; unfold deficitViolation
            exact max_eq_left (le_of_lt hsup_neg)
          have hAa₀x0 : AY a₀ t x = (0 : WithTop ℝ) := le_antisymm (hAix0 ▸ hle_a₀i x hxY) (by
            dsimp [AY]; split_ifs
            · exact le_top
            · exact WithTop.coe_le_coe.mpr (le_max_left 0 _))
          exact ⟨wSel a₀ ha₀S, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a₀, ha₀S⟩),
            hwSel a₀ ha₀S x hxY hAa₀x0⟩
        · have hx_nej : x ≠ j := fun h => hxj (h ▸ illuminates_of_mem_interior htU)
          have hxW : x ∈ missedSet K Y Qj t :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxY, Finset.mem_singleton.not.mpr hx_nej⟩,
              fun q hq => (Finset.mem_singleton.mp hq) ▸ hxj⟩
          obtain ⟨a, haS, hle_ax⟩ := hex_selj t x hxW
          have hnotN_xx : (x, x) ∉ 𝒩Y := fun h => (h𝒩 (x, x) h.1).2.2.1 rfl
          have hAxx : AY x t x = (0 : WithTop ℝ) := by
            dsimp [AY]; rw [if_neg hnotN_xx]; congr 1; unfold deficitViolation; apply max_eq_left
            obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := sSup_neg_inner_attained (hD.1 x (hYX hxY)).1 (hD.1 x (hYX hxY)).2.1 (t - x)
            rw [← hu_eq]; have hpos := supportingSlack_pos_on_interior_de ((hD.1 x (hYX hxY)).2.2 u hu) htU
            change 0 < inner ℝ u (t - x) at hpos; linarith
          have hAax0 : AY a t x = (0 : WithTop ℝ) := le_antisymm (hAxx ▸ hle_ax x hxY) (by
            dsimp [AY]; split_ifs
            · exact le_top
            · exact WithTop.coe_le_coe.mpr (le_max_left 0 _))
          exact ⟨wSel a haS, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a, haS⟩),
            hwSel a haS x hxY hAax0⟩
      exact (minLights_le_of_illuminatesSet hall).trans (Finset.card_image_le.trans (by simp))
    -- Pieces Pj a = {t ∈ U' | a ∈ Selj t} are measurable, collision-free, avoid U + Qj!
    let Pj (a : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) := {t ∈ U' | a ∈ Selj t}
    have hAYle_meas : ∀ a ∈ Rj, ∀ b ∈ Rj, MeasurableSet {t : EuclideanSpace ℝ (Fin d) | AYle b a t} := by
      intro a _ b _
      have heq : {t : EuclideanSpace ℝ (Fin d) | AYle b a t} =
          ⋂ k ∈ Y, {t | AY b t k ≤ AY a t k} := by ext t; simp [AYle]
      rw [heq]
      refine MeasurableSet.biInter Y.countable_toSet fun k hk => ?_
      dsimp [AY]
      by_cases hN1 : (b, k) ∈ 𝒩Y <;> by_cases hN2 : (a, k) ∈ 𝒩Y
      · simp [hN1, hN2]
      · simp [hN1, hN2]
      · simp [hN1, hN2]
      · simp only [hN1, hN2, ↓reduceIte, WithTop.coe_le_coe]
        exact (isClosed_le
          ((continuous_deficitViolation D k (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1).comp
            (continuous_id.sub continuous_const))
          ((continuous_deficitViolation D k (hD.1 k (hYX hk)).1 (hD.1 k (hYX hk)).2.1).comp
            (continuous_id.sub continuous_const))).measurableSet
    have hAYeq_meas : ∀ a ∈ Rj, ∀ b ∈ Rj, MeasurableSet {t : EuclideanSpace ℝ (Fin d) | AYeq b a t} := by
      intro a ha b hb
      have heq : {t : EuclideanSpace ℝ (Fin d) | AYeq b a t} =
          {t | AYle b a t} ∩ {t | AYle a b t} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, AYeq, AYle]
        exact ⟨fun h => ⟨fun k hk => (h k hk).le, fun k hk => (h k hk).symm.le⟩,
          fun ⟨h1, h2⟩ k hk => le_antisymm (h1 k hk) (h2 k hk)⟩
      rw [heq]; exact (hAYle_meas a ha b hb).inter (hAYle_meas b hb a ha)
    have hPj_meas : ∀ a ∈ Rj, MeasurableSet (Pj a) := by
      intro a ha
      have heq : Pj a = U' ∩ {t | a ∈ missedSet K Y Qj t} ∩
          (⋂ b ∈ Rj, {t | b ∉ missedSet K Y Qj t} ∪ {t | ¬ AYle b a t} ∪ {t | AYeq b a t}) ∩
          (⋂ b ∈ Rj.filter (fun b => ord b < ord a),
            {t | b ∉ missedSet K Y Qj t} ∪ {t | ¬ AYeq b a t}) := by
        ext t
        simp only [Pj, Selj, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨htU', haW, hmin, hord⟩
          refine ⟨⟨⟨htU', haW⟩, fun b _ => ?_⟩, fun b ⟨_, hlt⟩ => ?_⟩
          · by_cases hbW : b ∈ missedSet K Y Qj t
            · by_cases hle : AYle b a t
              · exact Or.inr (hmin b hbW hle)
              · exact Or.inl (Or.inr hle)
            · exact Or.inl (Or.inl hbW)
          · by_cases hbW : b ∈ missedSet K Y Qj t
            · right; intro heq; have := hord b hbW heq; omega
            · exact Or.inl hbW
        · rintro ⟨⟨⟨htU', haW⟩, h1⟩, h2⟩
          refine ⟨htU', haW, fun b hbW hle => ?_, fun b hbW heq => ?_⟩
          · rcases h1 b (Finset.mem_filter.mp hbW).1 with (hnotW | hnotLe) | hEq
            · exact absurd hbW hnotW
            · exact absurd hle hnotLe
            · exact hEq
          · by_contra hgt
            rcases h2 b ⟨(Finset.mem_filter.mp hbW).1, by omega⟩ with hnotW | hnotEq
            · exact hnotW hbW
            · exact hnotEq heq
      rw [heq]
      refine ((hU'_meas.inter (measurableSet_mem_missedSet_de K Y Qj a)).inter
        (MeasurableSet.biInter Rj.countable_toSet fun b hb =>
          ((measurableSet_mem_missedSet_de K Y Qj b).compl.union (hAYle_meas a ha b hb).compl).union
            (hAYeq_meas a ha b hb))).inter
        (MeasurableSet.biInter (Rj.filter _).countable_toSet fun b hb =>
          (measurableSet_mem_missedSet_de K Y Qj b).compl.union
            (hAYeq_meas a ha b (Finset.mem_filter.mp hb).1).compl)
    have hPj_disj : ∀ a ∈ Rj, ∀ b ∈ Rj, a ≠ b →
        Disjoint ((fun t => t + a) '' Pj a) ((fun t => t + b) '' Pj b) := by
      intro a haR b hbR hab
      rw [Set.disjoint_left]
      rintro y ⟨t, htP, rfl⟩ ⟨s, hsP, hts⟩
      have hclos := missedSet_collision_closure_de hK (fun z hz => hX (hYX hz))
        (Finset.mem_filter.mp htP.2).1 (Finset.mem_filter.mp hsP.2).1 hts.symm
      have haY : a ∈ Y := (Finset.mem_sdiff.mp haR).1
      have hbY : b ∈ Y := (Finset.mem_sdiff.mp hbR).1
      let w : EuclideanSpace ℝ (Fin d) := t - b
      have hw_eq : s - a = w := by
        dsimp [w]; have : t + a = s + b := hts.symm
        calc s - a = (s + b) - b - a := by abel
          _ = (t + a) - b - a := by rw [← this]
          _ = t - b := by abel
      have hw_il_a : Illuminates K w a := ⟨1, zero_lt_one, by rw [one_smul, ← hw_eq, add_sub_cancel]; exact hsP.1.1⟩
      have hw_il_b : Illuminates K w b := ⟨1, zero_lt_one, by
        have : b + (1 : ℝ) • w = t := by dsimp [w]; rw [one_smul]; abel
        rw [this]; exact htP.1.1⟩
      have hta_eq : t - a = w + (b - a) := by dsimp [w]; abel
      have hsb_eq : s - b = w - (b - a) := by
        have : s - b = (s - a) - (b - a) := by abel
        rw [this, hw_eq]
      have hDY_full : ValidDeficitFamilies K Y D :=
        ⟨fun k hk => hD.1 k (hYX hk), fun Z hZY => hD.2 Z (hZY.trans hYX)⟩
      have hpref_ab : (∃ k ∈ Y, AY a t k < AY b t k) → DeficitPreferred X D 𝒩 w a b := by
        rintro ⟨k, hkY, hlt⟩
        dsimp [AY] at hlt
        by_cases hbk : (b, k) ∈ 𝒩Y
        · by_cases hak : (a, k) ∈ 𝒩Y
          · rw [if_pos hak, if_pos hbk] at hlt; exact absurd hlt (lt_irrefl _)
          · exact ⟨k, hYX hkY, Or.inl ⟨hbk.1, fun hN => hak ⟨hN, haY, hkY⟩⟩⟩
        · by_cases hak : (a, k) ∈ 𝒩Y
          · rw [if_pos hak, if_neg hbk] at hlt; exact absurd hlt not_top_lt
          · rw [if_neg hak, if_neg hbk, WithTop.coe_lt_coe, hta_eq] at hlt
            have hpY := deficitPreferred_of_violation_lt hDY_full hkY hbk hak hw_il_a hlt
            rcases hpY with ⟨k', hk'Y, hcase⟩
            refine ⟨k', hYX hk'Y, ?_⟩
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ⟨h1.1, fun hN => h2 ⟨hN, haY, hk'Y⟩⟩
            · exact Or.inr ⟨fun hN => h1 ⟨hN, hbY, hk'Y⟩, fun hN => h2 ⟨hN, haY, hk'Y⟩, h3, h4⟩
      have hpref_ba : (∃ k ∈ Y, AY b s k < AY a s k) → DeficitPreferred X D 𝒩 w b a := by
        rintro ⟨k, hkY, hlt⟩
        dsimp [AY] at hlt
        by_cases hak : (a, k) ∈ 𝒩Y
        · by_cases hbk : (b, k) ∈ 𝒩Y
          · rw [if_pos hbk, if_pos hak] at hlt; exact absurd hlt (lt_irrefl _)
          · exact ⟨k, hYX hkY, Or.inl ⟨hak.1, fun hN => hbk ⟨hN, hbY, hkY⟩⟩⟩
        · by_cases hbk : (b, k) ∈ 𝒩Y
          · rw [if_pos hbk, if_neg hak] at hlt; exact absurd hlt not_top_lt
          · rw [if_neg hbk, if_neg hak, WithTop.coe_lt_coe, hw_eq] at hlt
            have hsb' : s - b = w + (a - b) := by rw [hsb_eq]; abel
            rw [hsb'] at hlt
            have hpY := deficitPreferred_of_violation_lt hDY_full hkY hak hbk hw_il_b hlt
            rcases hpY with ⟨k', hk'Y, hcase⟩
            refine ⟨k', hYX hk'Y, ?_⟩
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ⟨h1.1, fun hN => h2 ⟨hN, hbY, hk'Y⟩⟩
            · exact Or.inr ⟨fun hN => h1 ⟨hN, haY, hk'Y⟩, fun hN => h2 ⟨hN, hbY, hk'Y⟩, h3, h4⟩
      by_cases htie_t : AYeq a b t
      · have hle_s : AYle a b s := by
          intro k hkY; by_contra hlt_s; push Not at hlt_s
          have heqk := htie_t k hkY; dsimp [AY] at hlt_s heqk
          by_cases hak : (a, k) ∈ 𝒩Y <;> by_cases hbk : (b, k) ∈ 𝒩Y
          · rw [if_pos hbk, if_pos hak] at hlt_s; exact lt_irrefl _ hlt_s
          · rw [if_pos hak, if_neg hbk] at heqk; exact WithTop.top_ne_coe heqk
          · rw [if_pos hbk, if_neg hak] at hlt_s; exact not_top_lt hlt_s
          · rw [if_neg hbk, if_neg hak, WithTop.coe_lt_coe, hw_eq, hsb_eq] at hlt_s
            rw [if_neg hak, if_neg hbk, WithTop.coe_inj, hta_eq] at heqk
            have hmid := deficitViolation_midpoint_strict D k (hD.1 k (hYX hkY)).1 (hD.1 k (hYX hkY)).2.1
              w (a - b) (by
                have hsub : w + (a - b) = w - (b - a) := by abel
                rwa [hsub])
            have : w - (a - b) = w + (b - a) := by abel
            rw [this] at hmid; linarith
        have htie_s := (Finset.mem_filter.mp hsP.2).2.1 a hclos.1 hle_s
        have hord1 := (Finset.mem_filter.mp htP.2).2.2 b hclos.2 (fun k hk => (htie_t k hk).symm)
        have hord2 := (Finset.mem_filter.mp hsP.2).2.2 a hclos.1 htie_s
        exact hab (hord_inj a haR b hbR (le_antisymm hord1 hord2))
      · by_cases htie_s : AYeq b a s
        · have hle_t : AYle b a t := by
            intro k hkY; by_contra hlt_t; push Not at hlt_t
            have heqk := htie_s k hkY; dsimp [AY] at hlt_t heqk
            by_cases hak : (a, k) ∈ 𝒩Y <;> by_cases hbk : (b, k) ∈ 𝒩Y
            · rw [if_pos hak, if_pos hbk] at hlt_t; exact lt_irrefl _ hlt_t
            · rw [if_pos hak, if_neg hbk] at hlt_t; exact not_top_lt hlt_t
            · rw [if_pos hbk, if_neg hak] at heqk; exact WithTop.top_ne_coe heqk
            · rw [if_neg hak, if_neg hbk, WithTop.coe_lt_coe, hta_eq] at hlt_t
              rw [if_neg hbk, if_neg hak, WithTop.coe_inj, hsb_eq, hw_eq] at heqk
              have hmid := deficitViolation_midpoint_strict D k (hD.1 k (hYX hkY)).1 (hD.1 k (hYX hkY)).2.1
                w (b - a) hlt_t
              linarith
          have heq_t := (Finset.mem_filter.mp htP.2).2.1 b hclos.2 hle_t
          exact htie_t fun k hk => (heq_t k hk).symm
        · have hlt1 : ∃ k ∈ Y, AY a t k < AY b t k := by
            by_contra hno; push Not at hno
            exact htie_t fun k hk => ((Finset.mem_filter.mp htP.2).2.1 b hclos.2 hno k hk).symm
          have hlt2 : ∃ k ∈ Y, AY b s k < AY a s k := by
            by_contra hno; push Not at hno
            exact htie_s fun k hk => ((Finset.mem_filter.mp hsP.2).2.1 a hclos.1 hno k hk).symm
          exact hpref a (hYX haY) b (hYX hbY) hab w hw_il_a hw_il_b ⟨hpref_ab hlt1, hpref_ba hlt2⟩
    have hPj_avoid : ∀ a ∈ Rj, Disjoint ((fun t => t + a) '' Pj a)
        (⋃ q ∈ Qj, (fun p => p + q) '' interior K) := by
      intro a _; rw [Set.disjoint_left]; rintro y ⟨t, htP, rfl⟩ hyQ
      exact missedSet_avoids_UQ_de (Finset.mem_filter.mp htP.2).1 hyQ
    -- Final strict volume accounting!
    have hY_mpos : 1 ≤ minLights K Y := by
      have hlt := hYmin ∅ (Finset.empty_ssubset.mpr ⟨i, hiY⟩)
      rw [minLights_empty] at hlt; omega
    have hOU'_vol : volume (O ∩ U') = volume O := by
      have heq : O ∩ U' = O \ ZY := by
        ext t; simp only [Set.mem_inter_iff, U', Set.mem_diff]
        exact ⟨fun ⟨hO, _, hZ⟩ => ⟨hO, hZ⟩, fun ⟨hO, hZ⟩ => ⟨hO, hO.1.1.1, hZ⟩⟩
      rw [heq, measure_diff_null hZY_null]
    have hsum_P : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) * volume K + volume O ≤ ∑ a ∈ Rj, volume (Pj a) := by
      have hlint_sum : ∀ (s : Finset (EuclideanSpace ℝ (Fin d)))
          (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
          (∀ k ∈ s, Measurable (f k)) →
          ∫⁻ t, (∑ k ∈ s, f k t) ∂volume = ∑ k ∈ s, ∫⁻ t, f k t ∂volume := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
            ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
      let indP (a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        Set.indicator (Pj a) fun _ => (1 : ℝ≥0∞)
      have hsum_eq : ∑ a ∈ Rj, volume (Pj a) = ∫⁻ t, (∑ a ∈ Rj, indP a t) ∂volume := by
        rw [hlint_sum Rj indP fun a ha => Measurable.indicator measurable_const (hPj_meas a ha)]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp [indP]; rw [lintegral_indicator (hPj_meas a ha), lintegral_one, Measure.restrict_apply_univ]
      rw [hsum_eq]
      let fLow : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        Set.indicator U' (fun _ => ((minLights K Y - 1 : ℕ) : ℝ≥0∞)) +
        Set.indicator (O ∩ U') (fun _ => (1 : ℝ≥0∞))
      have hLHS_eq : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) * volume K + volume O = ∫⁻ t, fLow t ∂volume := by
        dsimp [fLow]
        rw [lintegral_add_left (Measurable.indicator measurable_const hU'_meas),
          lintegral_indicator hU'_meas, lintegral_const, Measure.restrict_apply_univ, hU'_vol,
          lintegral_indicator (hO_open.measurableSet.inter hU'_meas), lintegral_one,
          Measure.restrict_apply_univ, hOU'_vol]
      rw [hLHS_eq]
      refine lintegral_mono fun t => ?_
      dsimp [fLow]
      by_cases htU' : t ∈ U'
      · have hcard_eq : (∑ a ∈ Rj, indP a t) = ((Selj t).card : ℝ≥0∞) := by
          have h1 : ∀ a ∈ Rj, indP a t = if a ∈ Selj t then (1 : ℝ≥0∞) else 0 := fun a _ => by
            dsimp [indP]; rw [Set.indicator_apply]; simp [Pj, htU']
          have hsubS : Selj t ⊆ Rj := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsubS, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_eq, Set.indicator_of_mem htU']
        by_cases htO : t ∈ O ∩ U'
        · rw [Set.indicator_of_mem htO]
          have hle := hcov_O t htO
          have h1 : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) + 1 = (minLights K Y : ℝ≥0∞) := by
            norm_cast; exact Nat.sub_add_cancel hY_mpos
          rw [h1]; exact Nat.cast_le.mpr hle
        · rw [Set.indicator_of_notMem htO, add_zero]
          exact Nat.cast_le.mpr (hcov_all t htU')
      · have htnotOU : t ∉ O ∩ U' := fun h => htU' h.2
        rw [Set.indicator_of_notMem htU', Set.indicator_of_notMem htnotOU, add_zero]; exact zero_le
    have hvol_le := (add_le_add (le_refl _) hsum_P).trans
      (volume_add_pieces_le_de hK hQj_sub Finset.sdiff_subset Pj hPj_meas
        (fun _ _ _ h => h.1.1) hPj_disj hPj_avoid)
    have hQj_vol : volume (translateUnion K Qj) = volume K := by simp [translateUnion, Qj, image_add_right]
    rw [hQj_vol] at hvol_le
    have hfinY : volume (translateUnion K Y) ≠ ⊤ :=
      ne_of_lt (Y.isCompact_biUnion fun x _ => hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
    have hfinO : volume O ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h => interior_subset h.1.1.1) hK.volume_lt_top)
    have hfin_lhs : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) * volume K + volume O ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.volume_ne_top, hfinO⟩
    have hreal : (volume K).toReal + (((minLights K Y - 1 : ℕ) : ℝ) * (volume K).toReal + (volume O).toReal) ≤
        (volume (translateUnion K Y)).toReal := by
      have h1 := ENNReal.toReal_mono hfinY hvol_le
      rwa [ENNReal.toReal_add hK.volume_ne_top hfin_lhs,
        ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.volume_ne_top) hfinO,
        ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    have hO_pos : 0 < (volume O).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hO_open.measure_pos volume hO_ne)) hfinO
    rw [Nat.cast_sub hY_mpos, Nat.cast_one] at hreal
    unfold volumeRatio; rw [lt_div_iff₀ hK.volume_toReal_pos]; linarith

/-- Proof of Theorem 1.7 + Eq. (1.4) under `OrderCond1`. -/
theorem theorem_1_7_cond1_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (hℱ : IsSufficientFamily K (X \ Q) ℱ)
    (hord1 : OrderCond1 K (X \ Q) ℱ) :
    volumeRatio K Q + max 0 ((minLights K X : ℝ) - (Q.card : ℝ)) ≤ volumeRatio K X ∧
      (Q = ∅ → X.Nonempty →
        ((minLights K X : ℝ) = volumeRatio K X ↔
          PairwiseAntipodal K (hullVertices X) ∧
            translateUnion K (hullVertices X) = translateUnion K X)) := by
  by_cases hRempty : X \ Q = ∅
  · have hQX : Q = X := Finset.Subset.antisymm hQ (Finset.sdiff_eq_empty_iff_subset.mp hRempty)
    subst hQX
    have hle : minLights K Q ≤ Q.card := minLights_le_card hK Q
    have hmax : max (0 : ℝ) ((minLights K Q : ℝ) - (Q.card : ℝ)) = 0 := by
      apply max_eq_left
      have : (minLights K Q : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hle
      linarith
    refine ⟨by rw [hmax, add_zero], fun hQ0 hXne => ?_⟩
    subst hQ0; exact absurd rfl (Finset.ne_empty_iff_nonempty.mpr hXne)
  · have hRne : (X \ Q).Nonempty := Finset.ne_empty_iff_nonempty.mp hRempty
    -- Riesz vector u_f for any linear map ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ
    let riesz (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ⟨ℓ, ℓ.continuous_of_finiteDimensional⟩
    have hriesz : ∀ (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)),
        inner ℝ (riesz ℓ) v = ℓ v := fun ℓ v => by
      dsimp [riesz]
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ⟨ℓ, ℓ.continuous_of_finiteDimensional⟩) v = ℓ v
      rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    have hriesz_ne0 : ∀ (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ), ℓ ≠ 0 → riesz ℓ ≠ 0 := by
      intro ℓ hne h0; apply hne; ext v; rw [← hriesz ℓ v, h0, inner_zero_left]; rfl
    let Sk (k : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
      {u | ∃ f ∈ ℱ, f k = 0 ∧ u = (‖riesz f.linear‖⁻¹) • riesz f.linear}
    let D (k : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) := closure (Sk k)
    have hD_valid : ValidDeficitFamilies K (X \ Q) D := by
      refine ⟨fun k hk => ?_, fun Y hYR ⟨v, hv⟩ => ?_⟩
      · -- Sk k is nonempty (otherwise 0 illuminates k ∈ frontier K!)
        have hSk_ne : (Sk k).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hil0 : Illuminates K 0 k := hℱ.2 0 k hk fun f hf hfk => by
            exfalso
            have : (‖riesz f.linear‖⁻¹) • riesz f.linear ∈ Sk k := ⟨f, hf, hfk, rfl⟩
            rw [hempty] at this; exact this
          rcases hil0 with ⟨_, _, hint⟩
          simp only [smul_zero, add_zero] at hint
          exact (hK.frontier_eq_diff ▸ hX (Finset.mem_sdiff.mp hk).1).2 hint
        have hSk_sphere : Sk k ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rintro u ⟨f, hf, _, rfl⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
          have hne := hriesz_ne0 f.linear (hℱ.1 f hf).1.1
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
        have hDk_sub_sphere : D k ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          Metric.isClosed_sphere.closure_subset_iff.mpr hSk_sphere
        have hDk_comp : IsCompact (D k) :=
          (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset isClosed_closure hDk_sub_sphere
        refine ⟨hSk_ne.mono subset_closure, hDk_comp, fun u hu => ?_⟩
        have hu_norm : ‖u‖ = 1 := by
          have := hDk_sub_sphere hu; rwa [Metric.mem_sphere, dist_zero_right] at this
        have hu_ne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
        have hlin_ne : (slackOfInwardNormal k u).linear ≠ 0 := by
          intro h0
          have := congrArg (fun L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ => L u) h0
          dsimp [slackOfInwardNormal] at this
          have hpos : 0 < inner ℝ u u := real_inner_self_pos.mpr hu_ne
          linarith
        have hnn : ∀ z ∈ K, 0 ≤ slackOfInwardNormal k u z := by
          intro z hz
          dsimp [slackOfInwardNormal]
          have hSk_nn : Sk k ⊆ {w | 0 ≤ inner ℝ w (z - k)} := by
            rintro w ⟨f, hf, hfk, rfl⟩
            change 0 ≤ inner ℝ ((‖riesz f.linear‖⁻¹) • riesz f.linear) (z - k)
            rw [inner_smul_left, RCLike.conj_to_real, hriesz]
            have h1 := f.map_vadd k (z - k)
            simp only [vadd_eq_add, sub_add_cancel, hfk, add_zero] at h1
            rw [← h1]
            exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((hℱ.1 f hf).1.2.1 z hz)
          have hcl : IsClosed {w : EuclideanSpace ℝ (Fin d) | 0 ≤ inner ℝ w (z - k)} :=
            isClosed_le continuous_const (continuous_id.inner continuous_const)
          exact (hcl.closure_subset_iff.mpr hSk_nn) hu
        exact ⟨hlin_ne, hnn, k, hK.frontier_subset (hX (Finset.mem_sdiff.mp hk).1), by simp [slackOfInwardNormal]⟩
      · refine ⟨v, fun k hkY => ?_⟩
        apply hℱ.2 v k (hYR hkY)
        intro f hf hfk
        have hmem : (‖riesz f.linear‖⁻¹) • riesz f.linear ∈ D k :=
          subset_closure ⟨f, hf, hfk, rfl⟩
        have hpos := hv k hkY _ hmem
        rw [inner_smul_left, RCLike.conj_to_real, hriesz] at hpos
        have hnorm_pos : 0 < ‖riesz f.linear‖ := norm_pos_iff.mpr (hriesz_ne0 f.linear (hℱ.1 f hf).1.1)
        exact pos_of_mul_pos_right hpos (inv_nonneg.mpr (le_of_lt hnorm_pos))
    -- Check no opposite preferences with 𝒩 = ∅ using OrderCond1 and continuity on closure (Sk k)!
    have hpref : ∀ i ∈ X \ Q, ∀ j ∈ X \ Q, i ≠ j →
        ∀ v, Illuminates K v i → Illuminates K v j →
          ¬ (DeficitPreferred (X \ Q) D ∅ v i j ∧ DeficitPreferred (X \ Q) D ∅ v j i) := by
      intro i hi j hj hij v hvi hvj ⟨hp1, hp2⟩
      have hex_f : ∀ a b, DeficitPreferred (X \ Q) D ∅ v a b →
          ∃ f ∈ ℱ, 0 < f a ∧ f a < f b ∧ f.linear v < 0 := by
        intro a b ⟨k, hkR, hcase⟩
        rcases hcase with ⟨hN, _⟩ | ⟨_, _, hpos, hmax⟩
        · exact absurd hN (Set.notMem_empty _)
        · obtain ⟨⟨u, huD, hu_eq⟩, _⟩ :=
            sSup_neg_inner_attained (hD_valid.1 k hkR).1 (hD_valid.1 k hkR).2.1 v
          have humax : -inner ℝ u v = deficitViolation D k v := by
            unfold deficitViolation at hpos ⊢
            rw [← hu_eq] at hpos ⊢
            exact (max_eq_right (le_of_lt (by
              by_contra hle; push Not at hle; rw [max_eq_left hle] at hpos; exact lt_irrefl 0 hpos))).symm
          obtain ⟨hpos_ak, hlt_ab⟩ := hmax u huD humax
          have hneg_v : inner ℝ u v < 0 := by linarith
          let Uopen : Set (EuclideanSpace ℝ (Fin d)) :=
            {w | 0 < inner ℝ w (a - k)} ∩ {w | inner ℝ w (a - k) < inner ℝ w (b - k)} ∩
            {w | inner ℝ w v < 0}
          have hU_open : IsOpen Uopen :=
            ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
              (isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))).inter
              (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
          obtain ⟨u', ⟨⟨h1, h2⟩, h3⟩, ⟨f, hfℱ, hfk, rfl⟩⟩ :=
            mem_closure_iff.mp huD Uopen hU_open ⟨⟨hpos_ak, hlt_ab⟩, hneg_v⟩
          have hnorm_pos : 0 < ‖riesz f.linear‖ :=
            norm_pos_iff.mpr (hriesz_ne0 f.linear (hℱ.1 f hfℱ).1.1)
          have hf_sub : ∀ z : EuclideanSpace ℝ (Fin d), f.linear (z - k) = f z := fun z => by
            have h := f.map_vadd k (z - k); simp only [vadd_eq_add, sub_add_cancel, hfk, add_zero] at h
            exact h.symm
          change 0 < inner ℝ ((‖riesz f.linear‖⁻¹) • riesz f.linear) (a - k) at h1
          change inner ℝ ((‖riesz f.linear‖⁻¹) • riesz f.linear) (a - k) <
            inner ℝ ((‖riesz f.linear‖⁻¹) • riesz f.linear) (b - k) at h2
          change inner ℝ ((‖riesz f.linear‖⁻¹) • riesz f.linear) v < 0 at h3
          simp_rw [inner_smul_left, RCLike.conj_to_real, hriesz, hf_sub] at h1 h2
          rw [inner_smul_left, RCLike.conj_to_real, hriesz] at h3
          have hfa_pos : 0 < f a := pos_of_mul_pos_right h1 (inv_nonneg.mpr (le_of_lt hnorm_pos))
          have hfa_lt : f a < f b := lt_of_mul_lt_mul_left h2 (inv_nonneg.mpr (le_of_lt hnorm_pos))
          have hfv_neg : f.linear v < 0 := by
            have hinv : 0 < ‖riesz f.linear‖⁻¹ := inv_pos.mpr hnorm_pos
            nlinarith
          exact ⟨f, hfℱ, hfa_pos, hfa_lt, hfv_neg⟩
      obtain ⟨f₁, hf₁, hf₁i, hf₁lt, hf₁v⟩ := hex_f i j hp1
      obtain ⟨f₂, hf₂, hf₂j, hf₂lt, hf₂v⟩ := hex_f j i hp2
      exact hord1 i hi j hj ⟨hij, v, hvi, hvj⟩ v hvi hvj f₁ hf₁ f₂ hf₂
        hf₁i (lt_trans hf₁i hf₁lt) hf₁v (lt_trans hf₂j hf₂lt) hf₂j hf₂v ⟨hf₁lt, hf₂lt⟩
    have h61 := theorem_6_1_proof hd K hK X Q hX hQ hRne D hD_valid ∅ (fun _ h => absurd h (Set.notMem_empty _)) hpref
    exact ⟨h61.1, fun hQ0 _ => h61.2 hQ0⟩

end HadwigerThreeClasses
