-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Defs
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Shared Convex Body, Illumination, Compatibility, and Measure Preliminaries

Provides the common geometric and measure-theoretic facts from Sections 1 and 2.1:
- Basic properties of `IsConvexBody` (closedness, positive finite volume, null boundary),
- Step shortening, openness of illumination, convex combinations, `minLights` characterization,
- Compatibility ↔ intersecting open translates ↔ non-antipodality (Section 2.1),
- Volume ratio `V(X) ≤ 2^d`, antipodal sets `V(X) = #X`, `V_μ(X) = #X`,
- Normalized volume `normalizedVolume K` and `measureUnionMass (normalizedVolume K) X = volumeRatio K X`.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped ENNReal Pointwise

section ConvexBodyBasics

variable {d : ℕ}

theorem IsConvexBody.isClosed {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    IsClosed K :=
  hK.2.1.isClosed

theorem IsConvexBody.nonempty {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    K.Nonempty :=
  hK.2.2.mono interior_subset

theorem IsConvexBody.closure_interior_eq {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    closure (interior K) = K := by
  rw [hK.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2, hK.isClosed.closure_eq]

theorem IsConvexBody.frontier_eq_diff {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    frontier K = K \ interior K :=
  hK.isClosed.frontier_eq

theorem IsConvexBody.frontier_subset {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    frontier K ⊆ K := by
  rw [hK.frontier_eq_diff]
  exact sdiff_subset

theorem IsConvexBody.volume_pos {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2) (measure_mono interior_subset)

theorem IsConvexBody.volume_lt_top {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    volume K < ⊤ :=
  hK.2.1.measure_lt_top

theorem IsConvexBody.volume_ne_zero {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    volume K ≠ 0 :=
  ne_of_gt hK.volume_pos

theorem IsConvexBody.volume_ne_top {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    volume K ≠ ⊤ :=
  ne_of_lt hK.volume_lt_top

theorem IsConvexBody.volume_toReal_pos {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    0 < (volume K).toReal :=
  ENNReal.toReal_pos hK.volume_ne_zero hK.volume_ne_top

theorem IsConvexBody.volume_frontier_eq_zero {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    volume (frontier K) = 0 :=
  hK.1.addHaar_frontier volume

theorem IsConvexBody.volume_interior_eq {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    volume (interior K) = volume K := by
  have hdiff : K = interior K ∪ frontier K := by
    rw [hK.frontier_eq_diff, union_sdiff_cancel interior_subset]
  have hdisj : Disjoint (interior K) (frontier K) := by
    rw [hK.frontier_eq_diff]
    exact disjoint_sdiff_self_right
  calc
    volume (interior K) = volume (interior K) + volume (frontier K) := by
      rw [hK.volume_frontier_eq_zero, add_zero]
    _ = volume (interior K ∪ frontier K) :=
      (measure_union hdisj isClosed_frontier.measurableSet).symm
    _ = volume K := by rw [← hdiff]

theorem isConvexBody_of_isPolytope {K : Set (EuclideanSpace ℝ (Fin d))}
    (hPoly : IsPolytope K) (hInt : (interior K).Nonempty) :
    IsConvexBody K := by
  rcases hPoly with ⟨S, rfl⟩
  exact ⟨convex_convexHull ℝ _, S.finite_toSet.isCompact_convexHull (𝕜 := ℝ), hInt⟩

theorem IsConvexBody.extremePoints_subset_frontier {K : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hK : IsConvexBody K) :
    Set.extremePoints ℝ K ⊆ frontier K := by
  intro x hx
  rw [hK.frontier_eq_diff]
  refine ⟨hx.1, fun hxint => ?_⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
    simp [e0] at h1
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  have h1 : x + (r / 2) • e0 ∈ K := interior_subset <| by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖e0‖ = 1 := by simp [e0]
    rw [this, mul_one]; linarith
  have h2 : x - (r / 2) • e0 ∈ K := interior_subset <| by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have : ‖e0‖ = 1 := by simp [e0]
    rw [this, mul_one]; linarith
  have hopen : x ∈ openSegment ℝ (x + (r / 2) • e0) (x - (r / 2) • e0) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := hx.2 h1 h2 hopen
  have : (r / 2) • e0 = 0 := by
    have : x + (r / 2) • e0 - x = 0 := by rw [heq, sub_self]
    simpa using this
  rcases smul_eq_zero.mp this with hr0 | he0'
  · linarith
  · exact he0 he0'

end ConvexBodyBasics

section IlluminationBasics

variable {d : ℕ}

theorem illuminates_mono {K : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ K)
    {x v : EuclideanSpace ℝ (Fin d)} {s t : ℝ}
    (hx : x ∈ K) (hs : 0 < s) (hv : x + s • v ∈ interior K)
    (ht0 : 0 < t) (hts : t ≤ s) :
    x + t • v ∈ interior K := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact hv
  · have hmem : x + t • v ∈ openSegment ℝ (x + s • v) x := by
      refine ⟨t / s, 1 - t / s, div_pos ht0 hs, sub_pos.mpr ((div_lt_one hs).mpr hlt),
        by ring, ?_⟩
      rw [smul_add, smul_smul, div_mul_cancel₀ t (ne_of_gt hs)]
      module
    exact hconv.openSegment_interior_closure_subset_interior hv (subset_closure hx) hmem

theorem illuminates_of_mem_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    {x t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ interior K) :
    Illuminates K (t - x) x :=
  ⟨1, zero_lt_one, by simpa using ht⟩

theorem isOpen_illuminates {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) :
    IsOpen {v : EuclideanSpace ℝ (Fin d) | Illuminates K v x} := by
  have heq : {v : EuclideanSpace ℝ (Fin d) | Illuminates K v x} =
      ⋃ s : {s : ℝ // 0 < s}, (fun v => x + s.1 • v) ⁻¹' interior K := by
    ext v
    simp [Illuminates]
  rw [heq]
  exact isOpen_iUnion fun s =>
    isOpen_interior.preimage (by fun_prop)

theorem illuminates_convexComb {K : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ K)
    {ι : Type*} {I : Finset ι} {w : ι → ℝ} {z : ι → EuclideanSpace ℝ (Fin d)}
    (hw0 : ∀ i ∈ I, 0 ≤ w i) (hw1 : ∑ i ∈ I, w i = 1) (hz : ∀ i ∈ I, z i ∈ K)
    {i₀ : ι} (hi₀ : i₀ ∈ I) (hwi₀ : 0 < w i₀) {v : EuclideanSpace ℝ (Fin d)}
    (hvil : Illuminates K v (z i₀)) :
    Illuminates K v (∑ i ∈ I, w i • z i) := by
  classical
  rcases hvil with ⟨s, hspos, hsint⟩
  refine ⟨w i₀ * s, mul_pos hwi₀ hspos, ?_⟩
  have hsum : (∑ i ∈ I, w i • z i) + (w i₀ * s) • v =
      w i₀ • (z i₀ + s • v) + ∑ i ∈ I.erase i₀, w i • z i := by
    rw [← Finset.add_sum_erase I (fun i => w i • z i) hi₀, smul_add, smul_smul]
    abel
  rw [hsum]
  by_cases hrem : ∑ i ∈ I.erase i₀, w i = 0
  · have hwi₀1 : w i₀ = 1 := by
      have := Finset.add_sum_erase I w hi₀
      linarith
    have hzero : ∑ i ∈ I.erase i₀, w i • z i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hwi0 : w i = 0 := by
        have hle := Finset.single_le_sum (fun j hj => hw0 j (Finset.mem_of_mem_erase hj)) hi
        linarith [hw0 i (Finset.mem_of_mem_erase hi)]
      simp [hwi0]
    rw [hwi₀1, one_smul, hzero, add_zero]
    exact hsint
  · have hrem_pos : 0 < ∑ i ∈ I.erase i₀, w i := by
      have hnn : 0 ≤ ∑ i ∈ I.erase i₀, w i :=
        Finset.sum_nonneg fun j hj => hw0 j (Finset.mem_of_mem_erase hj)
      exact lt_of_le_of_ne hnn (Ne.symm hrem)
    set W := ∑ i ∈ I.erase i₀, w i
    set y := ∑ i ∈ I.erase i₀, (w i / W) • z i
    have hyK : y ∈ K := by
      apply hconv.sum_mem
      · intro i hi; exact div_nonneg (hw0 i (Finset.mem_of_mem_erase hi)) (le_of_lt hrem_pos)
      · rw [← Finset.sum_div, div_self (ne_of_gt hrem_pos)]
      · intro i hi; exact hz i (Finset.mem_of_mem_erase hi)
    have hW_eq : w i₀ + W = 1 := by
      rw [← hw1]; exact Finset.add_sum_erase I w hi₀
    have hcomb : w i₀ • (z i₀ + s • v) + ∑ i ∈ I.erase i₀, w i • z i =
        w i₀ • (z i₀ + s • v) + W • y := by
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hrem_pos)]
    rw [hcomb]
    have hopen : w i₀ • (z i₀ + s • v) + W • y ∈ openSegment ℝ (z i₀ + s • v) y :=
      ⟨w i₀, W, hwi₀, hrem_pos, hW_eq, rfl⟩
    exact hconv.openSegment_interior_closure_subset_interior hsint (subset_closure hyK) hopen

theorem minLights_empty (K : Set (EuclideanSpace ℝ (Fin d))) :
    minLights K ∅ = 0 := by
  unfold minLights
  apply le_antisymm
  · exact Nat.sInf_le ⟨∅, rfl, fun x hx => by simp at hx⟩
  · exact Nat.zero_le _

theorem minLights_le_of_illuminatesSet {K : Set (EuclideanSpace ℝ (Fin d))}
    {X V : Finset (EuclideanSpace ℝ (Fin d))}
    (hV : IlluminatesSet K V (X : Set _)) :
    minLights K X ≤ V.card :=
  Nat.sInf_le ⟨V, rfl, hV⟩

theorem exists_finset_illuminates_finset {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
      V.card ≤ X.card ∧ IlluminatesSet K V (X : Set _) := by
  classical
  obtain ⟨p, hp⟩ := hK.2.2
  refine ⟨X.image (fun x => p - x), Finset.card_image_le, fun x hx => ?_⟩
  exact ⟨p - x, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx),
    illuminates_of_mem_interior hp⟩

theorem minLights_le_card {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    minLights K X ≤ X.card := by
  obtain ⟨V, hcard, hV⟩ := exists_finset_illuminates_finset hK X
  exact le_trans (minLights_le_of_illuminatesSet hV) hcard

theorem exists_finset_minLights {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
      V.card = minLights K X ∧ IlluminatesSet K V (X : Set _) := by
  obtain ⟨V₀, _, hV₀⟩ := exists_finset_illuminates_finset hK X
  exact Nat.sInf_mem (s := {n : ℕ | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
    V.card = n ∧ IlluminatesSet K V (X : Set _)}) ⟨V₀.card, V₀, rfl, hV₀⟩

theorem minLights_mono {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {Y X : Finset (EuclideanSpace ℝ (Fin d))} (hYX : Y ⊆ X) :
    minLights K Y ≤ minLights K X := by
  obtain ⟨V, hcard, hV⟩ := exists_finset_minLights hK X
  rw [← hcard]
  exact minLights_le_of_illuminatesSet fun x hx => hV x (hYX hx)

end IlluminationBasics

section CompatibilityAndAntipodality

variable {d : ℕ}

theorem compatible_symm {K : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (h : Compatible K x y) :
    Compatible K y x :=
  ⟨h.1.symm, let ⟨v, hvx, hvy⟩ := h.2; ⟨v, hvy, hvx⟩⟩

theorem antipodal_symm {K : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (h : Antipodal K x y) :
    Antipodal K y x := by
  rcases h with ⟨hx, hy, ℓ, hbound, hlt⟩
  refine ⟨hy, hx, -ℓ, fun z hz => ?_, ?_⟩
  · have := hbound z hz; simp; constructor <;> linarith
  · simp; linarith

theorem antipodal_ne {K : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (h : Antipodal K x y) :
    x ≠ y := by
  rcases h with ⟨_, _, ℓ, _, hlt⟩
  intro hxy; subst hxy; linarith

/-- Section 2.1: Two distinct points `x, y ∈ K` are compatible iff `(U + x) ∩ (U + y)` is nonempty. -/
theorem compatible_iff_inter_interior_nonempty {K : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ K) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K)
    (hne : x ≠ y) :
    Compatible K x y ↔
      ((fun p => p + x) '' interior K ∩ (fun p => p + y) '' interior K).Nonempty := by
  constructor
  · rintro ⟨_, v, ⟨s₁, hs₁, hv₁⟩, ⟨s₂, hs₂, hv₂⟩⟩
    set s := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have h1 : x + s • v ∈ interior K :=
      illuminates_mono hconv hx hs₁ hv₁ hs (min_le_left _ _)
    have h2 : y + s • v ∈ interior K :=
      illuminates_mono hconv hy hs₂ hv₂ hs (min_le_right _ _)
    refine ⟨x + y + s • v, ⟨y + s • v, h2, by abel⟩, ⟨x + s • v, h1, by abel⟩⟩
  · rintro ⟨p, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hp2⟩⟩
    refine ⟨hne, u₁ - y, ⟨1, zero_lt_one, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
    · have : x + (1 : ℝ) • (u₁ - y) = u₂ := by
        rw [one_smul]
        have hEq : u₁ + x = u₂ + y := hp2.symm
        calc x + (u₁ - y) = (u₁ + x) - y := by abel
          _ = (u₂ + y) - y := by rw [hEq]
          _ = u₂ := by abel
      rwa [this]
    · simpa using hu₁

/-- A nonconstant linear functional achieves values strictly between its minimum and maximum
on `interior K`. -/
theorem linear_lt_of_mem_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} {u y : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ interior K) (hmax : ∀ z ∈ K, ℓ z ≤ ℓ y) (hne : ℓ ≠ 0) :
    ℓ u < ℓ y := by
  have hle : ℓ u ≤ ℓ y := hmax u (interior_subset hu)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hex : ∃ w, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  let w' := if 0 < ℓ w then w else -w
  have hw' : 0 < ℓ w' := by
    dsimp [w']
    split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have hw'_ne : w' ≠ 0 := fun h0 => by rw [h0, map_zero] at hw'; exact lt_irrefl 0 hw'
  have hnorm_pos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
  have hmem : u + (r / (2 * ‖w'‖)) • w' ∈ K := interior_subset <| by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have : r / (2 * ‖w'‖) * ‖w'‖ = r / 2 := by field_simp
    rw [this]; linarith
  have hle' := hmax _ hmem
  rw [map_add, map_smul, smul_eq_mul, heq] at hle'
  have hpos : 0 < r / (2 * ‖w'‖) * ℓ w' := mul_pos (by positivity) hw'
  linarith

/-- Section 2.1: Two points `x, y ∈ K` are antipodal iff their open translates `U + x` and `U + y`
are disjoint. -/
theorem antipodal_iff_disjoint_interior_translates {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) :
    Antipodal K x y ↔
      Disjoint ((fun p => p + x) '' interior K) ((fun p => p + y) '' interior K) := by
  constructor
  · rintro ⟨_, _, ℓ, hbound, hlt⟩
    rw [Set.disjoint_left]
    rintro p ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hp⟩
    have hℓ_ne : ℓ ≠ 0 := fun h0 => by rw [h0] at hlt; simp at hlt
    have h1 : ℓ u₁ < ℓ y := linear_lt_of_mem_interior hu₁ (fun z hz => (hbound z hz).2) hℓ_ne
    have h2 : ℓ x < ℓ u₂ := by
      have := linear_lt_of_mem_interior (ℓ := -ℓ) hu₂ (fun z hz => by
        simp; exact (hbound z hz).1) (neg_ne_zero.mpr hℓ_ne)
      simp at this; exact this
    have hsum : ℓ u₁ + ℓ x = ℓ u₂ + ℓ y := by
      have := congrArg ℓ hp
      simpa [map_add] using this.symm
    linarith
  · intro hdisj
    have hopen1 : IsOpen ((fun p => p + x) '' interior K) :=
      (Homeomorph.addRight x).isOpenMap _ isOpen_interior
    have hopen2 : IsOpen ((fun p => p + y) '' interior K) :=
      (Homeomorph.addRight y).isOpenMap _ isOpen_interior
    have hconv1 : Convex ℝ ((fun p => p + x) '' interior K) := by
      simpa [add_comm] using hK.1.interior.translate x
    have hconv2 : Convex ℝ ((fun p => p + y) '' interior K) := by
      simpa [add_comm] using hK.1.interior.translate y
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open_open hconv1 hopen1 hconv2 hopen2 hdisj
    -- f(z + x) < u < f(z' + y) for all z, z' ∈ interior K; by continuity & closure(U)=K,
    -- f(z + x) ≤ u ≤ f(z' + y) for all z, z' ∈ K.
    have hf1_cl : ∀ z ∈ K, f (z + x) ≤ u := by
      intro z hz
      rw [← hK.closure_interior_eq] at hz
      have hsub : interior K ⊆ (fun w => f (w + x)) ⁻¹' Set.Iic u := fun w hw =>
        le_of_lt (hf1 _ ⟨w, hw, rfl⟩)
      have hcl : IsClosed ((fun w => f (w + x)) ⁻¹' Set.Iic u) :=
        isClosed_Iic.preimage (f.continuous.comp (continuous_id.add continuous_const))
      exact (hcl.closure_subset_iff.mpr hsub) hz
    have hf2_cl : ∀ z ∈ K, u ≤ f (z + y) := by
      intro z hz
      rw [← hK.closure_interior_eq] at hz
      have hsub : interior K ⊆ (fun w => f (w + y)) ⁻¹' Set.Ici u := fun w hw =>
        le_of_lt (hf2 _ ⟨w, hw, rfl⟩)
      have hcl : IsClosed ((fun w => f (w + y)) ⁻¹' Set.Ici u) :=
        isClosed_Ici.preimage (f.continuous.comp (continuous_id.add continuous_const))
      exact (hcl.closure_subset_iff.mpr hsub) hz
    obtain ⟨p₀, hp₀⟩ := hK.2.2
    have hstrict : f (p₀ + x) < f (p₀ + y) :=
      lt_trans (hf1 _ ⟨p₀, hp₀, rfl⟩) (hf2 _ ⟨p₀, hp₀, rfl⟩)
    have hfx_lt_fy : f x < f y := by
      simp only [map_add] at hstrict; linarith
    refine ⟨hx, hy, f.toLinearMap, fun z hz => ?_, hfx_lt_fy⟩
    have h1 := hf1_cl y hy
    have h2 := hf2_cl x hx
    have h1z := hf1_cl z hz
    have h2z := hf2_cl z hz
    simp only [map_add, ContinuousLinearMap.coe_coe] at h1 h2 h1z h2z ⊢
    constructor <;> linarith

/-- Section 2.1: Distinct points `x, y ∈ K` are incompatible iff they are antipodal in `K`. -/
theorem not_compatible_iff_antipodal {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    ¬ Compatible K x y ↔ Antipodal K x y := by
  rw [compatible_iff_inter_interior_nonempty hK.1 hx hy hne,
    antipodal_iff_disjoint_interior_translates hK hx hy,
    Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

theorem antipodal_card_le_minLights {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ K)
    (hant : PairwiseAntipodal K X) :
    X.card ≤ minLights K X := by
  classical
  obtain ⟨V, hcard, hV⟩ := exists_finset_minLights hK X
  rw [← hcard]
  have hex : ∀ x ∈ X, ∃ v ∈ V, Illuminates K v x := fun x hx => hV x hx
  choose f hfV hfil using hex
  have hinj : Set.InjOn (fun x : EuclideanSpace ℝ (Fin d) => if h : x ∈ X then f x h else 0) (X : Set _) := by
    intro x hx y hy heq
    have hx' : x ∈ X := Finset.mem_coe.mp hx
    have hy' : y ∈ X := Finset.mem_coe.mp hy
    simp only [dite_eq_left, hx', hy'] at heq
    by_contra hne
    have hcomp : Compatible K x y := ⟨hne, f x hx', hfil x hx', heq ▸ hfil y hy'⟩
    exact (not_compatible_iff_antipodal hK (hX hx') (hX hy') hne).mpr (hant x hx' y hy' hne) hcomp
  have hmaps : Set.MapsTo (fun x => if h : x ∈ X then f x h else 0) (X : Set _) (V : Set _) := by
    intro x hx
    have hx' : x ∈ X := Finset.mem_coe.mp hx
    simp only [dite_eq_left, hx']
    exact Finset.mem_coe.mpr (hfV x hx')
  exact Finset.card_le_card_of_injOn _ hmaps hinj

end CompatibilityAndAntipodality

section VolumeAndMeasures

variable {d : ℕ}

theorem volumeRatio_empty (K : Set (EuclideanSpace ℝ (Fin d))) :
    volumeRatio K ∅ = 0 := by
  simp [volumeRatio, translateUnion]

theorem volumeRatio_le_two_pow {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ K) :
    volumeRatio K X ≤ (2 : ℝ) ^ d := by
  unfold volumeRatio
  have hsub : translateUnion K X ⊆ (2 : ℝ) • K := by
    rintro y ⟨_, ⟨x, rfl⟩, ⟨_, ⟨hxX, rfl⟩, ⟨p, hpK, rfl⟩⟩⟩
    have hxK : x ∈ K := hX hxX
    have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x ∈ K :=
      hK.1 hpK hxK (by norm_num) (by norm_num) (by norm_num)
    refine ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x, hmid, ?_⟩
    module
  have hvol2 : volume ((2 : ℝ) • K) = ENNReal.ofReal ((2 : ℝ) ^ d) * volume K := by
    rw [Measure.addHaar_smul volume 2 K]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hdim, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
  have hle : volume (translateUnion K X) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * volume K :=
    (measure_mono hsub).trans hvol2.le
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ d) * volume K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.volume_ne_top
  have htoReal : (volume (translateUnion K X)).toReal ≤ (2 : ℝ) ^ d * (volume K).toReal := by
    calc
      (volume (translateUnion K X)).toReal
          ≤ (ENNReal.ofReal ((2 : ℝ) ^ d) * volume K).toReal :=
        ENNReal.toReal_mono hfin hle
      _ = (2 : ℝ) ^ d * (volume K).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact (div_le_iff₀ hK.volume_toReal_pos).mpr htoReal

theorem volume_translateUnion_eq_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    volume (translateUnion K X) = volume (⋃ x ∈ X, (fun p => p + x) '' interior K) := by
  have hsub : (⋃ x ∈ X, (fun p => p + x) '' interior K) ⊆ translateUnion K X :=
    iUnion₂_mono fun _ _ => image_mono interior_subset
  apply le_antisymm _ (measure_mono hsub)
  have hdiff_sub : translateUnion K X ⊆
      (⋃ x ∈ X, (fun p => p + x) '' interior K) ∪ (⋃ x ∈ X, (fun p => p + x) '' frontier K) := by
    rintro y ⟨_, ⟨x, rfl⟩, ⟨_, ⟨hxX, rfl⟩, ⟨p, hpK, rfl⟩⟩⟩
    by_cases hp : p ∈ interior K
    · exact Or.inl (mem_biUnion hxX ⟨p, hp, rfl⟩)
    · refine Or.inr (mem_biUnion hxX ⟨p, ?_, rfl⟩)
      rw [hK.frontier_eq_diff]; exact ⟨hpK, hp⟩
  have hnull : volume (⋃ x ∈ X, (fun p => p + x) '' frontier K) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      volume (⋃ x ∈ X, (fun p => p + x) '' frontier K)
          ≤ ∑ x ∈ X, volume ((fun p => p + x) '' frontier K) := measure_biUnion_finset_le _ _
      _ = ∑ x ∈ X, volume (frontier K) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [image_add_right]
      _ = 0 := by simp [hK.volume_frontier_eq_zero]
  calc
    volume (translateUnion K X)
        ≤ volume ((⋃ x ∈ X, (fun p => p + x) '' interior K) ∪
            (⋃ x ∈ X, (fun p => p + x) '' frontier K)) := measure_mono hdiff_sub
    _ ≤ volume (⋃ x ∈ X, (fun p => p + x) '' interior K) +
          volume (⋃ x ∈ X, (fun p => p + x) '' frontier K) := measure_union_le _ _
    _ = volume (⋃ x ∈ X, (fun p => p + x) '' interior K) := by rw [hnull, add_zero]

theorem volumeRatio_antipodal_eq_card {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ K)
    (hant : PairwiseAntipodal K X) :
    volumeRatio K X = (X.card : ℝ) := by
  unfold volumeRatio
  rw [volume_translateUnion_eq_interior hK X]
  have hpw : (X : Set _).PairwiseDisjoint (fun x => (fun p => p + x) '' interior K) := by
    intro x hx y hy hne
    exact (antipodal_iff_disjoint_interior_translates hK (hX hx) (hX hy)).mp (hant x hx y hy hne)
  have hmeas : ∀ x ∈ X, MeasurableSet ((fun p => p + x) '' interior K) := fun x _ =>
    ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet
  rw [measure_biUnion_finset hpw hmeas]
  have hsum : ∑ x ∈ X, volume ((fun p => p + x) '' interior K) = (X.card : ℝ≥0∞) * volume K := by
    calc
      ∑ x ∈ X, volume ((fun p => p + x) '' interior K)
          = ∑ _x ∈ X, volume (interior K) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [image_add_right]
      _ = (X.card : ℝ≥0∞) * volume K := by
        rw [Finset.sum_const, nsmul_eq_mul, hK.volume_interior_eq]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    mul_div_cancel_right₀ _ (ne_of_gt hK.volume_toReal_pos)]

theorem measureUnionMass_empty
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    measureUnionMass μ ∅ = 0 := by
  simp [measureUnionMass]

/-- Normalized volume probability measure on a convex body `K`. -/
noncomputable def normalizedVolume (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume K)⁻¹ • volume.restrict K

theorem isProbabilityMeasure_normalizedVolume {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    IsProbabilityMeasure (normalizedVolume K) := by
  refine ⟨?_⟩
  simp [normalizedVolume, ENNReal.inv_mul_cancel hK.volume_ne_zero hK.volume_ne_top]

theorem normalizedVolume_interior_eq_one {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) :
    normalizedVolume K (interior K) = 1 := by
  simp only [normalizedVolume, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply isOpen_interior.measurableSet, inter_eq_left.mpr interior_subset,
    hK.volume_interior_eq]
  exact ENNReal.inv_mul_cancel hK.volume_ne_zero hK.volume_ne_top

end VolumeAndMeasures

end HadwigerThreeClasses
