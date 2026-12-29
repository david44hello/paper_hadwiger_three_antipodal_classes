-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Rigidity

/-!
# One-Unit Increment, Order Condition (2), Three-Level Polytopes, and Binary Slacks
(Sections 6, 6.1, 6.3)

Proves:
- Equation (6.1) (`volumeRatio_ge_add_one`): `m(X) > #Q → V(X) ≥ V(Q) + 1`,
- Hull equality criterion for reserved-light strictness,
- Theorem 1.7 under `OrderCond2` + Eq. (1.4) (`theorem_1_7_cond2_proof`),
- Corollary 1.8 (`corollary_1_8_comparable_proof`, `corollary_1_8_cliques_proof`),
- Theorem 1.6 (`theorem_1_6_proof`).
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped ENNReal Classical

variable {d : ℕ}

/-! ### Shared helpers: missed-set collision closure, measurability, and polytope facet sufficiency -/

private lemma missedSet_collision_closure_local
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

private lemma missedSet_avoids_UQ_local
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

private lemma measurableSet_mem_missedSet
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

private lemma volumeRatio_mono
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {A B : Finset (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) :
    volumeRatio K A ≤ volumeRatio K B := by
  unfold volumeRatio
  apply div_le_div_of_nonneg_right _ (le_of_lt hK.volume_toReal_pos)
  have hsub : translateUnion K A ⊆ translateUnion K B :=
    Set.iUnion₂_mono' fun x hx => ⟨x, hAB hx, Subset.rfl⟩
  have hfinB : volume (translateUnion K B) ≠ ⊤ := by
    have hcomp : IsCompact (translateUnion K B) :=
      B.isCompact_biUnion fun x _ => hK.2.1.image (continuous_id.add continuous_const)
    exact ne_of_lt hcomp.measure_lt_top
  exact ENNReal.toReal_mono hfinB (measure_mono hsub)

private lemma supportingSlack_pos_on_interior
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

/-- Helper: volume accounting for pairwise-disjoint translated measurable pieces avoiding `U + Q`. -/
private lemma volume_add_pieces_le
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
  have hUQ_meas : MeasurableSet UQ :=
    (isOpen_biUnion fun q _ => (Homeomorph.addRight q).isOpenMap _ isOpen_interior).measurableSet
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
      rw [hUQ_vol]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [image_add_right]
    _ = volume UQ + volume (⋃ i ∈ R, (fun t => t + i) '' A i) := by
      rw [measure_biUnion_finset hpw hmeas_tr]
    _ = volume (UQ ∪ ⋃ i ∈ R, (fun t => t + i) '' A i) :=
      (measure_union hdisj_UQ hU_meas).symm
    _ ≤ volume (translateUnion K X) := measure_mono hunion_sub

/-- Equation (6.1) (`one`): whenever `m(X) > #Q`, `V(X) ≥ V(Q) + 1`. -/
theorem volumeRatio_ge_add_one
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X)
    (hm : Q.card < minLights K X) :
    volumeRatio K Q + 1 ≤ volumeRatio K X := by
  let R : Finset (EuclideanSpace ℝ (Fin d)) := X \ Q
  let eR : ↥R ≃ Fin R.card := R.equivFin
  let ord (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
    if h : x ∈ R then (eR ⟨x, h⟩).1 else R.card
  have hord_inj : ∀ i ∈ R, ∀ j ∈ R, ord i = ord j → i = j := by
    intro i hi j hj hEq
    simp only [ord, hi, hj, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (eR.injective (Fin.ext hEq))
  -- For every t ∈ interior K, missedSet K X Q t is nonempty!
  have hW_ne : ∀ t ∈ interior K, (missedSet K X Q t).Nonempty := by
    intro t htU
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let VQ : Finset (EuclideanSpace ℝ (Fin d)) := Q.image fun q => t - q
    have hall : IlluminatesSet K VQ (X : Set _) := by
      intro x hx
      have hxX : x ∈ X := Finset.mem_coe.mp hx
      by_cases hxQ : x ∈ Q
      · exact ⟨t - x, Finset.mem_image_of_mem _ hxQ, illuminates_of_mem_interior htU⟩
      · have hxnotW : x ∉ missedSet K X Q t := by rw [hempty]; exact Finset.notMem_empty x
        have hex : ∃ q ∈ Q, Illuminates K (t - q) x := by
          by_contra hno; push Not at hno
          exact hxnotW (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX, hxQ⟩, hno⟩)
        obtain ⟨q, hqQ, hqil⟩ := hex
        exact ⟨t - q, Finset.mem_image_of_mem _ hqQ, hqil⟩
    have hle : minLights K X ≤ Q.card :=
      (minLights_le_of_illuminatesSet hall).trans Finset.card_image_le
    omega
  -- Define A i = {t ∈ interior K | i ∈ W(t) ∧ ∀ j ∈ W(t), ord i ≤ ord j}
  let A (i : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
    {t ∈ interior K | i ∈ missedSet K X Q t ∧ ∀ j ∈ R, j ∈ missedSet K X Q t → ord i ≤ ord j}
  have hA_meas : ∀ i ∈ R, MeasurableSet (A i) := by
    intro i _
    have heq : A i = interior K ∩ {t | i ∈ missedSet K X Q t} ∩
        ⋂ j ∈ R.filter (fun j => ord j < ord i), {t | j ∉ missedSet K X Q t} := by
      ext t
      simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter]
      constructor
      · rintro ⟨htU, hiW, hmin⟩
        exact ⟨⟨htU, hiW⟩, fun j ⟨hjR, hjlt⟩ hjW => by have := hmin j hjR hjW; omega⟩
      · rintro ⟨⟨htU, hiW⟩, hno⟩
        refine ⟨htU, hiW, fun j hjR hjW => ?_⟩
        by_contra hgt
        exact hno j ⟨hjR, by omega⟩ hjW
    rw [heq]
    exact (isOpen_interior.measurableSet.inter (measurableSet_mem_missedSet K X Q i)).inter
      (MeasurableSet.biInter (R.filter _).countable_toSet fun j _ =>
        (measurableSet_mem_missedSet K X Q j).compl)
  have hA_disj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      Disjoint ((fun t => t + i) '' A i) ((fun t => t + j) '' A j) := by
    intro i hiR j hjR hij
    rw [Set.disjoint_left]
    rintro y ⟨t, htAi, rfl⟩ ⟨s, hsAj, hts⟩
    have hclos := missedSet_collision_closure_local hK hX htAi.2.1 hsAj.2.1 hts.symm
    have h1 := htAi.2.2 j hjR hclos.2
    have h2 := hsAj.2.2 i hiR hclos.1
    exact hij (hord_inj i hiR j hjR (le_antisymm h1 h2))
  have hA_avoid : ∀ i ∈ R, Disjoint ((fun t => t + i) '' A i)
      (⋃ q ∈ Q, (fun p => p + q) '' interior K) := by
    intro i _
    rw [Set.disjoint_left]
    rintro y ⟨t, htAi, rfl⟩ hyQ
    exact missedSet_avoids_UQ_local htAi.2.1 hyQ
  have hA_pw : (R : Set _).PairwiseDisjoint A := by
    intro i hiR j hjR hij
    change Disjoint (A i) (A j)
    rw [Set.disjoint_left]
    intro t hti htj
    have h1 := hti.2.2 j hjR htj.2.1
    have h2 := htj.2.2 i hiR hti.2.1
    exact hij (hord_inj i hiR j hjR (le_antisymm h1 h2))
  have hA_cover : interior K ⊆ ⋃ i ∈ R, A i := by
    intro t htU
    obtain ⟨i, hiW, himin⟩ := (missedSet K X Q t).exists_min_image ord (hW_ne t htU)
    have hiR : i ∈ R := (Finset.mem_filter.mp hiW).1
    exact Set.mem_iUnion₂.mpr ⟨i, hiR, htU, hiW, fun j _ hjW => himin j hjW⟩
  have hsum_A : volume K ≤ ∑ i ∈ R, volume (A i) := by
    calc
      volume K = volume (interior K) := hK.volume_interior_eq.symm
      _ ≤ volume (⋃ i ∈ R, A i) := measure_mono hA_cover
      _ = ∑ i ∈ R, volume (A i) := measure_biUnion_finset hA_pw hA_meas
  have hvol_le : volume (translateUnion K Q) + volume K ≤ volume (translateUnion K X) :=
    (add_le_add (le_refl _) hsum_A).trans
      (volume_add_pieces_le hK hQ Finset.sdiff_subset A hA_meas (fun _ _ _ h => h.1) hA_disj hA_avoid)
  have hfinX : volume (translateUnion K X) ≠ ⊤ := by
    have hcomp : IsCompact (translateUnion K X) :=
      X.isCompact_biUnion fun x _ => hK.2.1.image (continuous_id.add continuous_const)
    exact ne_of_lt hcomp.measure_lt_top
  have hfinQ : volume (translateUnion K Q) ≠ ⊤ := by
    have hcomp : IsCompact (translateUnion K Q) :=
      Q.isCompact_biUnion fun x _ => hK.2.1.image (continuous_id.add continuous_const)
    exact ne_of_lt hcomp.measure_lt_top
  have hreal : (volume (translateUnion K Q)).toReal + (volume K).toReal ≤
      (volume (translateUnion K X)).toReal := by
    rw [← ENNReal.toReal_add hfinQ hK.volume_ne_top]
    exact ENNReal.toReal_mono hfinX hvol_le
  unfold volumeRatio
  have hpos := hK.volume_toReal_pos
  have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hpos)
  rw [add_div, div_self (ne_of_gt hpos)] at hdiv
  exact hdiv

/-- General reduction of Eq. (1.4) (`equal`) to strictness `m(Y) < V(Y)` on inclusion-minimal
hereditary families with a compatible pair (Section 6.3). -/
theorem equality_criterion_of_hereditary_strict
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K) (hXne : X.Nonempty)
    (hbound : ∀ Y : Finset (EuclideanSpace ℝ (Fin d)), Y ⊆ X →
      (minLights K Y : ℝ) ≤ volumeRatio K Y)
    (hstrict : ∀ Y : Finset (EuclideanSpace ℝ (Fin d)), Y ⊆ X →
      (∀ Y' ⊂ Y, minLights K Y' < minLights K Y) →
      (∃ i ∈ Y, ∃ j ∈ Y, Compatible K i j) →
      (minLights K Y : ℝ) < volumeRatio K Y) :
    (minLights K X : ℝ) = volumeRatio K X ↔
      PairwiseAntipodal K (hullVertices X) ∧
        translateUnion K (hullVertices X) = translateUnion K X := by
  have hXK : (X : Set _) ⊆ K := fun x hx => hK.frontier_subset (hX hx)
  set P : Finset (EuclideanSpace ℝ (Fin d)) := hullVertices X
  have hPsub : P ⊆ X := Finset.filter_subset _ _
  have hPK : (P : Set _) ⊆ K := fun x hx => hXK (hPsub hx)
  constructor
  · intro hEq
    -- Pick inclusion-minimal Y ⊆ X with minLights K Y = minLights K X
    have hex_min : ∃ Y : Finset (EuclideanSpace ℝ (Fin d)),
        Y ⊆ X ∧ minLights K Y = minLights K X ∧ ∀ Y' ⊂ Y, minLights K Y' < minLights K Y := by
      suffices ∀ (n : ℕ) (Y : Finset (EuclideanSpace ℝ (Fin d))),
          Y ⊆ X → minLights K Y = minLights K X → Y.card ≤ n →
          ∃ Z, Z ⊆ X ∧ minLights K Z = minLights K X ∧ ∀ Z' ⊂ Z, minLights K Z' < minLights K Z by
        exact this X.card X Subset.rfl rfl le_rfl
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro Y hYX hYm hYcard
        by_cases hmin : ∀ Y' ⊂ Y, minLights K Y' < minLights K Y
        · exact ⟨Y, hYX, hYm, hmin⟩
        · push Not at hmin
          obtain ⟨Y', hY'ssub, hY'ge⟩ := hmin
          have hY'le : minLights K Y' ≤ minLights K Y := minLights_mono hK hY'ssub.subset
          have hY'eq : minLights K Y' = minLights K X := by omega
          have hcard_lt : Y'.card < n := lt_of_lt_of_le (Finset.card_lt_card hY'ssub) hYcard
          exact ih Y'.card hcard_lt Y' (hY'ssub.subset.trans hYX) hY'eq le_rfl
    obtain ⟨Y, hYX, hYm, hYmin⟩ := hex_min
    have hVY_le : volumeRatio K Y ≤ volumeRatio K X := volumeRatio_mono hK hYX
    have hVY_ge : (minLights K Y : ℝ) ≤ volumeRatio K Y := hbound Y hYX
    have hVY_eq : (minLights K Y : ℝ) = volumeRatio K Y := by
      have : (minLights K Y : ℝ) = (minLights K X : ℝ) := by exact_mod_cast hYm
      linarith
    have hVY_eq_VX : volumeRatio K Y = volumeRatio K X := by
      have : (minLights K Y : ℝ) = (minLights K X : ℝ) := by exact_mod_cast hYm
      linarith
    -- Y has no compatible pair, hence PairwiseAntipodal K Y
    have hYant : PairwiseAntipodal K Y := by
      intro i hi j hj hij
      rw [← not_compatible_iff_antipodal hK (hXK (hYX hi)) (hXK (hYX hj)) hij]
      intro hcomp
      have hlt := hstrict Y hYX hYmin ⟨i, hi, j, hj, hcomp⟩
      linarith
    -- Equal finite volumes of compact closures of interiors ⇒ translateUnion K Y = translateUnion K X!
    have hUY_eq_UX : translateUnion K Y = translateUnion K X := by
      have hsub : translateUnion K Y ⊆ translateUnion K X :=
        Set.iUnion₂_mono' fun y hy => ⟨y, hYX hy, Subset.rfl⟩
      apply le_antisymm hsub
      intro z hzX
      by_contra hnotY
      have hclY : IsClosed (translateUnion K Y) :=
        Y.finite_toSet.isClosed_biUnion fun y _ => (Homeomorph.addRight y).isClosedMap _ hK.isClosed
      have hopen_c : IsOpen (translateUnion K Y)ᶜ := hclY.isOpen_compl
      rcases Set.mem_iUnion₂.mp hzX with ⟨x, hxX, k, hkK, rfl⟩
      have hk_cl : k ∈ closure (interior K) := hK.closure_interior_eq.symm ▸ hkK
      have hopen_pre : IsOpen ((fun p => p + x) ⁻¹' (translateUnion K Y)ᶜ) :=
        hopen_c.preimage (continuous_id.add continuous_const)
      have hne_open : (((fun p => p + x) ⁻¹' (translateUnion K Y)ᶜ) ∩ interior K).Nonempty :=
        mem_closure_iff.mp hk_cl _ hopen_pre hnotY
      let W : Set (EuclideanSpace ℝ (Fin d)) :=
        (fun p => p + x) '' (((fun p => p + x) ⁻¹' (translateUnion K Y)ᶜ) ∩ interior K)
      have hW_open : IsOpen W :=
        (Homeomorph.addRight x).isOpenMap _ (hopen_pre.inter isOpen_interior)
      have hW_ne : W.Nonempty := hne_open.image _
      have hW_sub : W ⊆ translateUnion K X \ translateUnion K Y := by
        rintro _ ⟨p, ⟨hpnotY, hpInt⟩, rfl⟩
        exact ⟨Set.mem_iUnion₂.mpr ⟨x, hxX, p, interior_subset hpInt, rfl⟩, hpnotY⟩
      have hpos : 0 < volume W := hW_open.measure_pos volume hW_ne
      have hfinX : volume (translateUnion K X) ≠ ⊤ :=
        ne_of_lt (X.isCompact_biUnion fun a _ =>
          hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
      have hfinY : volume (translateUnion K Y) ≠ ⊤ :=
        ne_of_lt (Y.isCompact_biUnion fun a _ =>
          hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
      have hvol_eq : volume (translateUnion K Y) = volume (translateUnion K X) := by
        rw [← ENNReal.toReal_eq_toReal_iff' hfinY hfinX]
        unfold volumeRatio at hVY_eq_VX
        exact (div_left_inj' (ne_of_gt hK.volume_toReal_pos)).mp hVY_eq_VX
      have hzero : volume (translateUnion K X \ translateUnion K Y) = 0 := by
        rw [measure_sdiff hsub hclY.measurableSet.nullMeasurableSet hfinY, hvol_eq, tsub_self]
      have : 0 < volume (translateUnion K X \ translateUnion K Y) :=
        lt_of_lt_of_le hpos (measure_mono hW_sub)
      rw [hzero] at this; exact lt_irrefl 0 this
    -- Show Y = hullVertices X!
    have hYne : Y.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hUX_empty : translateUnion K X = ∅ := by rw [← hUY_eq_UX, h]; simp [translateUnion]
      obtain ⟨x₀, hx₀⟩ := hXne
      obtain ⟨k₀, hk₀⟩ := hK.nonempty
      have : k₀ + x₀ ∈ translateUnion K X := Set.mem_iUnion₂.mpr ⟨x₀, hx₀, k₀, hk₀, rfl⟩
      rw [hUX_empty] at this; exact this
    -- Step A: X ⊆ convexHull ℝ Y (by cancelling support function of K!)
    have hX_sub_convY : (X : Set _) ⊆ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hxX
      by_contra hxnot
      have hclY : IsClosed (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d)))) :=
        (Y.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      obtain ⟨f, c, hfc1, hfc2⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclY hxnot
      -- f x < c < f y for all y ∈ Y; negate to get g = -f with g y < g x for all y ∈ Y!
      have hg_lt : ∀ y ∈ Y, (-f) y < (-f) x := fun y hy => by
        change -f y < -f x
        linarith [hfc2 y (subset_convexHull ℝ _ hy)]
      obtain ⟨k_max, hk_maxK, hk_max⟩ :=
        hK.2.1.exists_isMaxOn hK.nonempty ((-f).continuous.continuousOn)
      have hmem : k_max + x ∈ translateUnion K Y :=
        hUY_eq_UX ▸ Set.mem_iUnion₂.mpr ⟨x, hxX, k_max, hk_maxK, rfl⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyY, k, hkK, hky⟩
      have h1 : (-f) (k + y) = (-f) (k_max + x) := congrArg (-f) hky
      rw [map_add, map_add] at h1
      have h2 : (-f) k ≤ (-f) k_max := hk_max hkK
      linarith [hg_lt y hyY]
    have hconv_eq : convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d))) =
        convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d))) :=
      le_antisymm (convexHull_mono (by exact_mod_cast hYX))
        (convexHull_min hX_sub_convY (convex_convexHull ℝ _))
    -- Step B: every y ∈ Y is an extreme point of convexHull ℝ Y (from PairwiseAntipodal K Y!)
    have hY_ext : (Y : Set _) ⊆ Set.extremePoints ℝ (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d)))) := by
      intro y hyY
      have hyY' : y ∈ Y := Finset.mem_coe.mp hyY
      refine ⟨subset_convexHull ℝ _ hyY, fun a ha b hb hopen => ?_⟩
      by_cases hsing : Y.erase y = ∅
      · have hYsub : Y ⊆ {y} := fun z hz => by
          by_contra hne
          have : z ∈ Y.erase y := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hz⟩
          rw [hsing] at this; exact Finset.notMem_empty z this
        have ha1 : a ∈ convexHull ℝ ({y} : Set _) := convexHull_mono (by exact_mod_cast hYsub) ha
        simpa [convexHull_singleton] using ha1
      · have hex_l : ∀ z ∈ Y.erase y, ∃ ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
            (∀ w ∈ K, ℓ z ≤ ℓ w ∧ ℓ w ≤ ℓ y) ∧ ℓ z < ℓ y := fun z hz =>
          (hYant z (Finset.mem_of_mem_erase hz) y hyY' (Finset.ne_of_mem_erase hz)).2.2
        choose ℓz hℓz_bound hℓz_lt using hex_l
        let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
          ∑ z ∈ (Y.erase y).attach, ℓz z.1 z.2
        have hℓ_le : ∀ w ∈ K, ℓ w ≤ ℓ y := fun w hw => by
          simp only [ℓ, LinearMap.sum_apply]
          exact Finset.sum_le_sum fun z _ => (hℓz_bound z.1 z.2 w hw).2
        have hℓ_strict : ∀ z ∈ Y.erase y, ℓ z < ℓ y := fun z hz => by
          simp only [ℓ, LinearMap.sum_apply]
          exact Finset.sum_lt_sum (fun w _ => (hℓz_bound w.1 w.2 z (hXK (hYX (Finset.mem_of_mem_erase hz)))).2)
            ⟨⟨z, hz⟩, Finset.mem_attach _ _, hℓz_lt z hz⟩
        have hℓ_max_unique : ∀ w ∈ convexHull ℝ (Y : Set _), ℓ w = ℓ y → w = y := by
          intro w hw hlw
          rw [convexHull_eq] at hw
          rcases hw with ⟨ι, t, wt, pts, hwt0, hwt1, hpts, hcm⟩
          have hw_eq : ∑ i ∈ t, wt i • pts i = w := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hwt1]
          have hsum_eq : ∑ i ∈ t, wt i * ℓ (pts i) = ℓ y := by
            rw [← hlw, ← hw_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
          have hall_y : ∀ i ∈ t, wt i • pts i = wt i • y := by
            intro i hi
            by_cases hwi : wt i = 0
            · simp [hwi]
            · have hpos : 0 < wt i := lt_of_le_of_ne (hwt0 i hi) (Ne.symm hwi)
              have hle_all : ∀ j ∈ t, wt j * ℓ (pts j) ≤ wt j * ℓ y := fun j hj =>
                mul_le_mul_of_nonneg_left (hℓ_le _ (hXK (hYX (hpts j hj)))) (hwt0 j hj)
              have heq_i : wt i * ℓ (pts i) = wt i * ℓ y := by
                by_contra hne
                have hlt_i : wt i * ℓ (pts i) < wt i * ℓ y := lt_of_le_of_ne (hle_all i hi) hne
                have hsum_lt : ∑ j ∈ t, wt j * ℓ (pts j) < ∑ j ∈ t, wt j * ℓ y :=
                  Finset.sum_lt_sum hle_all ⟨i, hi, hlt_i⟩
                rw [← Finset.sum_mul, hwt1, one_mul] at hsum_lt
                linarith
              have hℓi : ℓ (pts i) = ℓ y := (mul_eq_mul_left_iff.mp heq_i).resolve_right (ne_of_gt hpos)
              have hpt_y : pts i = y := by
                by_contra hne
                have := hℓ_strict (pts i) (Finset.mem_erase.mpr ⟨hne, hpts i hi⟩)
                linarith
              rw [hpt_y]
          rw [← hw_eq, Finset.sum_congr rfl hall_y, ← Finset.sum_smul, hwt1, one_smul]
        rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
        have hconvK : convexHull ℝ (Y : Set _) ⊆ K := convexHull_min (fun z hz => hXK (hYX hz)) hK.1
        have hℓa := hℓ_le a (hconvK ha)
        have hℓb := hℓ_le b (hconvK hb)
        have hsum : s * ℓ a + t * ℓ b = ℓ y := by
          have := congrArg ℓ hcomb; simpa [map_add, map_smul, smul_eq_mul] using this
        have hℓa_eq : ℓ a = ℓ y := by
          by_contra hne
          have h1 : 0 < s * (ℓ y - ℓ a) := mul_pos hs (sub_pos.mpr (lt_of_le_of_ne hℓa hne))
          have h2 : 0 ≤ t * (ℓ y - ℓ b) := mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hℓb)
          have h3 : s * (ℓ y - ℓ a) + t * (ℓ y - ℓ b) = 0 := by
            have h4 : (s + t) * ℓ y = ℓ y := by rw [hst, one_mul]
            linarith
          linarith
        exact hℓ_max_unique a ha hℓa_eq
    have hY_eq_P : Y = P := by
      apply Finset.coe_injective
      rw [coe_hullVertices, ← hconv_eq]
      exact le_antisymm hY_ext extremePoints_convexHull_subset
    rw [← hY_eq_P]
    exact ⟨hYant, hUY_eq_UX⟩
  · rintro ⟨hPant, hUP_eq_UX⟩
    have hVP : volumeRatio K P = (P.card : ℝ) := volumeRatio_antipodal_eq_card hK hPK hPant
    have hVX : volumeRatio K X = volumeRatio K P := by
      unfold volumeRatio; rw [hUP_eq_UX]
    have hmP : minLights K P = P.card :=
      le_antisymm (minLights_le_card hK P) (antipodal_card_le_minLights hK hPK hPant)
    rw [minLights_eq_hullVertices hK hXK, hmP, hVX, hVP]

/-- Proof of Theorem 1.7 + Eq. (1.4) under `OrderCond2`. -/
theorem theorem_1_7_cond2_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (hℱ : IsSufficientFamily K (X \ Q) ℱ)
    (hord2 : OrderCond2 K (X \ Q) ℱ) :
    volumeRatio K Q + max 0 ((minLights K X : ℝ) - (Q.card : ℝ)) ≤ volumeRatio K X ∧
      (Q = ∅ → X.Nonempty →
        ((minLights K X : ℝ) = volumeRatio K X ↔
          PairwiseAntipodal K (hullVertices X) ∧
            translateUnion K (hullVertices X) = translateUnion K X)) := by
  -- Helper proving the core inequality for any (X, Q, ℱ, prec) satisfying OrderCond2
  have hcore : ∀ (X₀ Q₀ : Finset (EuclideanSpace ℝ (Fin d)))
      (hX₀ : (X₀ : Set _) ⊆ frontier K) (hQ₀ : Q₀ ⊆ X₀)
      (ℱ₀ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (hℱ₀ : IsSufficientFamily K (X₀ \ Q₀) ℱ₀)
      (hord : OrderCond2 K (X₀ \ Q₀) ℱ₀),
      volumeRatio K Q₀ + max 0 ((minLights K X₀ : ℝ) - (Q₀.card : ℝ)) ≤ volumeRatio K X₀ := by
    intro X₀ Q₀ hX₀ hQ₀ ℱ₀ hℱ₀ hord
    by_cases hle : minLights K X₀ ≤ Q₀.card
    · have hmax : max (0 : ℝ) ((minLights K X₀ : ℝ) - (Q₀.card : ℝ)) = 0 := by
        apply max_eq_left
        have : (minLights K X₀ : ℝ) ≤ (Q₀.card : ℝ) := by exact_mod_cast hle
        linarith
      rw [hmax, add_zero]
      exact volumeRatio_mono hK hQ₀
    · have hgt : Q₀.card < minLights K X₀ := by omega
      have hmax : max (0 : ℝ) ((minLights K X₀ : ℝ) - (Q₀.card : ℝ)) =
          (minLights K X₀ : ℝ) - (Q₀.card : ℝ) := by
        apply max_eq_right
        have : (Q₀.card : ℝ) < (minLights K X₀ : ℝ) := by exact_mod_cast hgt
        linarith
      rw [hmax]
      let R₀ := X₀ \ Q₀
      rcases hord with ⟨prec, hirr, htrans, htot, hforb⟩
      -- Key inclusion lemma: if i, j ∈ R₀, prec i j, and t - i illuminates j, then B_j(t) ⊆ B_i(t)!
      have hincl : ∀ t ∈ interior K, ∀ i ∈ R₀, ∀ j ∈ R₀, prec i j →
          Illuminates K (t - i) j → ∀ k ∈ R₀, Illuminates K (t - j) k → Illuminates K (t - i) k := by
        intro t htU i hiR j hjR hij hil_ij k hkR hil_jk
        by_contra hnot_ik
        have hne_ij : i ≠ j := fun h => hirr i hiR (h ▸ hij)
        have hne_ik : i ≠ k := fun h => hnot_ik (h ▸ illuminates_of_mem_interior htU)
        have hne_jk : j ≠ k := fun h => hnot_ik (h ▸ hil_ij)
        have hcomp_ij : Compatible K i j := ⟨hne_ij, t - i, illuminates_of_mem_interior htU, hil_ij⟩
        have hcomp_jk : Compatible K j k := ⟨hne_jk, t - j, illuminates_of_mem_interior htU, hil_jk⟩
        have hf_ex : ∃ f ∈ ℱ₀, f k = 0 ∧ f.linear (t - i) ≤ 0 := by
          by_contra hall
          push Not at hall
          exact hnot_ik (hℱ₀.2 (t - i) k hkR hall)
        obtain ⟨f, hfℱ, hfk0, hfti_le⟩ := hf_ex
        have hf_sup := (hℱ₀.1 f hfℱ).1
        have hf_sub : ∀ a b : EuclideanSpace ℝ (Fin d), f.linear (a - b) = f a - f b := fun a b => by
          have h1 := f.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
        have hft_le_fi : f t ≤ f i := by rw [hf_sub] at hfti_le; linarith
        -- Since t - j illuminates k and f k = 0, f.linear (t - j) > 0, i.e., f j < f t!
        have hfj_lt_ft : f j < f t := by
          rcases hil_jk with ⟨s, hspos, hsint⟩
          have hpos : 0 < f (k + s • (t - j)) := supportingSlack_pos_on_interior hf_sup hsint
          have h1 := f.map_vadd k (s • (t - j))
          simp only [vadd_eq_add, map_smul, smul_eq_mul, hfk0, add_zero] at h1
          have h2 : 0 < f.linear (t - j) := by
            have : s * f.linear (t - j) = f (k + s • (t - j)) := by rw [add_comm, ← h1]
            nlinarith
          rw [hf_sub] at h2; linarith
        -- And f j > 0: if f j = 0, since t - i illuminates j, f.linear (t - i) > 0, contradicting hfti_le!
        have hfj_pos : 0 < f j := by
          have hnn : 0 ≤ f j := hf_sup.2.1 j (hK.frontier_subset (hX₀ (Finset.mem_sdiff.mp hjR).1))
          refine lt_of_le_of_ne hnn fun hfj0 => ?_
          rcases hil_ij with ⟨s, hspos, hsint⟩
          have hpos : 0 < f (j + s • (t - i)) := supportingSlack_pos_on_interior hf_sup hsint
          have h1 := f.map_vadd j (s • (t - i))
          simp only [vadd_eq_add, map_smul, smul_eq_mul, ← hfj0, add_zero] at h1
          have : s * f.linear (t - i) = f (j + s • (t - i)) := by rw [add_comm, ← h1]
          nlinarith
        exact hforb i hiR j hjR k hkR hne_ij hne_jk hne_ik hij hcomp_ij hcomp_jk f hfℱ
          ⟨hfk0, hfj_pos, lt_of_lt_of_le hfj_lt_ft hft_le_fi⟩
      -- Kept set S(t) = {k ∈ W(t) | ∀ l ∈ W(t), prec l k → ¬ Illuminates K (t - l) k}
      let Sset (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
        (missedSet K X₀ Q₀ t).filter fun k =>
          ∀ l ∈ missedSet K X₀ Q₀ t, prec l k → ¬ Illuminates K (t - l) k
      -- Coverage: for every t ∈ interior K, minLights K X₀ ≤ Q₀.card + (Sset t).card
      have hcov : ∀ t ∈ interior K, minLights K X₀ ≤ Q₀.card + (Sset t).card := by
        intro t htU
        let VQ : Finset (EuclideanSpace ℝ (Fin d)) := Q₀.image fun q => t - q
        let VS : Finset (EuclideanSpace ℝ (Fin d)) := (Sset t).image fun k => t - k
        -- Every x ∈ W(t) is illuminated by some k ∈ Sset t!
        have hW_cov : ∀ x ∈ missedSet K X₀ Q₀ t, ∃ k ∈ Sset t, Illuminates K (t - k) x := by
          -- Induct on #{l ∈ W(t) | prec l y} for a current illuminating label y ∈ W(t)!
          suffices ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin d)),
              y ∈ missedSet K X₀ Q₀ t →
              ((missedSet K X₀ Q₀ t).filter fun l => prec l y).card ≤ m →
              ∀ x ∈ missedSet K X₀ Q₀ t, Illuminates K (t - y) x →
              ∃ k ∈ Sset t, Illuminates K (t - k) x by
            intro x hxW
            exact this (missedSet K X₀ Q₀ t).card x hxW (Finset.card_le_card (Finset.filter_subset _ _))
              x hxW (illuminates_of_mem_interior htU)
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro y hyW hm x hxW hxy
            by_cases hyS : y ∈ Sset t
            · exact ⟨y, hyS, hxy⟩
            · have hex : ∃ l ∈ missedSet K X₀ Q₀ t, prec l y ∧ Illuminates K (t - l) y := by
                by_contra hno; push Not at hno
                exact hyS (Finset.mem_filter.mpr ⟨hyW, hno⟩)
              obtain ⟨l, hlW, hly, hl_il_y⟩ := hex
              have hl_il_x : Illuminates K (t - l) x :=
                hincl t htU l (Finset.mem_filter.mp hlW).1 y (Finset.mem_filter.mp hyW).1 hly
                  hl_il_y x (Finset.mem_filter.mp hxW).1 hxy
              have hcard_lt : ((missedSet K X₀ Q₀ t).filter fun z => prec z l).card <
                  ((missedSet K X₀ Q₀ t).filter fun z => prec z y).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun z hz => ?_, fun hEq => ?_⟩
                · simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1, htrans z (Finset.mem_filter.mp hz.1).1
                    l (Finset.mem_filter.mp hlW).1 y (Finset.mem_filter.mp hyW).1 hz.2 hly⟩
                · have hl_in : l ∈ (missedSet K X₀ Q₀ t).filter fun z => prec z y :=
                    Finset.mem_filter.mpr ⟨hlW, hly⟩
                  rw [← hEq] at hl_in
                  exact hirr l (Finset.mem_filter.mp hlW).1 (Finset.mem_filter.mp hl_in).2
              exact ih _ (lt_of_lt_of_le hcard_lt hm) l hlW le_rfl x hxW hl_il_x
        have hall : IlluminatesSet K (VQ ∪ VS) (X₀ : Set _) := by
          intro x hx
          have hxX : x ∈ X₀ := Finset.mem_coe.mp hx
          by_cases hxQ : x ∈ Q₀
          · exact ⟨t - x, Finset.mem_union_left VS (Finset.mem_image_of_mem _ hxQ),
              illuminates_of_mem_interior htU⟩
          · by_cases hxW : x ∈ missedSet K X₀ Q₀ t
            · obtain ⟨k, hkS, hkx⟩ := hW_cov x hxW
              exact ⟨t - k, Finset.mem_union_right VQ (Finset.mem_image_of_mem _ hkS), hkx⟩
            · have hex : ∃ q ∈ Q₀, Illuminates K (t - q) x := by
                by_contra hno; push Not at hno
                exact hxW (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX, hxQ⟩, hno⟩)
              obtain ⟨q, hqQ, hqil⟩ := hex
              exact ⟨t - q, Finset.mem_union_left VS (Finset.mem_image_of_mem _ hqQ), hqil⟩
        calc
          minLights K X₀ ≤ (VQ ∪ VS).card := minLights_le_of_illuminatesSet hall
          _ ≤ VQ.card + VS.card := Finset.card_union_le VQ VS
          _ ≤ Q₀.card + (Sset t).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      -- Pieces A k = {t ∈ interior K | k ∈ Sset t} are measurable, collision-free, avoid U + Q₀!
      let A (k : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
        {t ∈ interior K | k ∈ Sset t}
      have hA_meas : ∀ k ∈ R₀, MeasurableSet (A k) := by
        intro k _
        have heq : A k = interior K ∩ {t | k ∈ missedSet K X₀ Q₀ t} ∩
            ⋂ l ∈ R₀.filter (fun l => prec l k),
              ({t | l ∉ missedSet K X₀ Q₀ t} ∪ {t | ¬ Illuminates K (t - l) k}) := by
          ext t
          simp only [A, Sset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨htU, hkW, hno⟩
            refine ⟨⟨htU, hkW⟩, fun l ⟨_, hlk⟩ => ?_⟩
            by_cases hlW : l ∈ missedSet K X₀ Q₀ t
            · exact Or.inr (hno l hlW hlk)
            · exact Or.inl hlW
          · rintro ⟨⟨htU, hkW⟩, hcond⟩
            refine ⟨htU, hkW, fun l hlW hlk => ?_⟩
            rcases hcond l ⟨(Finset.mem_filter.mp hlW).1, hlk⟩ with hnotW | hnotIl
            · exact absurd hlW hnotW
            · exact hnotIl
        rw [heq]
        exact (isOpen_interior.measurableSet.inter (measurableSet_mem_missedSet K X₀ Q₀ k)).inter
          (MeasurableSet.biInter (R₀.filter _).countable_toSet fun l _ =>
            (measurableSet_mem_missedSet K X₀ Q₀ l).compl.union
              ((isOpen_illuminates k).measurableSet.preimage (measurable_sub_const l)).compl)
      have hA_disj : ∀ k ∈ R₀, ∀ l ∈ R₀, k ≠ l →
          Disjoint ((fun t => t + k) '' A k) ((fun t => t + l) '' A l) := by
        intro k hkR l hlR hkl
        rw [Set.disjoint_left]
        rintro y ⟨t, htAk, rfl⟩ ⟨s, hsAl, hts⟩
        have hclos := missedSet_collision_closure_local hK hX₀
          (Finset.mem_filter.mp htAk.2).1 (Finset.mem_filter.mp hsAl.2).1 hts.symm
        rcases htot k hkR l hlR hkl with hprec | hprec
        · have hil : Illuminates K (s - k) l := ⟨1, zero_lt_one, by
            dsimp only at hts
            have : l + (1 : ℝ) • (s - k) = t := by
              rw [one_smul]; calc l + (s - k) = (s + l) - k := by abel
                _ = (t + k) - k := by rw [hts]
                _ = t := by abel
            rw [this]; exact htAk.1⟩
          exact (Finset.mem_filter.mp hsAl.2).2 k hclos.1 hprec hil
        · have hil : Illuminates K (t - l) k := ⟨1, zero_lt_one, by
            dsimp only at hts
            have : k + (1 : ℝ) • (t - l) = s := by
              rw [one_smul]; calc k + (t - l) = (t + k) - l := by abel
                _ = (s + l) - l := by rw [← hts]
                _ = s := by abel
            rw [this]; exact hsAl.1⟩
          exact (Finset.mem_filter.mp htAk.2).2 l hclos.2 hprec hil
      have hA_avoid : ∀ k ∈ R₀, Disjoint ((fun t => t + k) '' A k)
          (⋃ q ∈ Q₀, (fun p => p + q) '' interior K) := by
        intro k _
        rw [Set.disjoint_left]
        rintro y ⟨t, htAk, rfl⟩ hyQ
        exact missedSet_avoids_UQ_local (Finset.mem_filter.mp htAk.2).1 hyQ
      -- Sum of volumes of A k = ∫⁻ t in interior K, #(Sset t) ≥ (m(X₀) - #Q₀) * volume K
      have hsum_A : ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞) * volume K ≤ ∑ k ∈ R₀, volume (A k) := by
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
        let indA (k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          Set.indicator (A k) fun _ => (1 : ℝ≥0∞)
        have hsum_eq : ∑ k ∈ R₀, volume (A k) = ∫⁻ t, (∑ k ∈ R₀, indA k t) ∂volume := by
          rw [hlint_sum R₀ indA fun k hk => Measurable.indicator measurable_const (hA_meas k hk)]
          refine Finset.sum_congr rfl fun k hk => ?_
          dsimp [indA]
          rw [lintegral_indicator (hA_meas k hk), lintegral_one, Measure.restrict_apply_univ]
        rw [hsum_eq]
        have hLHS_eq : ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞) * volume K =
            ∫⁻ t, Set.indicator (interior K) (fun _ => ((minLights K X₀ - Q₀.card : ℕ) : ℝ≥0∞)) t ∂volume := by
          rw [lintegral_indicator isOpen_interior.measurableSet, lintegral_const,
            Measure.restrict_apply_univ, hK.volume_interior_eq]
        rw [hLHS_eq]
        refine lintegral_mono fun t => ?_
        by_cases htU : t ∈ interior K
        · rw [Set.indicator_of_mem htU]
          have hcard_eq : (∑ k ∈ R₀, indA k t) = ((Sset t).card : ℝ≥0∞) := by
            have h1 : ∀ k ∈ R₀, indA k t = if k ∈ Sset t then (1 : ℝ≥0∞) else 0 := fun k _ => by
              dsimp [indA]; rw [Set.indicator_apply]; simp [A, htU]
            have hsubS : Sset t ⊆ R₀ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsubS, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hcard_eq]
          exact Nat.cast_le.mpr (by have := hcov t htU; omega)
        · rw [Set.indicator_of_notMem htU]; exact zero_le
      have hvol_le := (add_le_add (le_refl _) hsum_A).trans
        (volume_add_pieces_le hK hQ₀ Finset.sdiff_subset A hA_meas (fun _ _ _ h => h.1) hA_disj hA_avoid)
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
  refine ⟨hcore X Q hX hQ ℱ hℱ hord2, ?_⟩
  -- Equality criterion for Q = ∅, X.Nonempty via equality_criterion_of_hereditary_strict!
  intro hQ0 hXne
  subst hQ0
  simp only [Finset.sdiff_empty] at hℱ hord2
  apply equality_criterion_of_hereditary_strict K hK X hX hXne
  · -- Heredity: hbound for every Y ⊆ X
    intro Y hYX
    let ℱY := {f ∈ ℱ | ∃ y ∈ Y, f y = 0}
    have hℱY : IsSufficientFamily K (Y \ ∅) ℱY := by
      simp only [Finset.sdiff_empty]
      refine ⟨fun f hf => ⟨(hℱ.1 f hf.1).1, hf.2⟩, fun v i hiY hall => ?_⟩
      exact hℱ.2 v i (hYX hiY) fun f hfℱ hfi0 => hall f ⟨hfℱ, i, hiY, hfi0⟩ hfi0
    have hordY : OrderCond2 K (Y \ ∅) ℱY := by
      simp only [Finset.sdiff_empty]
      rcases hord2 with ⟨prec, hirr, htrans, htot, hforb⟩
      exact ⟨prec, fun x hx => hirr x (hYX hx),
        fun x hx y hy z hz => htrans x (hYX hx) y (hYX hy) z (hYX hz),
        fun x hx y hy => htot x (hYX hx) y (hYX hy),
        fun i hi j hj k hk hij hjk hik hp hcij hcjk f hf =>
          hforb i (hYX hi) j (hYX hj) k (hYX hk) hij hjk hik hp hcij hcjk f hf.1⟩
    have h1 := hcore Y ∅ (fun y hy => hX (hYX hy)) (Finset.empty_subset Y) ℱY hℱY hordY
    simp only [volumeRatio_empty, Finset.card_empty, Nat.cast_zero, sub_zero, zero_add] at h1
    exact le_trans (le_max_right 0 _) h1
  · -- Strictness on inclusion-minimal Y ⊆ X with a compatible pair!
    intro Y hYX hYmin ⟨i₀, hi₀Y, j₀, hj₀Y, hcomp₀⟩
    rcases hord2 with ⟨prec, hirr, htrans, htot, hforb⟩
    -- WLOG prec i j
    obtain ⟨i, hiY, j, hjY, hij_prec, hcomp_ij⟩ :
        ∃ i ∈ Y, ∃ j ∈ Y, prec i j ∧ Compatible K i j := by
      rcases htot i₀ (hYX hi₀Y) j₀ (hYX hj₀Y) hcomp₀.1 with h | h
      · exact ⟨i₀, hi₀Y, j₀, hj₀Y, h, hcomp₀⟩
      · exact ⟨j₀, hj₀Y, i₀, hi₀Y, h, compatible_symm hcomp₀⟩
    have hij_ne : i ≠ j := hcomp_ij.1
    -- Step 1: Existence of a supporting slack g of K with g i = 0 and g j > 0!
    -- (Otherwise every light at j illuminates i, contradicting m(Y.erase i) < m(Y)!)
    have hg_ex : ∃ g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
        IsSupportingSlack K g ∧ g i = 0 ∧ 0 < g j := by
      -- First show there exists a vector v illuminating j that does NOT illuminate i!
      have hv_sep : ∃ v : EuclideanSpace ℝ (Fin d), Illuminates K v j ∧ ¬ Illuminates K v i := by
        by_contra hall
        push Not at hall
        obtain ⟨V, hVcard, hV⟩ := exists_finset_minLights hK (Y.erase i)
        have hallY : IlluminatesSet K V (Y : Set _) := by
          intro x hx
          have hxY : x ∈ Y := Finset.mem_coe.mp hx
          by_cases hxi : x = i
          · subst hxi
            obtain ⟨v, hvV, hvj⟩ := hV j (Finset.mem_erase.mpr ⟨hij_ne.symm, hjY⟩)
            exact ⟨v, hvV, hall v hvj⟩
          · exact hV x (Finset.mem_erase.mpr ⟨hxi, hxY⟩)
        have hle : minLights K Y ≤ minLights K (Y.erase i) := by
          rw [← hVcard]; exact minLights_le_of_illuminatesSet hallY
        have hlt := hYmin (Y.erase i) (Finset.erase_ssubset hiY)
        omega
      obtain ⟨v, ⟨s, hspos, hsint⟩, hnot_i⟩ := hv_sep
      -- Separate open interior K from the convex ray Ray = {i + r • v | 0 ≤ r}
      let Ray : Set (EuclideanSpace ℝ (Fin d)) := {z | ∃ r : ℝ, 0 ≤ r ∧ z = i + r • v}
      have hRay_conv : Convex ℝ Ray := by
        rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ a b ha hb hab
        refine ⟨a * r₁ + b * r₂, by positivity, ?_⟩
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        have : a • i + b • i = i := by rw [← add_smul, hab, one_smul]
        calc a • i + (a * r₁) • v + (b • i + (b * r₂) • v)
            = (a • i + b • i) + ((a * r₁) • v + (b * r₂) • v) := by abel
          _ = i + ((a * r₁) • v + (b * r₂) • v) := by rw [this]
      have hdisj : Disjoint (interior K) Ray := by
        rw [Set.disjoint_left]
        rintro z hzInt ⟨r, hr0, rfl⟩
        by_cases hr : r = 0
        · rw [hr, zero_smul, add_zero] at hzInt
          exact (hK.frontier_eq_diff ▸ hX (hYX hiY)).2 hzInt
        · exact hnot_i ⟨r, lt_of_le_of_ne hr0 (Ne.symm hr), hzInt⟩
      obtain ⟨f, c, hf_int, hf_ray⟩ :=
        geometric_hahn_banach_open hK.1.interior isOpen_interior hRay_conv hdisj
      -- f z < c on interior K, c ≤ f z on Ray; negate: g(z) = f(i) - f(z) ≥ 0 on K, g(i) = 0!
      have hf_cl : ∀ z ∈ K, f z ≤ c := by
        intro z hz
        rw [← hK.closure_interior_eq] at hz
        have hsub : interior K ⊆ f ⁻¹' Set.Iic c := fun w hw => le_of_lt (hf_int w hw)
        exact (isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr hsub hz
      have hfi_eq : f i = c :=
        le_antisymm (hf_cl i (hK.frontier_subset (hX (hYX hiY)))) (hf_ray i ⟨0, le_rfl, by simp⟩)
      have hfv_nn : 0 ≤ f v := by
        have h1 := hf_ray (i + (1 : ℝ) • v) ⟨1, zero_le_one, rfl⟩
        rw [map_add, one_smul, hfi_eq] at h1; linarith
      let g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => f i - f z
          linear := -f.toLinearMap
          map_vadd' := fun z w => by
            simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, map_add]
            ring }
      have hg_nn : ∀ z ∈ K, 0 ≤ g z := fun z hz => by dsimp [g]; linarith [hf_cl z hz]
      have hgi0 : g i = 0 := by simp [g]
      have hgj_pos : 0 < g j := by
        have h1 : f (j + s • v) < c := hf_int _ hsint
        rw [map_add, map_smul, smul_eq_mul, ← hfi_eq] at h1
        dsimp [g]; nlinarith
      have hg_ne : g.linear ≠ 0 := by
        intro h0
        have h1 := g.map_vadd i (j - i)
        simp only [vadd_eq_add, sub_add_cancel, h0, LinearMap.zero_apply, hgi0, zero_add] at h1
        linarith
      exact ⟨g, ⟨hg_ne, hg_nn, i, hK.frontier_subset (hX (hYX hiY)), hgi0⟩, hgi0, hgj_pos⟩
    obtain ⟨g, hg_sup, hgi0, hgj_pos⟩ := hg_ex
    -- Step 2: Reserve Q_res = {j}, define W_j(t) = missedSet K Y {j} t, and S_j(t) ⊆ W_j(t)
    let Qj : Finset (EuclideanSpace ℝ (Fin d)) := {j}
    let Rj : Finset (EuclideanSpace ℝ (Fin d)) := Y \ Qj
    have hQj_sub : Qj ⊆ Y := Finset.singleton_subset_iff.mpr hjY
    have hincl_Y : ∀ t ∈ interior K, ∀ a ∈ Y, ∀ b ∈ Y, prec a b →
        Illuminates K (t - a) b → ∀ k ∈ Y, Illuminates K (t - b) k → Illuminates K (t - a) k := by
      intro t htU a haY b hbY hab hil_ab k hkY hil_bk
      by_contra hnot_ak
      have hne_ab : a ≠ b := fun h => hirr a (hYX haY) (h ▸ hab)
      have hne_ak : a ≠ k := fun h => hnot_ak (h ▸ illuminates_of_mem_interior htU)
      have hne_bk : b ≠ k := fun h => hnot_ak (h ▸ hil_ab)
      have hcomp_ab : Compatible K a b := ⟨hne_ab, t - a, illuminates_of_mem_interior htU, hil_ab⟩
      have hcomp_bk : Compatible K b k := ⟨hne_bk, t - b, illuminates_of_mem_interior htU, hil_bk⟩
      have hf_ex : ∃ f ∈ ℱ, f k = 0 ∧ f.linear (t - a) ≤ 0 := by
        by_contra hall; push Not at hall
        exact hnot_ak (hℱ.2 (t - a) k (hYX hkY) hall)
      obtain ⟨f, hfℱ, hfk0, hfta_le⟩ := hf_ex
      have hf_sup := (hℱ.1 f hfℱ).1
      have hf_sub : ∀ x y : EuclideanSpace ℝ (Fin d), f.linear (x - y) = f x - f y := fun x y => by
        have h1 := f.map_vadd y (x - y); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
      have hft_le_fa : f t ≤ f a := by rw [hf_sub] at hfta_le; linarith
      have hfb_lt_ft : f b < f t := by
        rcases hil_bk with ⟨s, hspos, hsint⟩
        have hpos : 0 < f (k + s • (t - b)) := supportingSlack_pos_on_interior hf_sup hsint
        have h1 := f.map_vadd k (s • (t - b))
        simp only [vadd_eq_add, map_smul, smul_eq_mul, hfk0, add_zero] at h1
        have h2 : 0 < f.linear (t - b) := by
          have : s * f.linear (t - b) = f (k + s • (t - b)) := by rw [add_comm, ← h1]
          nlinarith
        rw [hf_sub] at h2; linarith
      have hfb_pos : 0 < f b := by
        have hnn : 0 ≤ f b := hf_sup.2.1 b (hK.frontier_subset (hX (hYX hbY)))
        refine lt_of_le_of_ne hnn fun hfb0 => ?_
        rcases hil_ab with ⟨s, hspos, hsint⟩
        have hpos : 0 < f (b + s • (t - a)) := supportingSlack_pos_on_interior hf_sup hsint
        have h1 := f.map_vadd b (s • (t - a))
        simp only [vadd_eq_add, map_smul, smul_eq_mul, ← hfb0, add_zero] at h1
        have : s * f.linear (t - a) = f (b + s • (t - a)) := by rw [add_comm, ← h1]
        nlinarith
      exact hforb a (hYX haY) b (hYX hbY) k (hYX hkY) hne_ab hne_bk hne_ak hab hcomp_ab hcomp_bk
        f hfℱ ⟨hfk0, hfb_pos, lt_of_lt_of_le hfb_lt_ft hft_le_fa⟩
    let Sj (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
      (missedSet K Y Qj t).filter fun k =>
        ∀ l ∈ missedSet K Y Qj t, prec l k → ¬ Illuminates K (t - l) k
    -- Helper: for any t ∈ U and x ∈ W_j(t), ∃ k ∈ Sj(t) such that B_x(t) ⊆ B_k(t) on ALL of Y!
    have hchain_Y : ∀ t ∈ interior K, ∀ x ∈ missedSet K Y Qj t,
        ∃ k ∈ Sj t, ∀ z ∈ Y, Illuminates K (t - x) z → Illuminates K (t - k) z := by
      intro t htU
      suffices ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin d)),
          y ∈ missedSet K Y Qj t →
          ((missedSet K Y Qj t).filter fun l => prec l y).card ≤ m →
          ∃ k ∈ Sj t, ∀ z ∈ Y, Illuminates K (t - y) z → Illuminates K (t - k) z by
        intro x hxW
        exact this (missedSet K Y Qj t).card x hxW (Finset.card_le_card (Finset.filter_subset _ _))
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro y hyW hm
        by_cases hyS : y ∈ Sj t
        · exact ⟨y, hyS, fun _ _ h => h⟩
        · have hex : ∃ l ∈ missedSet K Y Qj t, prec l y ∧ Illuminates K (t - l) y := by
            by_contra hno; push Not at hno
            exact hyS (Finset.mem_filter.mpr ⟨hyW, hno⟩)
          obtain ⟨l, hlW, hly, hl_il_y⟩ := hex
          have hlY : l ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hlW).1).1
          have hyY : y ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyW).1).1
          have hcard_lt : ((missedSet K Y Qj t).filter fun z => prec z l).card <
              ((missedSet K Y Qj t).filter fun z => prec z y).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => ?_, fun hEq => ?_⟩
            · simp only [Finset.mem_filter] at hz ⊢
              have hzY : z ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz.1).1).1
              exact ⟨hz.1, htrans z (hYX hzY) l (hYX hlY) y (hYX hyY) hz.2 hly⟩
            · have hl_in : l ∈ (missedSet K Y Qj t).filter fun z => prec z y :=
                Finset.mem_filter.mpr ⟨hlW, hly⟩
              rw [← hEq] at hl_in
              exact hirr l (hYX hlY) (Finset.mem_filter.mp hl_in).2
          obtain ⟨k, hkS, hk_cov⟩ := ih _ (lt_of_lt_of_le hcard_lt hm) l hlW le_rfl
          exact ⟨k, hkS, fun z hzY hyz => hk_cov z hzY (hincl_Y t htU l hlY y hyY hly hl_il_y z hzY hyz)⟩
    -- Standard lower bound: for all t ∈ U, m(Y) - 1 ≤ #(Sj t)
    have hcov_all : ∀ t ∈ interior K, minLights K Y - 1 ≤ (Sj t).card := by
      intro t htU
      let VS : Finset (EuclideanSpace ℝ (Fin d)) := (Sj t).image fun k => t - k
      have hall : IlluminatesSet K (insert (t - j) VS) (Y : Set _) := by
        intro x hx
        have hxY : x ∈ Y := Finset.mem_coe.mp hx
        by_cases hxj : Illuminates K (t - j) x
        · exact ⟨t - j, Finset.mem_insert_self _ _, hxj⟩
        · have hx_nej : x ≠ j := fun h => hxj (h ▸ illuminates_of_mem_interior htU)
          have hxW : x ∈ missedSet K Y Qj t :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxY, Finset.mem_singleton.not.mpr hx_nej⟩,
              fun q hq => (Finset.mem_singleton.mp hq) ▸ hxj⟩
          obtain ⟨k, hkS, hk_cov⟩ := hchain_Y t htU x hxW
          exact ⟨t - k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkS),
            hk_cov x hxY (illuminates_of_mem_interior htU)⟩
      have hle : minLights K Y ≤ 1 + (Sj t).card := by
        calc
          minLights K Y ≤ (insert (t - j) VS).card := minLights_le_of_illuminatesSet hall
          _ ≤ VS.card + 1 := Finset.card_insert_le _ _
          _ ≤ (Sj t).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = 1 + (Sj t).card := Nat.add_comm _ _
      omega
    -- Nonempty open set O ⊆ interior K where #(Sj t) ≥ m(Y)!
    let O : Set (EuclideanSpace ℝ (Fin d)) :=
      interior K ∩ {t | Illuminates K (t - i) j} ∩ {t | g.linear (t - j) < 0}
    have hO_open : IsOpen O := by
      have hcont_g : Continuous (fun t : EuclideanSpace ℝ (Fin d) => g.linear (t - j)) :=
        g.linear.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
      exact (isOpen_interior.inter ((isOpen_illuminates j).preimage (continuous_id.sub continuous_const))).inter
        (isOpen_lt hcont_g continuous_const)
    have hO_ne : O.Nonempty := by
      rcases hcomp_ij.2 with ⟨v, ⟨s₁, hs₁, hv₁⟩, ⟨s₂, hs₂, hv₂⟩⟩
      have hg_sub : ∀ a b : EuclideanSpace ℝ (Fin d), g.linear (a - b) = g a - g b := fun a b => by
        have h1 := g.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
      set ε₀ : ℝ := min s₁ (g j / (2 * (|g.linear v| + 1)))
      have hε₀_pos : 0 < ε₀ := lt_min hs₁ (div_pos hgj_pos (by positivity))
      have hε₀_le : ε₀ ≤ s₁ := min_le_left _ _
      let t₀ : EuclideanSpace ℝ (Fin d) := i + ε₀ • v
      have ht₀_int : t₀ ∈ interior K :=
        illuminates_mono hK.1 (hK.frontier_subset (hX (hYX hiY))) hs₁ hv₁ hε₀_pos hε₀_le
      have ht₀_il_j : Illuminates K (t₀ - i) j := by
        refine ⟨s₂ / ε₀, div_pos hs₂ hε₀_pos, ?_⟩
        have : j + (s₂ / ε₀) • (t₀ - i) = j + s₂ • v := by
          dsimp [t₀]; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (ne_of_gt hε₀_pos)]
        rwa [this]
      have ht₀_neg : g.linear (t₀ - j) < 0 := by
        have h1 : t₀ - j = (i - j) + ε₀ • v := by dsimp [t₀]; abel
        rw [h1, map_add, map_smul, smul_eq_mul, hg_sub, hgi0, zero_sub]
        have h2 : ε₀ * g.linear v ≤ ε₀ * |g.linear v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε₀_pos)
        have h3 : ε₀ * (|g.linear v| + 1) ≤ g j / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|g.linear v| + 1))).mp
            (min_le_right s₁ (g j / (2 * (|g.linear v| + 1))))
          linarith
        have h4 : ε₀ * |g.linear v| ≤ g j / 2 := by nlinarith
        linarith
      exact ⟨t₀, ⟨ht₀_int, ht₀_il_j⟩, ht₀_neg⟩
    have hcov_O : ∀ t ∈ O, minLights K Y ≤ (Sj t).card := by
      rintro t ⟨⟨htU, hil_ij⟩, hgt_neg⟩
      -- Show i ∈ missedSet K Y Qj t (since g i = 0 and g.linear (t - j) < 0!)
      have hi_not_il : ¬ Illuminates K (t - j) i := by
        rintro ⟨s, hspos, hsint⟩
        change g.linear (t - j) < 0 at hgt_neg
        have hpos : 0 < g (i + s • (t - j)) := supportingSlack_pos_on_interior hg_sup hsint
        have h1 := g.map_vadd i (s • (t - j))
        simp only [vadd_eq_add, map_smul, smul_eq_mul, hgi0, add_zero] at h1
        have : s * g.linear (t - j) = g (i + s • (t - j)) := by rw [add_comm, ← h1]
        nlinarith
      have hiW : i ∈ missedSet K Y Qj t :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiY, Finset.mem_singleton.not.mpr hij_ne⟩,
          fun q hq => (Finset.mem_singleton.mp hq) ▸ hi_not_il⟩
      obtain ⟨k₀, hk₀S, hk₀_cov⟩ := hchain_Y t htU i hiW
      let VS : Finset (EuclideanSpace ℝ (Fin d)) := (Sj t).image fun k => t - k
      have hall : IlluminatesSet K VS (Y : Set _) := by
        intro x hx
        have hxY : x ∈ Y := Finset.mem_coe.mp hx
        by_cases hxj : Illuminates K (t - j) x
        · -- Since prec i j and t - i illuminates j, t - i illuminates x, hence t - k₀ illuminates x!
          have hix : Illuminates K (t - i) x := hincl_Y t htU i hiY j hjY hij_prec hil_ij x hxY hxj
          exact ⟨t - k₀, Finset.mem_image_of_mem _ hk₀S, hk₀_cov x hxY hix⟩
        · have hx_nej : x ≠ j := fun h => hxj (h ▸ illuminates_of_mem_interior htU)
          have hxW : x ∈ missedSet K Y Qj t :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxY, Finset.mem_singleton.not.mpr hx_nej⟩,
              fun q hq => (Finset.mem_singleton.mp hq) ▸ hxj⟩
          obtain ⟨k, hkS, hk_cov⟩ := hchain_Y t htU x hxW
          exact ⟨t - k, Finset.mem_image_of_mem _ hkS,
            hk_cov x hxY (illuminates_of_mem_interior htU)⟩
      exact (minLights_le_of_illuminatesSet hall).trans Finset.card_image_le
    -- Pieces A k = {t ∈ interior K | k ∈ Sj t}
    let A (k : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
      {t ∈ interior K | k ∈ Sj t}
    have hA_meas : ∀ k ∈ Rj, MeasurableSet (A k) := by
      intro k _
      have heq : A k = interior K ∩ {t | k ∈ missedSet K Y Qj t} ∩
          ⋂ l ∈ Rj.filter (fun l => prec l k),
            ({t | l ∉ missedSet K Y Qj t} ∪ {t | ¬ Illuminates K (t - l) k}) := by
        ext t
        simp only [A, Sj, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨htU, hkW, hno⟩
          refine ⟨⟨htU, hkW⟩, fun l ⟨_, hlk⟩ => ?_⟩
          by_cases hlW : l ∈ missedSet K Y Qj t
          · exact Or.inr (hno l hlW hlk)
          · exact Or.inl hlW
        · rintro ⟨⟨htU, hkW⟩, hcond⟩
          refine ⟨htU, hkW, fun l hlW hlk => ?_⟩
          rcases hcond l ⟨(Finset.mem_filter.mp hlW).1, hlk⟩ with hnotW | hnotIl
          · exact absurd hlW hnotW
          · exact hnotIl
      rw [heq]
      exact (isOpen_interior.measurableSet.inter (measurableSet_mem_missedSet K Y Qj k)).inter
        (MeasurableSet.biInter (Rj.filter _).countable_toSet fun l _ =>
          (measurableSet_mem_missedSet K Y Qj l).compl.union
            ((isOpen_illuminates k).measurableSet.preimage (measurable_sub_const l)).compl)
    have hA_disj : ∀ k ∈ Rj, ∀ l ∈ Rj, k ≠ l →
        Disjoint ((fun t => t + k) '' A k) ((fun t => t + l) '' A l) := by
      intro k hkR l hlR hkl
      rw [Set.disjoint_left]
      rintro y ⟨t, htAk, rfl⟩ ⟨s, hsAl, hts⟩
      have hclos := missedSet_collision_closure_local hK (fun y hy => hX (hYX hy))
        (Finset.mem_filter.mp htAk.2).1 (Finset.mem_filter.mp hsAl.2).1 hts.symm
      have hkX : k ∈ X := hYX (Finset.mem_sdiff.mp hkR).1
      have hlX : l ∈ X := hYX (Finset.mem_sdiff.mp hlR).1
      rcases htot k hkX l hlX hkl with hprec | hprec
      · have hil : Illuminates K (s - k) l := ⟨1, zero_lt_one, by
          dsimp only at hts
          have : l + (1 : ℝ) • (s - k) = t := by
            rw [one_smul]; calc l + (s - k) = (s + l) - k := by abel
              _ = (t + k) - k := by rw [hts]
              _ = t := by abel
          rw [this]; exact htAk.1⟩
        exact (Finset.mem_filter.mp hsAl.2).2 k hclos.1 hprec hil
      · have hil : Illuminates K (t - l) k := ⟨1, zero_lt_one, by
          dsimp only at hts
          have : k + (1 : ℝ) • (t - l) = s := by
            rw [one_smul]; calc k + (t - l) = (t + k) - l := by abel
              _ = (s + l) - l := by rw [← hts]
              _ = s := by abel
          rw [this]; exact hsAl.1⟩
        exact (Finset.mem_filter.mp htAk.2).2 l hclos.2 hprec hil
    have hA_avoid : ∀ k ∈ Rj, Disjoint ((fun t => t + k) '' A k)
        (⋃ q ∈ Qj, (fun p => p + q) '' interior K) := by
      intro k _
      rw [Set.disjoint_left]
      rintro y ⟨t, htAk, rfl⟩ hyQ
      exact missedSet_avoids_UQ_local (Finset.mem_filter.mp htAk.2).1 hyQ
    -- Strict volume inequality: volume K + (m(Y) - 1) * volume K + volume O ≤ volume (translateUnion K Y)
    have hY_mpos : 1 ≤ minLights K Y := by
      have hlt := hYmin ∅ (Finset.empty_ssubset.mpr ⟨i, hiY⟩)
      rw [minLights_empty] at hlt; omega
    have hsum_A : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) * volume K + volume O ≤ ∑ k ∈ Rj, volume (A k) := by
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
      let indA (k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        Set.indicator (A k) fun _ => (1 : ℝ≥0∞)
      have hsum_eq : ∑ k ∈ Rj, volume (A k) = ∫⁻ t, (∑ k ∈ Rj, indA k t) ∂volume := by
        rw [hlint_sum Rj indA fun k hk => Measurable.indicator measurable_const (hA_meas k hk)]
        refine Finset.sum_congr rfl fun k hk => ?_
        dsimp [indA]
        rw [lintegral_indicator (hA_meas k hk), lintegral_one, Measure.restrict_apply_univ]
      rw [hsum_eq]
      let fLow : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        Set.indicator (interior K) (fun _ => ((minLights K Y - 1 : ℕ) : ℝ≥0∞)) +
        Set.indicator O (fun _ => (1 : ℝ≥0∞))
      have hLHS_eq : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) * volume K + volume O = ∫⁻ t, fLow t ∂volume := by
        dsimp [fLow]
        rw [lintegral_add_left (Measurable.indicator measurable_const isOpen_interior.measurableSet),
          lintegral_indicator isOpen_interior.measurableSet, lintegral_const,
          Measure.restrict_apply_univ, hK.volume_interior_eq,
          lintegral_indicator hO_open.measurableSet, lintegral_one, Measure.restrict_apply_univ]
      rw [hLHS_eq]
      refine lintegral_mono fun t => ?_
      dsimp [fLow]
      by_cases htU : t ∈ interior K
      · have hcard_eq : (∑ k ∈ Rj, indA k t) = ((Sj t).card : ℝ≥0∞) := by
          have h1 : ∀ k ∈ Rj, indA k t = if k ∈ Sj t then (1 : ℝ≥0∞) else 0 := fun k _ => by
            dsimp [indA]; rw [Set.indicator_apply]; simp [A, htU]
          have hsubS : Sj t ⊆ Rj := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsubS, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_eq, Set.indicator_of_mem htU]
        by_cases htO : t ∈ O
        · rw [Set.indicator_of_mem htO]
          have hle := hcov_O t htO
          have h1 : ((minLights K Y - 1 : ℕ) : ℝ≥0∞) + 1 = (minLights K Y : ℝ≥0∞) := by
            norm_cast; exact Nat.sub_add_cancel hY_mpos
          rw [h1]; exact Nat.cast_le.mpr hle
        · rw [Set.indicator_of_notMem htO, add_zero]
          exact Nat.cast_le.mpr (hcov_all t htU)
      · have htnotO : t ∉ O := fun h => htU h.1.1
        rw [Set.indicator_of_notMem htU, Set.indicator_of_notMem htnotO, add_zero]
        exact zero_le
    have hvol_le := (add_le_add (le_refl _) hsum_A).trans
      (volume_add_pieces_le hK hQj_sub Finset.sdiff_subset A hA_meas (fun _ _ _ h => h.1) hA_disj hA_avoid)
    have hQj_vol : volume (translateUnion K Qj) = volume K := by
      simp [translateUnion, Qj, image_add_right]
    rw [hQj_vol] at hvol_le
    have hfinY : volume (translateUnion K Y) ≠ ⊤ :=
      ne_of_lt (Y.isCompact_biUnion fun x _ =>
        hK.2.1.image (continuous_id.add continuous_const)).measure_lt_top
    have hfinO : volume O ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h => interior_subset h.1.1) hK.volume_lt_top)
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
    unfold volumeRatio
    have hpos := hK.volume_toReal_pos
    rw [lt_div_iff₀ hpos]
    linarith

/-! ### Facet-slack sufficiency for full-dimensional polytopes (tilting proof, H-representation) -/

/-- Every point `y ∉ K` outside a full-dimensional polytope `K = conv S` (`d ≥ 1`) is strictly
separated from `K` by some facet slack `f` (`IsFacetSlack K f` and `f y < 0`). -/
private lemma exists_facetSlack_neg_of_notMem
    (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hPoly : IsPolytope K) (hInt : (interior K).Nonempty)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ K) :
    ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, IsFacetSlack K f ∧ f y < 0 := by
  have hK : IsConvexBody K := isConvexBody_of_isPolytope hPoly hInt
  rcases hPoly with ⟨S, rfl⟩
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨p₀, hp₀⟩ := hInt
  -- Predicate for valid separating supporting functionals of K from y
  let Valid (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : Prop :=
    f.linear ≠ 0 ∧ (∀ z ∈ K, 0 ≤ f z) ∧ f y < 0 ∧ (∃ x ∈ K, f x = 0)
  have hValid_ex : ∃ f, Valid f := by
    obtain ⟨g, c, hgy, hgK⟩ := geometric_hahn_banach_point_closed hK.1 hK.isClosed hy
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have : K = ∅ := by simp [K, h]
      rw [this] at hp₀; simp at hp₀
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := S.exists_min_image g hSne
    have hx₀K : x₀ ∈ K := subset_convexHull ℝ _ hx₀S
    have hgx₀_gt : g y < g x₀ := lt_trans hgy (hgK x₀ hx₀K)
    let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
      { toFun := fun z => g z - g x₀
        linear := g.toLinearMap
        map_vadd' := fun z v => by
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, map_add]; ring }
    have hf_nn : ∀ z ∈ K, 0 ≤ f z := by
      intro z hz
      dsimp only [K] at hz
      rw [convexHull_eq] at hz
      rcases hz with ⟨ι, t, w, pts, hw0, hw1, hpts, hcm⟩
      have hz_eq : ∑ i ∈ t, w i • pts i = z := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hw1]
      dsimp [f]
      rw [← hz_eq, map_sum]
      calc 0 ≤ ∑ i ∈ t, w i * (g (pts i) - g x₀) :=
            Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (by linarith [hx₀_min _ (hpts i hi)])
        _ = (∑ i ∈ t, w i * g (pts i)) - (∑ i ∈ t, w i) * g x₀ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ i ∈ t, g (w i • pts i)) - g x₀ := by
            rw [hw1, one_mul]; congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have hf_ne : f.linear ≠ 0 := by
      intro h0
      have h1 : g (x₀ - y) = 0 := by
        change f.linear (x₀ - y) = 0; rw [h0]; rfl
      rw [map_sub] at h1; linarith
    exact ⟨f, hf_ne, hf_nn, by dsimp [f]; linarith, x₀, hx₀K, by simp [f]⟩
  -- Every valid f has finrank (vectorSpan {z ∈ K | f z = 0}) ≤ d - 1
  have hdim_le : ∀ f, Valid f →
      Module.finrank ℝ (vectorSpan ℝ {z ∈ K | f z = 0}) + 1 ≤ d := by
    intro f hf
    have hlt : Module.finrank ℝ (vectorSpan ℝ {z ∈ K | f z = 0}) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      apply Submodule.finrank_lt
      intro htop
      -- If vectorSpan = ⊤, then f.linear vanishes everywhere, contradicting hf.1!
      apply hf.1
      ext v
      change f.linear v = 0
      have hv : v ∈ vectorSpan ℝ {z ∈ K | f z = 0} := htop.symm ▸ Submodule.mem_top
      rw [vectorSpan_def] at hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨a, ha, b, hb, rfl⟩
        have h1 := f.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1
        change f.linear (a - b) = 0; linarith [ha.2, hb.2]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
    rw [finrank_euclideanSpace_fin] at hlt
    omega
  -- Maximize finrank (vectorSpan {z ∈ K | f z = 0}) among Valid f!
  let dims : Finset ℕ := (Finset.range d).filter fun r =>
    ∃ f, Valid f ∧ Module.finrank ℝ (vectorSpan ℝ {z ∈ K | f z = 0}) = r
  have hdims_ne : dims.Nonempty := by
    obtain ⟨f, hf⟩ := hValid_ex
    have hle := hdim_le f hf
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), f, hf, rfl⟩⟩
  obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := dims.exists_max_image id hdims_ne
  obtain ⟨f, hfValid, hfr⟩ := (Finset.mem_filter.mp hrmax_mem).2
  set F : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ K | f z = 0}
  have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
    have hle : Module.finrank ℝ (vectorSpan ℝ F) + 1 ≤ d := hdim_le f hfValid
    by_contra hne
    have hfr' : Module.finrank ℝ (vectorSpan ℝ F) = rmax := hfr
    have hlt : rmax + 1 < d := by omega
    -- Tilt f to increase finrank of zero set!
    obtain ⟨x₀, hx₀K, hfx₀⟩ := hfValid.2.2.2
    have hx₀F : x₀ ∈ F := ⟨hx₀K, hfx₀⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := vectorSpan ℝ F ⊔ (ℝ ∙ (y - x₀))
    have hW_dim : Module.finrank ℝ W < d := by
      dsimp only [W]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (ℝ ∙ (y - x₀))
      have h2 : Module.finrank ℝ (ℝ ∙ (y - x₀)) ≤ 1 := by
        by_cases hyx : y - x₀ = 0
        · rw [hyx, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton hyx]
      omega
    have hW_ne_top : W ≠ ⊤ := fun h => by
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hW_dim; exact lt_irrefl d hW_dim
    have hW_orth_pos : 0 < Module.finrank ℝ (Wᗮ) := by
      have := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin] at this; omega
    obtain ⟨⟨n₀, hn₀_orth⟩, hn₀_ne⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Wᗮ)).mp hW_orth_pos
    have hn₀ : n₀ ≠ 0 := fun h => hn₀_ne (Subtype.ext h)
    -- Some s ∈ S must have ⟨n₀, s - x₀⟩ ≠ 0 (since K = conv S has nonempty interior!)
    have hs_ne0 : ∃ s ∈ S, inner ℝ n₀ (s - x₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hconst : ∀ z ∈ K, inner ℝ n₀ (z - x₀) = 0 := by
        intro z hz
        dsimp only [K] at hz
        rw [convexHull_eq] at hz
        rcases hz with ⟨ι, t, w, pts, _, hw1, hpts, hcm⟩
        have hz_eq : ∑ i ∈ t, w i • pts i = z := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hw1]
        have hdiff : z - x₀ = ∑ i ∈ t, w i • (pts i - x₀) := by
          rw [← hz_eq]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        rw [hdiff, inner_sum]
        exact Finset.sum_eq_zero fun i hi => by rw [inner_smul_right, hall _ (hpts i hi), mul_zero]
      obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
      have hn_norm : 0 < ‖n₀‖ := norm_pos_iff.mpr hn₀
      have hmem : p₀ + (r / (2 * ‖n₀‖)) • n₀ ∈ K := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖n₀‖) * ‖n₀‖ = r / 2 := by field_simp
        rw [this]; linarith))
      have h1 := hconst p₀ (interior_subset hp₀)
      have h2 := hconst _ hmem
      have h3 : (p₀ + (r / (2 * ‖n₀‖)) • n₀) - x₀ = (p₀ - x₀) + (r / (2 * ‖n₀‖)) • n₀ := by abel
      rw [h3, inner_add_right, h1, zero_add, inner_smul_right] at h2
      have hnn_pos : 0 < inner ℝ n₀ n₀ := real_inner_self_pos.mpr hn₀
      nlinarith [div_pos hrpos (mul_pos (by norm_num : (0 : ℝ) < 2) hn_norm)]
    obtain ⟨s₀, hs₀S, hs₀_ne⟩ := hs_ne0
    let n : EuclideanSpace ℝ (Fin d) := if inner ℝ n₀ (s₀ - x₀) < 0 then n₀ else -n₀
    have hn_orth : n ∈ Wᗮ := by
      dsimp [n]; split_ifs
      · exact hn₀_orth
      · exact Submodule.neg_mem _ hn₀_orth
    have hs₀_neg : inner ℝ n (s₀ - x₀) < 0 := by
      dsimp [n]; split_ifs with h
      · exact h
      · rw [inner_neg_left]; exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hs₀_ne))
    let g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
      { toFun := fun z => inner ℝ n (z - x₀)
        linear := (innerSL ℝ n).toLinearMap
        map_vadd' := fun z v => by
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
          rw [add_sub_assoc, inner_add_right] }
    have hg_F : ∀ z ∈ F, g z = 0 := fun z hz => by
      change inner ℝ n (z - x₀) = 0
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hz hx₀F)) hn_orth
    have hg_y : g y = 0 := by
      change inner ℝ n (y - x₀) = 0
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hn_orth
    let Sneg : Finset (EuclideanSpace ℝ (Fin d)) := S.filter fun s => g s < 0
    have hSneg_ne : Sneg.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀S, hs₀_neg⟩⟩
    obtain ⟨sstar, hsstar_mem, hsstar_min⟩ := Sneg.exists_min_image (fun s => f s / (-g s)) hSneg_ne
    have hsstar_S : sstar ∈ S := (Finset.mem_filter.mp hsstar_mem).1
    have hsstar_g : g sstar < 0 := (Finset.mem_filter.mp hsstar_mem).2
    have hsstar_notF : sstar ∉ F := fun h => by rw [hg_F sstar h] at hsstar_g; exact lt_irrefl 0 hsstar_g
    have hsstar_fpos : 0 < f sstar :=
      lt_of_le_of_ne (hfValid.2.1 sstar (subset_convexHull ℝ _ hsstar_S))
        (Ne.symm fun h0 => hsstar_notF ⟨subset_convexHull ℝ _ hsstar_S, h0⟩)
    let lam : ℝ := f sstar / (-g sstar)
    have hlam_pos : 0 < lam := div_pos hsstar_fpos (by linarith)
    let f₁ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
      { toFun := fun z => f z + lam * g z
        linear := f.linear + lam • g.linear
        map_vadd' := fun z v => by
          simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          have h1 := f.map_vadd z v; have h2 := g.map_vadd z v
          simp only [vadd_eq_add] at h1 h2; rw [h1, h2]; ring }
    have hf₁S : ∀ s ∈ S, 0 ≤ f₁ s := by
      intro s hs
      by_cases hneg : g s < 0
      · have hle := hsstar_min s (Finset.mem_filter.mpr ⟨hs, hneg⟩)
        have hmul := (le_div_iff₀ (by linarith : 0 < -g s)).mp hle
        change 0 ≤ f s + lam * g s
        dsimp only [lam]; linarith
      · push Not at hneg
        change 0 ≤ f s + lam * g s
        linarith [hfValid.2.1 s (subset_convexHull ℝ _ hs), mul_nonneg (le_of_lt hlam_pos) hneg]
    have hf₁_nn : ∀ z ∈ K, 0 ≤ f₁ z := by
      intro z hz
      dsimp only [K] at hz
      rw [convexHull_eq] at hz
      rcases hz with ⟨ι, t, w, pts, hw0, hw1, hpts, hcm⟩
      have hz_eq : ∑ i ∈ t, w i • pts i = z := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hw1]
      rw [← hz_eq]
      have hbase : ∀ x : EuclideanSpace ℝ (Fin d), f₁ x = f₁.linear x + f₁ 0 := fun x => by
        have := f₁.map_vadd 0 x; simpa [vadd_eq_add] using this
      calc 0 ≤ ∑ i ∈ t, w i * f₁ (pts i) :=
            Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hf₁S _ (hpts i hi))
        _ = f₁ (∑ i ∈ t, w i • pts i) := by
            rw [hbase]
            calc ∑ i ∈ t, w i * f₁ (pts i)
                = ∑ i ∈ t, w i * (f₁.linear (pts i) + f₁ 0) :=
                  Finset.sum_congr rfl fun i _ => by rw [hbase (pts i)]
              _ = (∑ i ∈ t, w i * f₁.linear (pts i)) + (∑ i ∈ t, w i) * f₁ 0 := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
              _ = f₁.linear (∑ i ∈ t, w i • pts i) + f₁ 0 := by
                  rw [hw1, one_mul, map_sum]
                  congr 1; refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have hf₁_y : f₁ y < 0 := by dsimp [f₁]; rw [hg_y, mul_zero, add_zero]; exact hfValid.2.2.1
    have hf₁_x₀ : f₁ x₀ = 0 := by dsimp [f₁]; rw [hfx₀, hg_F x₀ hx₀F, mul_zero, add_zero]
    have hf₁_ne : f₁.linear ≠ 0 := by
      intro h0
      have h1 := f₁.map_vadd x₀ (y - x₀)
      simp only [vadd_eq_add, sub_add_cancel, h0, LinearMap.zero_apply, hf₁_x₀, zero_add] at h1
      linarith
    have hf₁_valid : Valid f₁ := ⟨hf₁_ne, hf₁_nn, hf₁_y, x₀, hx₀K, hf₁_x₀⟩
    let F₁ : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ K | f₁ z = 0}
    have hF_sub_F₁ : F ⊆ F₁ := fun z hz => ⟨hz.1, by dsimp [f₁]; rw [hz.2, hg_F z hz, mul_zero, add_zero]⟩
    have hsstar_F₁ : sstar ∈ F₁ := by
      refine ⟨subset_convexHull ℝ _ hsstar_S, ?_⟩
      dsimp [f₁, lam]
      have hne_g : g sstar ≠ 0 := ne_of_lt hsstar_g
      field_simp; ring
    have hsstar_not_span : sstar - x₀ ∉ vectorSpan ℝ F := by
      intro hin
      have hf_zero : ∀ u ∈ vectorSpan ℝ F, f.linear u = 0 := by
        intro u hu
        rw [vectorSpan_def] at hu
        induction hu using Submodule.span_induction with
        | mem v hv =>
          rcases hv with ⟨a, ha, b, hb, rfl⟩
          have h1 := f.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1
          change f.linear (a - b) = 0; linarith [ha.2, hb.2]
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
      have h0 := hf_zero (sstar - x₀) hin
      have h1 := f.map_vadd x₀ (sstar - x₀)
      simp only [vadd_eq_add, sub_add_cancel, hfx₀, add_zero] at h1
      linarith
    have hdim_gt : rmax < Module.finrank ℝ (vectorSpan ℝ F₁) := by
      rw [← hfr']
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (vectorSpan_mono ℝ hF_sub_F₁) fun hEq => ?_
      exact hsstar_not_span (hEq ▸ vsub_mem_vectorSpan ℝ hsstar_F₁ (hF_sub_F₁ hx₀F))
    have hdim1_lt_d : Module.finrank ℝ (vectorSpan ℝ F₁) < d := by
      have : Module.finrank ℝ (vectorSpan ℝ F₁) + 1 ≤ d := hdim_le f₁ hf₁_valid
      omega
    have hmem1 : Module.finrank ℝ (vectorSpan ℝ F₁) ∈ dims :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdim1_lt_d, f₁, hf₁_valid, rfl⟩
    have hle1 := hrmax_max _ hmem1
    dsimp [id] at hle1; omega
  have hF_ne_K : F ≠ K := fun hEq => by
    have hp₀F : p₀ ∈ F := hEq ▸ interior_subset hp₀
    have hpos : 0 < f p₀ := supportingSlack_pos_on_interior
      ⟨hfValid.1, hfValid.2.1, hfValid.2.2.2⟩ hp₀
    linarith [hp₀F.2]
  have hf_sup : IsSupportingSlack K f := ⟨hfValid.1, hfValid.2.1, hfValid.2.2.2⟩
  refine ⟨f, ⟨hf_sup, fun _ h => h.1, ?_, hF_ne_K, ⟨f, hf_sup, rfl⟩, hF_dim⟩, hfValid.2.2.1⟩
  obtain ⟨x₀, hx₀K, hfx₀⟩ := hfValid.2.2.2
  exact ⟨x₀, hx₀K, hfx₀⟩

/-- For any full-dimensional polytope `K` (`d ≥ 1`) and finite `R ⊆ K`, the family of facet slacks
of `K` vanishing at some point of `R` is sufficient for `R`. -/
theorem isSufficientFamily_facetSlacks
    (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hPoly : IsPolytope K) (hInt : (interior K).Nonempty)
    (R : Finset (EuclideanSpace ℝ (Fin d))) (hRK : (R : Set _) ⊆ K) :
    IsSufficientFamily K R {f | IsFacetSlack K f ∧ ∃ z ∈ R, f z = 0} := by
  have hK : IsConvexBody K := isConvexBody_of_isPolytope hPoly hInt
  rcases hPoly with ⟨S, rfl⟩
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  refine ⟨fun f hf => ⟨hf.1.1, hf.2⟩, fun v i hiR hall => ?_⟩
  -- Every facet F = {z ∈ K | f z = 0} is uniquely determined by T = S.filter (· ∈ F) ∈ S.powerset!
  -- And any two facet slacks with the same facet F are positive scalar multiples of each other!
  have hfacet_unique : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      IsFacetSlack K f₁ → IsFacetSlack K f₂ →
      {z ∈ K | f₁ z = 0} = {z ∈ K | f₂ z = 0} →
      ∃ c : ℝ, 0 < c ∧ ∀ z, f₂ z = c * f₁ z := by
    intro f₁ f₂ hf₁ hf₂ hFeq
    set F := {z ∈ K | f₁ z = 0}
    obtain ⟨x₀, hx₀F⟩ := hf₁.2.2.1
    obtain ⟨p₀, hp₀⟩ := hInt
    have hf₁p : 0 < f₁ p₀ := supportingSlack_pos_on_interior hf₁.1 hp₀
    have hf₂p : 0 < f₂ p₀ := supportingSlack_pos_on_interior hf₂.1 hp₀
    let c : ℝ := f₂ p₀ / f₁ p₀
    have hc_pos : 0 < c := div_pos hf₂p hf₁p
    refine ⟨c, hc_pos, fun z => ?_⟩
    -- vectorSpan ℝ F has codimension 1, and p₀ - x₀ ∉ vectorSpan ℝ F, so vectorSpan F ⊔ ℝ ∙ (p₀ - x₀) = ⊤!
    have hp₀_not : p₀ - x₀ ∉ vectorSpan ℝ F := by
      intro hin
      have hzero : ∀ u ∈ vectorSpan ℝ F, f₁.linear u = 0 := by
        intro u hu
        rw [vectorSpan_def] at hu
        induction hu using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨a, ha, b, hb, rfl⟩
          have h1 := f₁.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1
          change f₁.linear (a - b) = 0; linarith [ha.2, hb.2]
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
      have h0 := hzero (p₀ - x₀) hin
      have h1 := f₁.map_vadd x₀ (p₀ - x₀); simp only [vadd_eq_add, sub_add_cancel, hx₀F.2, add_zero] at h1
      linarith
    have hdisj : Disjoint (vectorSpan ℝ F) (ℝ ∙ (p₀ - x₀)) := by
      rw [Submodule.disjoint_def]
      intro u hu1 hu2
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      by_cases hr : r = 0
      · simp [hr]
      · exfalso; exact hp₀_not (by
          have := Submodule.smul_mem (vectorSpan ℝ F) r⁻¹ hu1
          rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this)
    have htop : vectorSpan ℝ F ⊔ (ℝ ∙ (p₀ - x₀)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_euclideanSpace_fin]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (ℝ ∙ (p₀ - x₀))
      have hp₀_ne : p₀ - x₀ ≠ 0 := fun h => hp₀_not (h ▸ Submodule.zero_mem _)
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hp₀_ne,
        hf₁.2.2.2.2.2] at hadd
      exact hadd
    have hf₁_span : ∀ v ∈ vectorSpan ℝ F, f₁.linear v = 0 := by
      intro v hv
      rw [vectorSpan_def] at hv
      induction hv using Submodule.span_induction with
      | mem a ha =>
        rcases ha with ⟨p, hp, q, hq, rfl⟩
        have h1 := f₁.map_vadd q (p - q); simp only [vadd_eq_add, sub_add_cancel] at h1
        change f₁.linear (p - q) = 0; linarith [hp.2, hq.2]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
    have hf₂_span : ∀ v ∈ vectorSpan ℝ F, f₂.linear v = 0 := by
      intro v hv
      rw [vectorSpan_def] at hv
      induction hv using Submodule.span_induction with
      | mem a ha =>
        rcases ha with ⟨p, hp, q, hq, rfl⟩
        have h1 := f₂.map_vadd q (p - q); simp only [vadd_eq_add, sub_add_cancel] at h1
        have hp2 : f₂ p = 0 := (show p ∈ {z ∈ K | f₂ z = 0} by rw [← hFeq]; exact hp).2
        have hq2 : f₂ q = 0 := (show q ∈ {z ∈ K | f₂ z = 0} by rw [← hFeq]; exact hq).2
        change f₂.linear (p - q) = 0; linarith
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
    have hmem : z - x₀ ∈ vectorSpan ℝ F ⊔ (ℝ ∙ (p₀ - x₀)) := htop.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huw⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hf₁_u : f₁.linear u = 0 := hf₁_span u hu
    have hf₂_u : f₂.linear u = 0 := hf₂_span u hu
    have hx₀_f2 : f₂ x₀ = 0 := (show x₀ ∈ {z ∈ K | f₂ z = 0} by rw [← hFeq]; exact hx₀F).2
    have hfz1 : f₁ z = t * f₁ p₀ := by
      have h1 := f₁.map_vadd x₀ (z - x₀)
      have h2 := f₁.map_vadd x₀ (p₀ - x₀)
      simp only [vadd_eq_add, sub_add_cancel, hx₀F.2, add_zero] at h1 h2
      rw [h1, ← huw, map_add, hf₁_u, zero_add, map_smul, smul_eq_mul, ← h2]
    have hfz2 : f₂ z = t * f₂ p₀ := by
      have h1 := f₂.map_vadd x₀ (z - x₀)
      have h2 := f₂.map_vadd x₀ (p₀ - x₀)
      simp only [vadd_eq_add, sub_add_cancel, hx₀_f2, add_zero] at h1 h2
      rw [h1, ← huw, map_add, hf₂_u, zero_add, map_smul, smul_eq_mul, ← h2]
    rw [hfz1, hfz2]; dsimp [c]; field_simp
  -- Pick one representative facet slack for each facet-vertex subset T ∈ S.powerset
  let FacetSets : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    S.powerset.filter fun T => ∃ f, IsFacetSlack K f ∧ {z ∈ K | f z = 0} = convexHull ℝ (T : Set _)
  have hex_rep : ∀ T ∈ FacetSets, ∃ f, IsFacetSlack K f ∧ {z ∈ K | f z = 0} = convexHull ℝ (T : Set _) :=
    fun _ hT => (Finset.mem_filter.mp hT).2
  choose rep hrep_fac hrep_eq using hex_rep
  -- Every facet slack f is a positive scalar multiple of rep T for some T ∈ FacetSets!
  have hcover_rep : ∀ f, IsFacetSlack K f →
      ∃ (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T ∈ FacetSets) (c : ℝ),
        0 < c ∧ ∀ z, f z = c * rep T hT z := by
    intro f hf
    -- F = {z ∈ K | f z = 0} = convexHull ℝ (S.filter (· ∈ F))!
    let F := {z ∈ K | f z = 0}
    have hF_conv : F = convexHull ℝ ((S.filter fun x => x ∈ F : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
      -- Standard exposed face = conv (S ∩ F)
      apply le_antisymm
      · intro z hz
        have hzK : z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := hz.1
        rw [convexHull_eq] at hzK
        rcases hzK with ⟨ι, t, w, pts, hw0, hw1, hpts, hcm⟩
        have hz_eq : ∑ j ∈ t, w j • pts j = z := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hw1]
        let t' := t.filter fun j => 0 < w j
        have hw1' : ∑ j ∈ t', w j = 1 := by
          calc ∑ j ∈ t', w j = ∑ j ∈ t, w j := Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' => by
                have : ¬ 0 < w j := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
                linarith [hw0 j hj]
            _ = 1 := hw1
        have hz_eq' : ∑ j ∈ t', w j • pts j = z := by
          rw [← hz_eq]; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' => ?_
          have : ¬ 0 < w j := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
          have : w j = 0 := by linarith [hw0 j hj]
          simp [this]
        have hbase : ∀ x : EuclideanSpace ℝ (Fin d), f x = f.linear x + f 0 := fun x => by
          have := f.map_vadd 0 x; simpa [vadd_eq_add] using this
        have hf_sum : ∑ j ∈ t', w j * f (pts j) = 0 := by
          have h1 : f z = ∑ j ∈ t', w j * f (pts j) := by
            rw [← hz_eq', hbase]
            calc f.linear (∑ j ∈ t', w j • pts j) + f 0
                = (∑ j ∈ t', w j * f.linear (pts j)) + (∑ j ∈ t', w j) * f 0 := by
                  rw [hw1', one_mul, map_sum]; congr 1
                  refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
              _ = ∑ j ∈ t', w j * (f.linear (pts j) + f 0) := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
              _ = ∑ j ∈ t', w j * f (pts j) :=
                  Finset.sum_congr rfl fun j _ => by rw [← hbase (pts j)]
          linarith [hz.2]
        rw [← hz_eq']
        refine (convex_convexHull ℝ _).sum_mem (fun j hj => hw0 j (Finset.mem_filter.mp hj).1) hw1' fun j hj => ?_
        have hjt : j ∈ t := (Finset.mem_filter.mp hj).1
        have hwj : 0 < w j := (Finset.mem_filter.mp hj).2
        have hptS : pts j ∈ S := Finset.mem_coe.mp (hpts j hjt)
        have hptK : pts j ∈ K := subset_convexHull ℝ _ hptS
        have hterm0 : w j * f (pts j) = 0 := by
          have hle := Finset.single_le_sum
            (fun l hl => mul_nonneg (hw0 l (Finset.mem_filter.mp hl).1)
              (hf.1.2.1 _ (subset_convexHull ℝ _ (hpts l (Finset.mem_filter.mp hl).1)))) hj
          have hnn := mul_nonneg (le_of_lt hwj) (hf.1.2.1 _ hptK)
          linarith
        have hfj0 : f (pts j) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwj)
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hptS, hptK, hfj0⟩))
      · refine convexHull_min (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) ?_
        intro x hx y hy a b ha hb hab
        refine ⟨hK.1 hx.1 hy.1 ha hb hab, ?_⟩
        have hbase : ∀ u : EuclideanSpace ℝ (Fin d), f u = f.linear u + f 0 := fun u => by
          have := f.map_vadd 0 u; simpa [vadd_eq_add] using this
        have h1 : f (a • x + b • y) = a * f x + b * f y := by
          rw [hbase, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hbase x, hbase y]
          have : a * f 0 + b * f 0 = f 0 := by rw [← add_mul, hab, one_mul]
          linarith
        rw [h1, hx.2, hy.2]; ring
    let T := S.filter fun x => x ∈ F
    have hT : T ∈ FacetSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), f, hf, hF_conv⟩
    obtain ⟨c, hcpos, hceq⟩ := hfacet_unique (rep T hT) f (hrep_fac T hT) hf ((hrep_eq T hT).trans hF_conv.symm)
    exact ⟨T, hT, c, hcpos, hceq⟩
  -- For each T ∈ FacetSets, either rep T i > 0 or (rep T i = 0 ∧ (rep T).linear v > 0)!
  have hrep_step : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T ∈ FacetSets),
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → 0 < rep T hT (i + s • v) := by
    intro T hT
    have hnn : 0 ≤ rep T hT i := (hrep_fac T hT).1.2.1 i (hRK hiR)
    have hlin : ∀ s : ℝ, rep T hT (i + s • v) = rep T hT i + s * (rep T hT).linear v := fun s => by
      have h1 := (rep T hT).map_vadd i (s • v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
      rw [add_comm, h1, add_comm]
    by_cases hi0 : rep T hT i = 0
    · have hpos_lin : 0 < (rep T hT).linear v :=
        hall (rep T hT) ⟨hrep_fac T hT, i, hiR, hi0⟩ hi0
      refine ⟨1, zero_lt_one, fun s hs _ => ?_⟩
      rw [hlin s, hi0, zero_add]; exact mul_pos hs hpos_lin
    · have hpos_i : 0 < rep T hT i := lt_of_le_of_ne hnn (Ne.symm hi0)
      refine ⟨rep T hT i / (2 * (|(rep T hT).linear v| + 1)), div_pos hpos_i (by positivity),
        fun s hs hsle => ?_⟩
      rw [hlin s]
      have h1 : s * (|(rep T hT).linear v| + 1) ≤ rep T hT i / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|(rep T hT).linear v| + 1))).mp hsle
        linarith
      have h2 : -(s * |(rep T hT).linear v|) ≤ s * (rep T hT).linear v := by
        have := neg_abs_le ((rep T hT).linear v)
        nlinarith
      nlinarith
  choose sT hsT_pos hsT_ok using hrep_step
  -- Take s > 0 smaller than 1 and all finitely many sT T hT!
  let sMin : ℝ := FacetSets.attach.fold min (1 : ℝ) (fun T => sT T.1 T.2)
  have hsMin_pos : 0 < sMin := by
    have hfold : ∀ (A : Finset {T // T ∈ FacetSets}), 0 < A.fold min (1 : ℝ) (fun T => sT T.1 T.2) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]; exact lt_min (hsT_pos a.1 a.2) ih
    exact hfold FacetSets.attach
  have hsMin_le : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T ∈ FacetSets),
      sMin ≤ sT T hT := by
    intro T hT
    have hfold : ∀ (A : Finset {T // T ∈ FacetSets}) (x : {T // T ∈ FacetSets}),
        x ∈ A → A.fold min (1 : ℝ) (fun T => sT T.1 T.2) ≤ sT x.1 x.2 := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro x hx; exact absurd hx (Finset.notMem_empty x)
      | @insert a s ha ih =>
        intro x hx; rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih x hxs)
    exact hfold FacetSets.attach ⟨T, hT⟩ (Finset.mem_attach _ _)
  -- The open set O = ⋂ T ∈ FacetSets, {z | 0 < rep T z} contains i + sMin • v and lies in K!
  let O : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ T ∈ FacetSets.attach, {z | 0 < rep T.1 T.2 z}
  have hO_open : IsOpen O :=
    isOpen_biInter_finset fun T _ => by
      have hcont : Continuous (rep T.1 T.2) := by
        have : (rep T.1 T.2 : EuclideanSpace ℝ (Fin d) → ℝ) = fun z => (rep T.1 T.2).linear z + rep T.1 T.2 0 := by
          ext z; have := (rep T.1 T.2).map_vadd 0 z; simpa [vadd_eq_add] using this
        rw [this]; exact (rep T.1 T.2).linear.continuous_of_finiteDimensional.add continuous_const
      exact isOpen_lt continuous_const hcont
  have hO_mem : i + sMin • v ∈ O :=
    Set.mem_iInter₂.mpr fun T _ => hsT_ok T.1 T.2 sMin hsMin_pos (hsMin_le T.1 T.2)
  have hO_sub_K : O ⊆ K := by
    intro y hyO
    by_contra hnotK
    obtain ⟨f, hf_fac, hfy_neg⟩ := exists_facetSlack_neg_of_notMem hd ⟨S, rfl⟩ hInt hnotK
    obtain ⟨T, hT, c, hcpos, hceq⟩ := hcover_rep f hf_fac
    have hpos : 0 < rep T hT y := Set.mem_iInter₂.mp hyO ⟨T, hT⟩ (Finset.mem_attach _ _)
    rw [hceq y] at hfy_neg
    nlinarith
  exact ⟨sMin, hsMin_pos, mem_interior.mpr ⟨O, hO_sub_K, hO_open, hO_mem⟩⟩

/-- Proof of Corollary 1.8 (`threelevel`, first part). -/
theorem corollary_1_8_comparable_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsRLevelPolytope 3 K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ Set.extremePoints ℝ K) (hQ : Q ⊆ X)
    (hcomp : ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, Compatible K x y →
      closedCompatNbhd K (X \ Q) x ⊆ closedCompatNbhd K (X \ Q) y ∨
        closedCompatNbhd K (X \ Q) y ⊆ closedCompatNbhd K (X \ Q) x) :
    volumeRatio K Q + max 0 ((minLights K X : ℝ) - (Q.card : ℝ)) ≤ volumeRatio K X := by
  have hKbody : IsConvexBody K := isConvexBody_of_isPolytope hK.1 hK.2.1
  have hXf : (X : Set _) ⊆ frontier K := hX.trans (hKbody.extremePoints_subset_frontier hd)
  let R := X \ Q
  let ℱ := {f | IsFacetSlack K f ∧ ∃ z ∈ R, f z = 0}
  have hℱ : IsSufficientFamily K R ℱ :=
    isSufficientFamily_facetSlacks hd hK.1 hK.2.1 R (fun x hx => (hX (Finset.mem_sdiff.mp hx).1).1)
  -- Order R by decreasing cardinality of closedCompatNbhd K R x, tie-broken by equivFin
  let eR : ↥R ≃ Fin R.card := R.equivFin
  let idx (x : EuclideanSpace ℝ (Fin d)) : ℕ := if h : x ∈ R then (eR ⟨x, h⟩).1 else 0
  let prec (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
    (closedCompatNbhd K R y).card < (closedCompatNbhd K R x).card ∨
    ((closedCompatNbhd K R y).card = (closedCompatNbhd K R x).card ∧ idx x < idx y)
  have hord2 : OrderCond2 K R ℱ := by
    refine ⟨prec, ?_, ?_, ?_, ?_⟩
    · intro x _; dsimp [prec]; omega
    · intro x _ y _ z _ hxy hyz
      dsimp [prec] at hxy hyz ⊢
      rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩ <;> omega
    · intro x hx y hy hne
      dsimp [prec]
      have hidx_ne : idx x ≠ idx y := by
        simp only [idx, hx, hy, ↓reduceDIte]
        intro h; exact hne (congrArg Subtype.val (eR.injective (Fin.ext h)))
      omega
    · intro i hi j hj k hk hij hjk hik hprec hcij hcjk f hf ⟨hfk0, hfjpos, hfjlti⟩
      -- By closed-neighborhood comparability and card (N j) ≤ card (N i), N j ⊆ N i, so Compatible K i k!
      have hcard_le : (closedCompatNbhd K R j).card ≤ (closedCompatNbhd K R i).card := by
        dsimp [prec] at hprec; omega
      have hNj_sub_Ni : closedCompatNbhd K R j ⊆ closedCompatNbhd K R i := by
        rcases hcomp i hi j hj hcij with hsub | hsub
        · exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm.subset
        · exact hsub
      have hk_in_Nj : k ∈ closedCompatNbhd K R j :=
        Finset.mem_filter.mpr ⟨hk, Or.inr hcjk⟩
      have hk_in_Ni : k ∈ closedCompatNbhd K R i := hNj_sub_Ni hk_in_Nj
      have hcik : Compatible K i k :=
        (Finset.mem_filter.mp hk_in_Ni).2.resolve_left hik.symm
      -- f takes 3 distinct values 0 = f k < f j < f i on extremePoints ℝ K, and K is 3-level!
      have hiE : i ∈ Set.extremePoints ℝ K := hX (Finset.mem_sdiff.mp hi).1
      have hjE : j ∈ Set.extremePoints ℝ K := hX (Finset.mem_sdiff.mp hj).1
      have hkE : k ∈ Set.extremePoints ℝ K := hX (Finset.mem_sdiff.mp hk).1
      have h3vals : ({f k, f j, f i} : Set ℝ) ⊆ f '' Set.extremePoints ℝ K := by
        intro r hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨k, hkE, rfl⟩
        · exact ⟨j, hjE, rfl⟩
        · exact ⟨i, hiE, rfl⟩
      have hfin_img : (f '' Set.extremePoints ℝ K).Finite := by
        rcases hK.1 with ⟨S, rfl⟩
        exact (S.finite_toSet.subset extremePoints_convexHull_subset).image f
      have h3card : ({f k, f j, f i} : Set ℝ).ncard = 3 := by
        have hne1 : f k ≠ f j := by linarith
        have hne2 : f k ≠ f i := by linarith
        have hne3 : f j ≠ f i := by linarith
        rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
          Set.ncard_insert_of_notMem (by simp [hne3]), Set.ncard_singleton]
      have hImg_eq : f '' Set.extremePoints ℝ K = {f k, f j, f i} := by
        have hle3 : (f '' Set.extremePoints ℝ K).ncard ≤ 3 := hK.2.2 f hf.1
        have heq_card : ({f k, f j, f i} : Set ℝ).ncard = (f '' Set.extremePoints ℝ K).ncard :=
          le_antisymm (Set.ncard_le_ncard h3vals hfin_img) (h3card ▸ hle3)
        exact (Set.eq_of_subset_of_ncard_le h3vals (by omega) hfin_img).symm
      -- Hence every vertex v ∈ extremePoints ℝ K has f v ≤ f i, so f z ≤ f i on all of K!
      have hmax_K : ∀ z ∈ K, f z ≤ f i := by
        rcases hK.1 with ⟨S, rfl⟩
        have hKeq : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
            convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := by
          have hcompS : IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
            S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
          have hkm := closure_convexHull_extremePoints hcompS (convex_convexHull ℝ _)
          have hfinE : (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite :=
            S.finite_toSet.subset extremePoints_convexHull_subset
          have hclE : closure (convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))) =
              convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :=
            (hfinE.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq
          exact hkm.symm.trans hclE
        intro z hz
        rw [hKeq, convexHull_eq] at hz
        rcases hz with ⟨ι, t, w, pts, hw0, hw1, hpts, hcm⟩
        have hz_eq : ∑ m ∈ t, w m • pts m = z := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hw1]
        have hbase : ∀ x : EuclideanSpace ℝ (Fin d), f x = f.linear x + f 0 := fun x => by
          have := f.map_vadd 0 x; simpa [vadd_eq_add] using this
        have hf_sum : f z = ∑ m ∈ t, w m * f (pts m) := by
          rw [← hz_eq, hbase]
          calc f.linear (∑ m ∈ t, w m • pts m) + f 0
              = (∑ m ∈ t, w m * f.linear (pts m)) + (∑ m ∈ t, w m) * f 0 := by
                rw [hw1, one_mul, map_sum]; congr 1
                refine Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul]
            _ = ∑ m ∈ t, w m * (f.linear (pts m) + f 0) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            _ = ∑ m ∈ t, w m * f (pts m) :=
                Finset.sum_congr rfl fun m _ => by rw [← hbase (pts m)]
        rw [hf_sum]
        calc ∑ m ∈ t, w m * f (pts m)
            ≤ ∑ m ∈ t, w m * f i := Finset.sum_le_sum fun m hm => by
              apply mul_le_mul_of_nonneg_left _ (hw0 m hm)
              have hmem : f (pts m) ∈ ({f k, f j, f i} : Set ℝ) :=
                hImg_eq ▸ ⟨pts m, hpts m hm, rfl⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h | h | h <;> linarith
          _ = f i := by rw [← Finset.sum_mul, hw1, one_mul]
      -- Therefore k and i are Antipodal K, contradicting hcik!
      have hant_ki : Antipodal K k i := by
        refine ⟨hkE.1, hiE.1, f.linear, fun z hz => ?_, ?_⟩
        · have hsub : ∀ a b : EuclideanSpace ℝ (Fin d), f.linear a - f.linear b = f a - f b := fun a b => by
            have h1 := f.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1
            rw [← map_sub]; linarith
          have h1 := hsub z k
          have h2 := hsub i z
          constructor <;> linarith [hf.1.1.2.1 z hz, hmax_K z hz]
        · have h1 := f.map_vadd k (i - k); simp only [vadd_eq_add, sub_add_cancel] at h1
          rw [map_sub] at h1; linarith
      exact (not_compatible_iff_antipodal hKbody hiE.1 hkE.1 hik).mpr (antipodal_symm hant_ki) hcik
  exact (theorem_1_7_cond2_proof hd K hKbody X Q hXf hQ ℱ hℱ hord2).1

/-- Proof of Corollary 1.8 (`threelevel`, second part). -/
theorem corollary_1_8_cliques_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsRLevelPolytope 3 K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ Set.extremePoints ℝ K) (hQ : Q ⊆ X)
    (hQant : PairwiseAntipodal K Q)
    (hcliques : IsDisjointUnionOfCliques K (X \ Q)) :
    (minLights K X : ℝ) ≤ volumeRatio K X := by
  have hKbody : IsConvexBody K := isConvexBody_of_isPolytope hK.1 hK.2.1
  have hcomp : ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, Compatible K x y →
      closedCompatNbhd K (X \ Q) x ⊆ closedCompatNbhd K (X \ Q) y ∨
        closedCompatNbhd K (X \ Q) y ⊆ closedCompatNbhd K (X \ Q) x := by
    rcases hcliques with ⟨cls, hcls⟩
    intro x hx y hy hxy
    left
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzR, rfl | hxz⟩
    · exact Finset.mem_filter.mpr ⟨hzR, Or.inr (compatible_symm hxy)⟩
    · refine Finset.mem_filter.mpr ⟨hzR, ?_⟩
      by_cases hzy : z = y
      · exact Or.inl hzy
      · right
        rw [hcls y hy z hzR (Ne.symm hzy)]
        have h1 := (hcls x hx y hy hxy.1).mp hxy
        have h2 := (hcls x hx z hzR hxz.1).mp hxz
        exact h1.symm.trans h2
  have h1 := corollary_1_8_comparable_proof hd K hK X Q hX hQ hcomp
  have hVQ : volumeRatio K Q = (Q.card : ℝ) :=
    volumeRatio_antipodal_eq_card hKbody (fun q hq => (hX (hQ hq)).1) hQant
  rw [hVQ] at h1
  linarith [le_max_right (0 : ℝ) ((minLights K X : ℝ) - (Q.card : ℝ))]

/-- Proof of Theorem 1.6 (`binary`). -/
theorem theorem_1_6_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (hℱ : IsSufficientFamily K X ℱ)
    (h2 : ∀ f ∈ ℱ, (f '' (X : Set _)).ncard ≤ 2) :
    (minLights K X : ℝ) ≤ volumeRatio K X ∧
      ((minLights K X : ℝ) = volumeRatio K X ↔ PairwiseAntipodal K X) := by
  by_cases hXempty : X = ∅
  · subst hXempty
    simp [minLights_empty, volumeRatio_empty, PairwiseAntipodal]
  · have hXne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hXempty
    have hXK : (X : Set _) ⊆ K := fun x hx => hK.frontier_subset (hX hx)
    -- OrderCond2 holds trivially for any strict total order on X, since no f ∈ ℱ takes 3 values on X!
    let eX : ↥X ≃ Fin X.card := X.equivFin
    let prec (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
      ∃ hx : x ∈ X, ∃ hy : y ∈ X, (eX ⟨x, hx⟩).1 < (eX ⟨y, hy⟩).1
    have hord2 : OrderCond2 K (X \ ∅) ℱ := by
      simp only [Finset.sdiff_empty]
      refine ⟨prec, fun x _ ⟨_, _, h⟩ => Nat.lt_irrefl _ h,
        fun x _ y _ z _ ⟨hx, hy, h1⟩ ⟨_, hz, h2⟩ => ⟨hx, hz, lt_trans h1 h2⟩,
        fun x hx y hy hne => ?_,
        fun i hi j hj k hk _ _ _ _ _ _ f hf ⟨hfk0, hfjpos, hfjlti⟩ => ?_⟩
      · have hne_v : (eX ⟨x, hx⟩).1 ≠ (eX ⟨y, hy⟩).1 := fun h =>
          hne (congrArg Subtype.val (eX.injective (Fin.ext h)))
        rcases lt_or_gt_of_ne hne_v with h | h
        · exact Or.inl ⟨hx, hy, h⟩
        · exact Or.inr ⟨hy, hx, h⟩
      · have h3sub : ({f k, f j, f i} : Set ℝ) ⊆ f '' (X : Set _) := by
          intro r hr
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨k, hk, rfl⟩
          · exact ⟨j, hj, rfl⟩
          · exact ⟨i, hi, rfl⟩
        have h3card : ({f k, f j, f i} : Set ℝ).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [show f k ≠ f j by linarith, show f k ≠ f i by linarith]),
            Set.ncard_insert_of_notMem (by simp [show f j ≠ f i by linarith]), Set.ncard_singleton]
        have hle := Set.ncard_le_ncard h3sub (X.finite_toSet.image f)
        have h2f := h2 f hf
        omega
    have hℱ' : IsSufficientFamily K (X \ ∅) ℱ := by simpa using hℱ
    have h17 := theorem_1_7_cond2_proof hd K hK X ∅ hX (Finset.empty_subset X) ℱ hℱ' hord2
    have hbound : (minLights K X : ℝ) ≤ volumeRatio K X := by
      have h1 := h17.1
      simp only [volumeRatio_empty, Finset.card_empty, Nat.cast_zero, sub_zero, zero_add] at h1
      exact le_trans (le_max_right 0 _) h1
    refine ⟨hbound, ?_⟩
    rw [h17.2 rfl hXne]
    set P : Finset (EuclideanSpace ℝ (Fin d)) := hullVertices X
    have hPsub : P ⊆ X := Finset.filter_subset _ _
    constructor
    · rintro ⟨hPant, _⟩
      -- Show X = P!
      have hX_sub_P : X ⊆ P := by
        intro x hxX
        -- Write x as a positive-weight convex combination of points of P
        have hK_X : convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d))) =
            convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) := by
          have hcomp : IsCompact (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) :=
            X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
          have hkm := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
          have hfinE : (Set.extremePoints ℝ (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d))))).Finite :=
            X.finite_toSet.subset extremePoints_convexHull_subset
          have hclE : closure (convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))))) =
              convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d))))) :=
            (hfinE.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq
          rw [coe_hullVertices, ← hclE, hkm]
        have hxPconv : x ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) :=
          hK_X ▸ subset_convexHull ℝ _ hxX
        rw [convexHull_eq] at hxPconv
        rcases hxPconv with ⟨ι, t, w, pts, hw0, hw1, hpts, hcm⟩
        have hx_eq : ∑ m ∈ t, w m • pts m = x := by rw [← hcm, t.centerMass_eq_of_sum_1 pts hw1]
        let t' := t.filter fun m => 0 < w m
        have ht'_ne : t'.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
          have : ∑ m ∈ t, w m = 0 := Finset.sum_eq_zero fun m hm => by
            have : ¬ 0 < w m := fun hp => by
              have : m ∈ t' := Finset.mem_filter.mpr ⟨hm, hp⟩; rw [h] at this; exact Finset.notMem_empty m this
            linarith [hw0 m hm]
          linarith
        have hw1' : ∑ m ∈ t', w m = 1 := by
          calc ∑ m ∈ t', w m = ∑ m ∈ t, w m := Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm' => by
                have : ¬ 0 < w m := fun hp => hm' (Finset.mem_filter.mpr ⟨hm, hp⟩)
                linarith [hw0 m hm]
            _ = 1 := hw1
        have hx_eq' : ∑ m ∈ t', w m • pts m = x := by
          rw [← hx_eq]; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm' => ?_
          have : ¬ 0 < w m := fun hp => hm' (Finset.mem_filter.mpr ⟨hm, hp⟩)
          have : w m = 0 := by linarith [hw0 m hm]
          simp [this]
        -- For every f ∈ ℱ, f takes ≤ 2 values on X, so f(x) = ∑_{m ∈ t'} w_m f(pts m) forces f constant on pts '' t'!
        have hf_const : ∀ f ∈ ℱ, ∀ m ∈ t', f (pts m) = f x := by
          intro f hf m hm
          have hbase : ∀ u : EuclideanSpace ℝ (Fin d), f u = f.linear u + f 0 := fun u => by
            have := f.map_vadd 0 u; simpa [vadd_eq_add] using this
          have hfx_sum : f x = ∑ l ∈ t', w l * f (pts l) := by
            rw [← hx_eq', hbase]
            calc f.linear (∑ l ∈ t', w l • pts l) + f 0
                = (∑ l ∈ t', w l * f.linear (pts l)) + (∑ l ∈ t', w l) * f 0 := by
                  rw [hw1', one_mul, map_sum]; congr 1
                  refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
              _ = ∑ l ∈ t', w l * (f.linear (pts l) + f 0) := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
              _ = ∑ l ∈ t', w l * f (pts l) :=
                  Finset.sum_congr rfl fun l _ => by rw [← hbase (pts l)]
          -- Either f x is the min of f '' X or the max of f '' X (since #(f '' X) ≤ 2)!
          have hmin_or_max : (∀ y ∈ X, f x ≤ f y) ∨ (∀ y ∈ X, f y ≤ f x) := by
            by_contra hboth
            push Not at hboth
            obtain ⟨⟨y₁, hy₁X, hlt1⟩, ⟨y₂, hy₂X, hlt2⟩⟩ := hboth
            have h3sub : ({f y₁, f x, f y₂} : Set ℝ) ⊆ f '' (X : Set _) := by
              intro r hr; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨y₁, hy₁X, rfl⟩
              · exact ⟨x, hxX, rfl⟩
              · exact ⟨y₂, hy₂X, rfl⟩
            have h3card : ({f y₁, f x, f y₂} : Set ℝ).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [show f y₁ ≠ f x by linarith, show f y₁ ≠ f y₂ by linarith]),
                Set.ncard_insert_of_notMem (by simp [show f x ≠ f y₂ by linarith]), Set.ncard_singleton]
            have hle := Set.ncard_le_ncard h3sub (X.finite_toSet.image f)
            have h2f := h2 f hf
            omega
          have hwm_pos : 0 < w m := (Finset.mem_filter.mp hm).2
          rcases hmin_or_max with hmin | hmax
          · by_contra hne
            have hlt : f x < f (pts m) := lt_of_le_of_ne (hmin _ (hPsub (hpts m (Finset.mem_filter.mp hm).1))) (Ne.symm hne)
            have hsum_gt : ∑ l ∈ t', w l * f x < ∑ l ∈ t', w l * f (pts l) :=
              Finset.sum_lt_sum (fun l hl => mul_le_mul_of_nonneg_left
                (hmin _ (hPsub (hpts l (Finset.mem_filter.mp hl).1))) (le_of_lt (Finset.mem_filter.mp hl).2))
                ⟨m, hm, mul_lt_mul_of_pos_left hlt hwm_pos⟩
            rw [← Finset.sum_mul, hw1', one_mul] at hsum_gt
            linarith
          · by_contra hne
            have hlt : f (pts m) < f x := lt_of_le_of_ne (hmax _ (hPsub (hpts m (Finset.mem_filter.mp hm).1))) hne
            have hsum_lt : ∑ l ∈ t', w l * f (pts l) < ∑ l ∈ t', w l * f x :=
              Finset.sum_lt_sum (fun l hl => mul_le_mul_of_nonneg_left
                (hmax _ (hPsub (hpts l (Finset.mem_filter.mp hl).1))) (le_of_lt (Finset.mem_filter.mp hl).2))
                ⟨m, hm, mul_lt_mul_of_pos_left hlt hwm_pos⟩
            rw [← Finset.sum_mul, hw1', one_mul] at hsum_lt
            linarith
        -- All pts m (m ∈ t') must be EQUAL (else two distinct points of P share the same vanishing slacks, hence Compatible!)
        obtain ⟨m₀, hm₀⟩ := ht'_ne
        have hall_eq : ∀ m ∈ t', pts m = pts m₀ := by
          intro m hm
          by_contra hne
          have hp1 : pts m ∈ P := Finset.mem_coe.mp (hpts m (Finset.mem_filter.mp hm).1)
          have hp2 : pts m₀ ∈ P := Finset.mem_coe.mp (hpts m₀ (Finset.mem_filter.mp hm₀).1)
          obtain ⟨q₀, hq₀⟩ := hK.2.2
          let v := q₀ - pts m
          have hv1 : Illuminates K v (pts m) := illuminates_of_mem_interior hq₀
          have hv2 : Illuminates K v (pts m₀) := by
            apply hℱ.2 v (pts m₀) (hPsub hp2)
            intro f hf hfp2
            have hfp1 : f (pts m) = 0 := by rw [hf_const f hf m hm, ← hf_const f hf m₀ hm₀, hfp2]
            rcases hv1 with ⟨s, hspos, hsint⟩
            have hpos : 0 < f (pts m + s • v) := supportingSlack_pos_on_interior (hℱ.1 f hf).1 hsint
            have h1 := f.map_vadd (pts m) (s • v)
            simp only [vadd_eq_add, map_smul, smul_eq_mul, hfp1, add_zero] at h1
            have : s * f.linear v = f (pts m + s • v) := by rw [add_comm, ← h1]
            nlinarith
          have hcomp : Compatible K (pts m) (pts m₀) := ⟨hne, v, hv1, hv2⟩
          exact (not_compatible_iff_antipodal hK (hXK (hPsub hp1)) (hXK (hPsub hp2)) hne).mpr
            (hPant _ hp1 _ hp2 hne) hcomp
        have hx_eq_p0 : x = pts m₀ := by
          rw [← hx_eq']
          calc ∑ m ∈ t', w m • pts m = ∑ m ∈ t', w m • pts m₀ :=
                Finset.sum_congr rfl fun m hm => by rw [hall_eq m hm]
            _ = (∑ m ∈ t', w m) • pts m₀ := Finset.sum_smul.symm
            _ = pts m₀ := by rw [hw1', one_smul]
        rw [hx_eq_p0]
        exact Finset.mem_coe.mp (hpts m₀ (Finset.mem_filter.mp hm₀).1)
      have hXP : X = P := Finset.Subset.antisymm hX_sub_P hPsub
      rwa [hXP]
    · intro hXant
      -- PairwiseAntipodal K X implies P = X (every x ∈ X is an extreme point of conv X!)
      have hX_eq_P : P = X := by
        apply Finset.Subset.antisymm hPsub
        intro x hxX
        have hx_ext : x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set _)) := by
          refine ⟨subset_convexHull ℝ _ hxX, fun a ha b hb hopen => ?_⟩
          by_cases hsing : X.erase x = ∅
          · have hXsub : X ⊆ {x} := fun z hz => by
              by_contra hne
              have : z ∈ X.erase x := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hz⟩
              rw [hsing] at this; exact Finset.notMem_empty z this
            have ha1 : a ∈ convexHull ℝ ({x} : Set _) := convexHull_mono (by exact_mod_cast hXsub) ha
            simpa [convexHull_singleton] using ha1
          · have hex_l : ∀ z ∈ X.erase x, ∃ ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
                (∀ w ∈ K, ℓ z ≤ ℓ w ∧ ℓ w ≤ ℓ x) ∧ ℓ z < ℓ x := fun z hz =>
              (hXant z (Finset.mem_of_mem_erase hz) x hxX (Finset.ne_of_mem_erase hz)).2.2
            choose ℓz hℓz_bound hℓz_lt using hex_l
            let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := ∑ z ∈ (X.erase x).attach, ℓz z.1 z.2
            have hℓ_le : ∀ w ∈ K, ℓ w ≤ ℓ x := fun w hw => by
              simp only [ℓ, LinearMap.sum_apply]
              exact Finset.sum_le_sum fun z _ => (hℓz_bound z.1 z.2 w hw).2
            have hℓ_strict : ∀ z ∈ X.erase x, ℓ z < ℓ x := fun z hz => by
              simp only [ℓ, LinearMap.sum_apply]
              exact Finset.sum_lt_sum (fun w _ => (hℓz_bound w.1 w.2 z (hXK (Finset.mem_of_mem_erase hz))).2)
                ⟨⟨z, hz⟩, Finset.mem_attach _ _, hℓz_lt z hz⟩
            rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
            have hconvK : convexHull ℝ (X : Set _) ⊆ K := convexHull_min hXK hK.1
            have hsum : s * ℓ a + t * ℓ b = ℓ x := by
              have := congrArg ℓ hcomb; simpa [map_add, map_smul, smul_eq_mul] using this
            have hℓa_eq : ℓ a = ℓ x := by
              have ha_le := hℓ_le a (hconvK ha)
              have hb_le := hℓ_le b (hconvK hb)
              by_contra hne
              have h1 : 0 < s * (ℓ x - ℓ a) := mul_pos hs (sub_pos.mpr (lt_of_le_of_ne ha_le hne))
              have h2 : 0 ≤ t * (ℓ x - ℓ b) := mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hb_le)
              have h3 : s * (ℓ x - ℓ a) + t * (ℓ x - ℓ b) = 0 := by
                have h4 : (s + t) * ℓ x = ℓ x := by rw [hst, one_mul]
                linarith
              linarith
            rw [convexHull_eq] at ha
            rcases ha with ⟨ι, u, wt, pts, hwt0, hwt1, hpts, hcm⟩
            have ha_eq : ∑ i ∈ u, wt i • pts i = a := by rw [← hcm, u.centerMass_eq_of_sum_1 pts hwt1]
            have hsum_a : ∑ i ∈ u, wt i * ℓ (pts i) = ℓ x := by
              rw [← hℓa_eq, ← ha_eq, map_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
            have hall_x : ∀ i ∈ u, wt i • pts i = wt i • x := by
              intro i hi
              by_cases hwi : wt i = 0
              · simp [hwi]
              · have hpos : 0 < wt i := lt_of_le_of_ne (hwt0 i hi) (Ne.symm hwi)
                have hle_all : ∀ j ∈ u, wt j * ℓ (pts j) ≤ wt j * ℓ x := fun j hj =>
                  mul_le_mul_of_nonneg_left (hℓ_le _ (hXK (hpts j hj))) (hwt0 j hj)
                have heq_i : wt i * ℓ (pts i) = wt i * ℓ x := by
                  by_contra hne
                  have hsum_lt : ∑ j ∈ u, wt j * ℓ (pts j) < ∑ j ∈ u, wt j * ℓ x :=
                    Finset.sum_lt_sum hle_all ⟨i, hi, lt_of_le_of_ne (hle_all i hi) hne⟩
                  rw [← Finset.sum_mul, hwt1, one_mul] at hsum_lt; linarith
                have hℓi : ℓ (pts i) = ℓ x := (mul_eq_mul_left_iff.mp heq_i).resolve_right (ne_of_gt hpos)
                have hpt_x : pts i = x := by
                  by_contra hne
                  linarith [hℓ_strict (pts i) (Finset.mem_erase.mpr ⟨hne, hpts i hi⟩)]
                rw [hpt_x]
            rw [← ha_eq, Finset.sum_congr rfl hall_x, ← Finset.sum_smul, hwt1, one_smul]
        exact Finset.mem_coe.mp (coe_hullVertices X ▸ hx_ext)
      rw [hX_eq_P]
      exact ⟨hXant, rfl⟩

end HadwigerThreeClasses
