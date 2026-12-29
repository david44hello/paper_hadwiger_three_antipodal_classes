-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Prelims

/-!
# Measure Domination Properties and Finite-to-Measure Transfer (Section 2.2)

Proves:
- Reference-measure invariance of `measureUnionMass`,
- `measureUnionMass_antipodal_eq_card` (disjoint open translates ⇒ `V_μ(Q) = #Q`),
- `measureUnionMass_normalizedVolume` (`V_μ(X) = V(X)` for normalized volume on `K`),
- **Lemma 2.1 (`lemma_2_1_transfer`):** Variable-weight finite-to-measure transfer via
  rational-span integer boxes `G_N`.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped ENNReal Classical

variable {d : ℕ}

private lemma isProbabilityMeasure_translateMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (translateMeasure μ x) := by
  refine ⟨?_⟩
  unfold translateMeasure
  rw [Measure.map_apply (measurable_add_const x) MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma measure_finset_sum_apply {α : Type*}
    (s : Finset α) (f : α → Measure (EuclideanSpace ℝ (Fin d)))
    (t : Set (EuclideanSpace ℝ (Fin d))) :
    (∑ a ∈ s, f a) t = ∑ a ∈ s, f a t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma ae_ball_finset {α : Type*}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (s : Finset α)
    (P : α → EuclideanSpace ℝ (Fin d) → Prop)
    (h : ∀ a ∈ s, ∀ᵐ y ∂ν, P a y) :
    ∀ᵐ y ∂ν, ∀ a ∈ s, P a y := by
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ ha => absurd ha (Finset.notMem_empty _)
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    filter_upwards [h1, h2] with y hy1 hy2 b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hy1
    · exact hy2 b hbs

private lemma isFiniteMeasure_sum_translateMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasure (∑ x ∈ X, translateMeasure μ x) := by
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  refine ENNReal.sum_lt_top.mpr fun x _ => ?_
  have := isProbabilityMeasure_translateMeasure μ x
  exact measure_lt_top _ _

private lemma finset_sup_mul_right {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    s.sup (fun a => f a * c) = s.sup f * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sup_insert, ih]
    apply le_antisymm
    · exact sup_le (mul_le_mul_left le_sup_left c) (mul_le_mul_left le_sup_right c)
    · rcases le_total (f a) (s.sup f) with h | h
      · rw [sup_eq_right.mpr h]; exact le_sup_right
      · rw [sup_eq_left.mpr h]; exact le_sup_left

private lemma lintegral_finset_sum_local {α : Type*}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hf : ∀ a ∈ s, Measurable (f a)) :
    ∫⁻ y, (∑ a ∈ s, f a y) ∂ν = ∑ a ∈ s, ∫⁻ y, f a y ∂ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma measurable_finset_sup {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun y => s.sup fun a => f a y) := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have heq : (fun y => (insert a s).sup fun b => f b y) =
        fun y => f a y ⊔ s.sup (fun b => f b y) := by
      ext y; simp [Finset.sup_insert]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).sup (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Reference-measure invariance: for any finite measure `lam` dominating every `translateMeasure μ x`
(`x ∈ X`), `V_μ(X) = ∫ max_{x ∈ X} (dμ_x / dlam) dlam`. -/
theorem measureUnionMass_eq_of_ac
    (μ lam : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsFiniteMeasure lam]
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hac : ∀ x ∈ X, translateMeasure μ x ≪ lam) :
    measureUnionMass μ X =
      (∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv lam y) ∂lam).toReal := by
  unfold measureUnionMass
  dsimp only
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := ∑ x ∈ X, translateMeasure μ x
  have : IsFiniteMeasure ν := isFiniteMeasure_sum_translateMeasure μ X
  have hν_ac : ν ≪ lam := by
    intro s hs
    simp only [ν, measure_finset_sum_apply]
    exact Finset.sum_eq_zero fun x hx => hac x hx hs
  have hwith_ν : lam.withDensity (ν.rnDeriv lam) = ν :=
    Measure.withDensity_rnDeriv_eq ν lam hν_ac
  have hchain : ∀ x ∈ X,
      (translateMeasure μ x).rnDeriv lam =ᵐ[lam]
        fun y => (translateMeasure μ x).rnDeriv ν y * ν.rnDeriv lam y := by
    intro x hx
    have := isProbabilityMeasure_translateMeasure μ x
    have hle : translateMeasure μ x ≤ ν := by
      intro s
      simp only [ν, measure_finset_sum_apply]
      exact Finset.single_le_sum (f := fun z => translateMeasure μ z s) (fun _ _ => zero_le) hx
    have hx_ac : translateMeasure μ x ≪ ν := Measure.absolutelyContinuous_of_le hle
    have hwith_x : lam.withDensity ((translateMeasure μ x).rnDeriv ν * ν.rnDeriv lam) =
        translateMeasure μ x := by
      calc
        lam.withDensity ((translateMeasure μ x).rnDeriv ν * ν.rnDeriv lam)
            = lam.withDensity (ν.rnDeriv lam * (translateMeasure μ x).rnDeriv ν) := by
          congr 1; exact mul_comm _ _
        _ = (lam.withDensity (ν.rnDeriv lam)).withDensity ((translateMeasure μ x).rnDeriv ν) :=
          withDensity_mul lam (Measure.measurable_rnDeriv ν lam)
            (Measure.measurable_rnDeriv (translateMeasure μ x) ν)
        _ = ν.withDensity ((translateMeasure μ x).rnDeriv ν) := by rw [hwith_ν]
        _ = translateMeasure μ x := Measure.withDensity_rnDeriv_eq _ _ hx_ac
    have hrn := Measure.rnDeriv_withDensity lam
      ((Measure.measurable_rnDeriv (translateMeasure μ x) ν).mul (Measure.measurable_rnDeriv ν lam))
    rw [hwith_x] at hrn
    exact hrn
  have hae_all : ∀ᵐ y ∂lam, ∀ x ∈ X,
      (translateMeasure μ x).rnDeriv lam y =
        (translateMeasure μ x).rnDeriv ν y * ν.rnDeriv lam y :=
    ae_ball_finset lam X _ hchain
  have hae_sup : (fun y => X.sup fun x => (translateMeasure μ x).rnDeriv lam y) =ᵐ[lam]
      fun y => (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) * ν.rnDeriv lam y := by
    filter_upwards [hae_all] with y hy
    calc
      (X.sup fun x => (translateMeasure μ x).rnDeriv lam y)
          = X.sup fun x => (translateMeasure μ x).rnDeriv ν y * ν.rnDeriv lam y :=
        Finset.sup_congr rfl fun x hx => hy x hx
      _ = (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) * ν.rnDeriv lam y :=
        finset_sup_mul_right X (fun x => (translateMeasure μ x).rnDeriv ν y) (ν.rnDeriv lam y)
  congr 1
  rw [lintegral_congr_ae hae_sup]
  have hmeas_sup : Measurable (fun y => X.sup fun x => (translateMeasure μ x).rnDeriv ν y) :=
    measurable_finset_sup X (fun x y => (translateMeasure μ x).rnDeriv ν y)
      fun x _ => Measure.measurable_rnDeriv _ _
  calc
    ∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) ∂ν
        = ∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) ∂(lam.withDensity (ν.rnDeriv lam)) := by
      rw [hwith_ν]
    _ = ∫⁻ y, (ν.rnDeriv lam y) * (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) ∂lam :=
      lintegral_withDensity_eq_lintegral_mul lam (Measure.measurable_rnDeriv ν lam) hmeas_sup
    _ = ∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) * (ν.rnDeriv lam y) ∂lam := by
      congr 1; ext y; exact mul_comm _ _

/-- If `Q ⊆ K` is pairwise antipodal and `μ(interior K) = 1`, then the open translates are
disjoint and `V_μ(Q) = #Q`. -/
theorem measureUnionMass_antipodal_eq_card
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : (Q : Set _) ⊆ K)
    (hant : PairwiseAntipodal K Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    measureUnionMass μ Q = (Q.card : ℝ) := by
  unfold measureUnionMass
  dsimp only
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := ∑ q ∈ Q, translateMeasure μ q
  have : IsFiniteMeasure ν := isFiniteMeasure_sum_translateMeasure μ Q
  let U : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun q => (fun p => p + q) '' interior K
  have hU_open : ∀ q, IsOpen (U q) := fun q =>
    (Homeomorph.addRight q).isOpenMap _ isOpen_interior
  have hU_meas : ∀ q, MeasurableSet (U q) := fun q => (hU_open q).measurableSet
  have hμUc : μ (interior K)ᶜ = 0 := by
    rw [measure_compl isOpen_interior.measurableSet (measure_ne_top μ _),
      measure_univ, hμU, tsub_self]
  have hμq_compl : ∀ q, translateMeasure μ q (U q)ᶜ = 0 := by
    intro q
    unfold translateMeasure
    rw [Measure.map_apply (measurable_add_const q) (hU_meas q).compl]
    have hpre : (fun t => t + q) ⁻¹' (U q)ᶜ = (interior K)ᶜ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_compl_iff, U, Set.mem_image]
      constructor
      · intro h ht; exact h ⟨t, ht, rfl⟩
      · rintro h ⟨p, hp, hpq⟩
        have : p = t := add_right_cancel hpq
        exact h (this ▸ hp)
    rw [hpre, hμUc]
  have hμq_eq : ∀ q ∈ Q, translateMeasure μ q = ν.withDensity (Set.indicator (U q) fun _ => 1) := by
    intro q hq
    ext s hs
    rw [withDensity_apply _ hs, lintegral_indicator (hU_meas q),
      Measure.restrict_restrict (hU_meas q), lintegral_one, Measure.restrict_apply_univ]
    simp only [ν, measure_finset_sum_apply]
    have hzero : ∀ q' ∈ Q, q' ≠ q → translateMeasure μ q' (U q ∩ s) = 0 := by
      intro q' hq' hne
      have hdisj : Disjoint (U q) (U q') :=
        (antipodal_iff_disjoint_interior_translates hK (hQ hq) (hQ hq')).mp
          (hant q hq q' hq' hne.symm)
      have hsub : U q ∩ s ⊆ (U q')ᶜ := fun y hy => Set.disjoint_left.mp hdisj hy.1
      exact measure_mono_null hsub (hμq_compl q')
    rw [Finset.sum_eq_single q (fun q' hq' hne => hzero q' hq' hne) (fun h => absurd hq h)]
    have hsplit : translateMeasure μ q s =
        translateMeasure μ q (s ∩ U q) + translateMeasure μ q (s \ U q) :=
      (measure_inter_add_sdiff s (hU_meas q)).symm
    have hdiff0 : translateMeasure μ q (s \ U q) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl s (U q)) (hμq_compl q)
    rw [hsplit, hdiff0, add_zero, Set.inter_comm]
  have hrn : ∀ q ∈ Q,
      (translateMeasure μ q).rnDeriv ν =ᵐ[ν] Set.indicator (U q) (fun _ => (1 : ℝ≥0∞)) := by
    intro q hq
    have h1 := Measure.rnDeriv_withDensity ν
      (f := Set.indicator (U q) (fun _ => (1 : ℝ≥0∞)))
      (Measurable.indicator measurable_const (hU_meas q))
    rwa [← hμq_eq q hq] at h1
  have hae_all : ∀ᵐ y ∂ν, ∀ q ∈ Q,
      (translateMeasure μ q).rnDeriv ν y = Set.indicator (U q) (fun _ => (1 : ℝ≥0∞)) y :=
    ae_ball_finset ν Q _ hrn
  have hae_sup : (fun y => Q.sup fun q => (translateMeasure μ q).rnDeriv ν y) =ᵐ[ν]
      Set.indicator (⋃ q ∈ Q, U q) (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hae_all] with y hy
    rw [Finset.sup_congr rfl fun q hq => hy q hq]
    by_cases hmem : y ∈ ⋃ q ∈ Q, U q
    · rw [Set.indicator_of_mem hmem]
      rcases Set.mem_iUnion₂.mp hmem with ⟨q₀, hq₀, hyq₀⟩
      apply le_antisymm
      · exact Finset.sup_le fun q _ => Set.indicator_apply_le fun _ => le_rfl
      · calc (1 : ℝ≥0∞) = Set.indicator (U q₀) (fun _ => (1 : ℝ≥0∞)) y :=
              (Set.indicator_of_mem hyq₀ (fun _ => (1 : ℝ≥0∞))).symm
          _ ≤ Q.sup fun q => Set.indicator (U q) (fun _ => (1 : ℝ≥0∞)) y :=
            Finset.le_sup (f := fun q => Set.indicator (U q) (fun _ => (1 : ℝ≥0∞)) y) hq₀
    · rw [Set.indicator_of_notMem hmem]
      apply le_antisymm _ bot_le
      refine Finset.sup_le fun q hq => ?_
      have hyq : y ∉ U q := fun h => hmem (Set.mem_iUnion₂.mpr ⟨q, hq, h⟩)
      rw [Set.indicator_of_notMem hyq]
      exact bot_le
  have hUall_meas : MeasurableSet (⋃ q ∈ Q, U q) :=
    (isOpen_biUnion fun q _ => hU_open q).measurableSet
  rw [lintegral_congr_ae hae_sup, lintegral_indicator hUall_meas, lintegral_one,
    Measure.restrict_apply_univ]
  have hν_val : ν (⋃ q ∈ Q, U q) = (Q.card : ℝ≥0∞) := by
    simp only [ν, measure_finset_sum_apply]
    calc
      ∑ q ∈ Q, translateMeasure μ q (⋃ q' ∈ Q, U q')
          = ∑ _q ∈ Q, (1 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have := isProbabilityMeasure_translateMeasure μ q
        have hUq1 : translateMeasure μ q (U q) = 1 := by
          have htot := measure_inter_add_sdiff (μ := translateMeasure μ q) Set.univ (hU_meas q)
          rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, hμq_compl q, add_zero, measure_univ] at htot
          exact htot
        apply le_antisymm
        · exact (measure_mono (Set.subset_univ _)).trans measure_univ.le
        · exact hUq1.symm.le.trans (measure_mono (Set.subset_biUnion_of_mem (u := U) hq))
      _ = (Q.card : ℝ≥0∞) := by simp
  rw [hν_val, ENNReal.toReal_natCast]

/-- For normalized volume `μ = normalizedVolume K`, `V_μ(X) = V(X)`. -/
theorem measureUnionMass_normalizedVolume
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    measureUnionMass (normalizedVolume K) X = volumeRatio K X := by
  have : IsProbabilityMeasure (normalizedVolume K) := isProbabilityMeasure_normalizedVolume hK
  let UX : Set (EuclideanSpace ℝ (Fin d)) := translateUnion K X
  let lam : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict UX
  have hUX_comp : IsCompact UX :=
    X.isCompact_biUnion fun x _ => hK.2.1.image (continuous_id.add continuous_const)
  have hUX_meas : MeasurableSet UX := hUX_comp.isClosed.measurableSet
  have : IsFiniteMeasure lam := ⟨by simp [lam, hUX_comp.measure_lt_top]⟩
  have hKx_meas : ∀ x : EuclideanSpace ℝ (Fin d), MeasurableSet ((fun p => p + x) '' K) :=
    fun x => ((Homeomorph.addRight x).isClosedMap _ hK.isClosed).measurableSet
  have hwith : ∀ x ∈ X,
      translateMeasure (normalizedVolume K) x =
        lam.withDensity (Set.indicator ((fun p => p + x) '' K) fun _ => (volume K)⁻¹) := by
    intro x hx
    ext s hs
    have hsub : (fun p => p + x) '' K ⊆ UX :=
      Set.subset_biUnion_of_mem (u := fun z => (fun p => p + z) '' K) hx
    rw [withDensity_apply _ hs, lintegral_indicator (hKx_meas x),
      Measure.restrict_restrict (hKx_meas x), lintegral_const,
      Measure.restrict_apply_univ]
    simp only [lam, Measure.restrict_apply ((hKx_meas x).inter hs)]
    have hinter : ((fun p => p + x) '' K ∩ s) ∩ UX = (fun p => p + x) '' K ∩ s :=
      Set.inter_eq_left.mpr (Set.inter_subset_left.trans hsub)
    rw [hinter]
    unfold translateMeasure normalizedVolume
    rw [Measure.map_apply (measurable_add_const x) hs]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply ((measurable_add_const x) hs)]
    congr 1
    have himg : (fun t => t + x) ⁻¹' ((fun p => p + x) '' K ∩ s) =
        (fun t => t + x) ⁻¹' s ∩ K := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨p, hp, hpt⟩, hts⟩
        exact ⟨hts, (add_right_cancel hpt) ▸ hp⟩
      · rintro ⟨hts, htK⟩
        exact ⟨⟨t, htK, rfl⟩, hts⟩
    rw [← himg, measure_preimage_add_right volume x]
  have hac : ∀ x ∈ X, translateMeasure (normalizedVolume K) x ≪ lam := by
    intro x hx
    rw [hwith x hx]
    exact withDensity_absolutelyContinuous _ _
  rw [measureUnionMass_eq_of_ac (normalizedVolume K) lam X hac]
  have hrn : ∀ x ∈ X,
      (translateMeasure (normalizedVolume K) x).rnDeriv lam =ᵐ[lam]
        Set.indicator ((fun p => p + x) '' K) (fun _ => (volume K)⁻¹) := by
    intro x hx
    have h1 := Measure.rnDeriv_withDensity lam
      (f := Set.indicator ((fun p => p + x) '' K) (fun _ => (volume K)⁻¹))
      (Measurable.indicator measurable_const (hKx_meas x))
    rwa [← hwith x hx] at h1
  have hae_all : ∀ᵐ y ∂lam, ∀ x ∈ X,
      (translateMeasure (normalizedVolume K) x).rnDeriv lam y =
        Set.indicator ((fun p => p + x) '' K) (fun _ => (volume K)⁻¹) y :=
    ae_ball_finset lam X _ hrn
  have hae_sup : (fun y => X.sup fun x => (translateMeasure (normalizedVolume K) x).rnDeriv lam y)
      =ᵐ[lam] Set.indicator UX (fun _ => (volume K)⁻¹) := by
    filter_upwards [hae_all] with y hy
    rw [Finset.sup_congr rfl fun x hx => hy x hx]
    by_cases hmem : y ∈ UX
    · rw [Set.indicator_of_mem hmem]
      rcases Set.mem_iUnion₂.mp hmem with ⟨x₀, hx₀, hyx₀⟩
      apply le_antisymm
      · exact Finset.sup_le fun x _ => Set.indicator_apply_le fun _ => le_rfl
      · calc (volume K)⁻¹ = Set.indicator ((fun p => p + x₀) '' K) (fun _ => (volume K)⁻¹) y :=
              (Set.indicator_of_mem hyx₀ (fun _ => (volume K)⁻¹)).symm
          _ ≤ X.sup fun x => Set.indicator ((fun p => p + x) '' K) (fun _ => (volume K)⁻¹) y :=
            Finset.le_sup
              (f := fun x => Set.indicator ((fun p => p + x) '' K) (fun _ => (volume K)⁻¹) y) hx₀
    · rw [Set.indicator_of_notMem hmem]
      apply le_antisymm _ bot_le
      refine Finset.sup_le fun x hx => ?_
      have hyx : y ∉ (fun p => p + x) '' K := fun h => hmem (Set.mem_iUnion₂.mpr ⟨x, hx, h⟩)
      rw [Set.indicator_of_notMem hyx]
      exact bot_le
  rw [lintegral_congr_ae hae_sup, lintegral_indicator hUX_meas, lintegral_const]
  simp only [lam, Measure.restrict_apply_univ, Measure.restrict_restrict hUX_meas, Set.inter_self,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  rfl

/-- Weighted finite inequality helper for Lemma 2.1 via strong induction on distinct positive weights. -/
private lemma weighted_finite_transfer
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q ⊆ X)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfin : ∀ F : Finset (EuclideanSpace ℝ (Fin d)), (F : Set _) ⊆ interior K →
      ∑ t ∈ F, b t ≤
        ((F.biUnion fun t => X.image fun x => t + x).filter
          (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)).card)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : (S : Set _) ⊆ interior K)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (hp : ∀ t ∈ S, 0 ≤ p t) :
    ∑ t ∈ S, b t * p t ≤
      (∑ y ∈ S.biUnion (fun t => X.image fun x => t + x),
        (S.filter fun t => y - t ∈ X).fold max (0 : ℝ) p) -
      (∑ y ∈ S.biUnion (fun t => Q.image fun q => t + q),
        (S.filter fun t => y - t ∈ Q).fold max (0 : ℝ) p) := by
  let maxOn (A : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (S.filter fun t => y - t ∈ A).fold max (0 : ℝ) q
  have hfold_nonneg : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ),
      0 ≤ T.fold max (0 : ℝ) q := by
    intro T q
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_max_of_le_right ih
  have hfold_le : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ)
      (c : ℝ), 0 ≤ c → (∀ t ∈ T, q t ≤ c) → T.fold max (0 : ℝ) q ≤ c := by
    intro T q c hc hq
    induction T using Finset.induction_on with
    | empty => simpa using hc
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hq a (Finset.mem_insert_self a s))
        (ih fun t ht => hq t (Finset.mem_insert_of_mem ht))
  have hfold_ge : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ)
      {a : EuclideanSpace ℝ (Fin d)}, a ∈ T → q a ≤ T.fold max (0 : ℝ) q := by
    intro T q a ha
    induction T using Finset.induction_on with
    | empty => exact absurd ha (Finset.notMem_empty a)
    | @insert b s hb ih =>
      rw [Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih has)
  have hfold_zero : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t ∈ T, q t = 0) → T.fold max (0 : ℝ) q = 0 := fun T q hq =>
    le_antisymm (hfold_le T q 0 le_rfl fun t ht => (hq t ht).le) (hfold_nonneg T q)
  -- Strong induction on the number of distinct positive values of p on S
  suffices ∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t ∈ S, 0 ≤ q t) →
      ((S.filter fun t => 0 < q t).image q).card ≤ k →
      ∑ t ∈ S, b t * q t ≤
        (∑ y ∈ S.biUnion (fun t => X.image fun x => t + x), maxOn X q y) -
        (∑ y ∈ S.biUnion (fun t => Q.image fun r => t + r), maxOn Q q y) by
    exact this _ p hp le_rfl
  intro k
  induction k with
  | zero =>
    intro q hq hcard
    have hq0 : ∀ t ∈ S, q t = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < q t := lt_of_le_of_ne (hq t ht) (Ne.symm hne)
      have hmem : q t ∈ (S.filter fun s => 0 < q s).image q :=
        Finset.mem_image_of_mem q (Finset.mem_filter.mpr ⟨ht, hpos⟩)
      have : 0 < ((S.filter fun s => 0 < q s).image q).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hL : ∑ t ∈ S, b t * q t = 0 := Finset.sum_eq_zero fun t ht => by simp [hq0 t ht]
    have hR1 : ∀ y, maxOn X q y = 0 := fun y =>
      hfold_zero _ _ fun t ht => hq0 t (Finset.mem_filter.mp ht).1
    have hR2 : ∀ y, maxOn Q q y = 0 := fun y =>
      hfold_zero _ _ fun t ht => hq0 t (Finset.mem_filter.mp ht).1
    simp [hL, hR1, hR2]
  | succ k ih =>
    intro q hq hcard
    let F : Finset (EuclideanSpace ℝ (Fin d)) := S.filter fun t => 0 < q t
    by_cases hFempty : F = ∅
    · have hq0 : ∀ t ∈ S, q t = 0 := by
        intro t ht
        by_contra hne
        have : t ∈ F := Finset.mem_filter.mpr ⟨ht, lt_of_le_of_ne (hq t ht) (Ne.symm hne)⟩
        rw [hFempty] at this
        exact Finset.notMem_empty t this
      have hL : ∑ t ∈ S, b t * q t = 0 := Finset.sum_eq_zero fun t ht => by simp [hq0 t ht]
      have hR1 : ∀ y, maxOn X q y = 0 := fun y =>
        hfold_zero _ _ fun t ht => hq0 t (Finset.mem_filter.mp ht).1
      have hR2 : ∀ y, maxOn Q q y = 0 := fun y =>
        hfold_zero _ _ fun t ht => hq0 t (Finset.mem_filter.mp ht).1
      simp [hL, hR1, hR2]
    · have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
      let δ : ℝ := F.inf' hFne q
      have hδ_pos : 0 < δ := by
        obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_mem_eq_inf' hFne q
        dsimp only [δ]
        rw [hmin]
        exact (Finset.mem_filter.mp ht₀).2
      have hδ_le : ∀ t ∈ F, δ ≤ q t := fun t ht => Finset.inf'_le q ht
      let q' : EuclideanSpace ℝ (Fin d) → ℝ := fun t => if t ∈ F then q t - δ else 0
      have hq'_nn : ∀ t ∈ S, 0 ≤ q' t := by
        intro t _
        dsimp [q']
        split_ifs with h
        · linarith [hδ_le t h]
        · exact le_rfl
      have hq_split : ∀ t ∈ S, q t = q' t + if t ∈ F then δ else 0 := by
        intro t ht
        dsimp [q']
        split_ifs with h
        · ring
        · have hnotpos : ¬ 0 < q t := fun hp => h (Finset.mem_filter.mpr ⟨ht, hp⟩)
          linarith [hq t ht]
      have hcard' : ((S.filter fun t => 0 < q' t).image q').card ≤ k := by
        have hsub : (S.filter fun t => 0 < q' t).image q' ⊆
            ((F.image q).erase δ).image (fun v => v - δ) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
          have htS : t ∈ S := (Finset.mem_filter.mp ht).1
          have hpos' : 0 < q' t := (Finset.mem_filter.mp ht).2
          have htF : t ∈ F := by
            by_contra hnot
            simp [q', hnot] at hpos'
          have hq'eq : q' t = q t - δ := by simp [q', htF]
          have hneδ : q t ≠ δ := by linarith
          refine Finset.mem_image.mpr ⟨q t, Finset.mem_erase.mpr ⟨hneδ, Finset.mem_image_of_mem q htF⟩,
            hq'eq.symm⟩
        have hδ_mem : δ ∈ F.image q := by
          obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_mem_eq_inf' hFne q
          exact Finset.mem_image.mpr ⟨t₀, ht₀, hmin.symm⟩
        have h1 : ((S.filter fun t => 0 < q' t).image q').card ≤ ((F.image q).erase δ).card :=
          (Finset.card_le_card hsub).trans Finset.card_image_le
        have h2 : ((F.image q).erase δ).card = (F.image q).card - 1 :=
          Finset.card_erase_of_mem hδ_mem
        have h3 : 1 ≤ (F.image q).card := Finset.card_pos.mpr ⟨δ, hδ_mem⟩
        change (F.image q).card ≤ k + 1 at hcard
        omega
      have hmax_split : ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)),
          maxOn A q y = maxOn A q' y +
            if y ∈ F.biUnion (fun t => A.image fun a => t + a) then δ else 0 := by
        intro A y
        by_cases hy : y ∈ F.biUnion (fun t => A.image fun a => t + a)
        · simp only [hy, ↓reduceIte]
          rcases Finset.mem_biUnion.mp hy with ⟨t₀, ht₀F, ht₀A⟩
          rcases Finset.mem_image.mp ht₀A with ⟨a₀, ha₀A, hta⟩
          have ht₀S : t₀ ∈ S := (Finset.mem_filter.mp ht₀F).1
          have ht₀_mem : t₀ ∈ S.filter (fun t => y - t ∈ A) := by
            refine Finset.mem_filter.mpr ⟨ht₀S, ?_⟩
            have : y - t₀ = a₀ := by rw [← hta]; abel
            rwa [this]
          apply le_antisymm
          · apply hfold_le _ _ _ (by linarith [hfold_nonneg (S.filter fun t => y - t ∈ A) q'])
            intro t ht
            have htS : t ∈ S := (Finset.mem_filter.mp ht).1
            by_cases htF : t ∈ F
            · have hle1 : q' t ≤ maxOn A q' y := hfold_ge _ _ ht
              have hqt : q t = q' t + δ := by simp [q', htF]
              linarith
            · have hqt0 : q t = 0 := by
                have hnot : ¬ 0 < q t := fun hp => htF (Finset.mem_filter.mpr ⟨htS, hp⟩)
                linarith [hq t htS]
              linarith [hfold_nonneg (S.filter fun t => y - t ∈ A) q']
          · have hge_δ : δ ≤ maxOn A q y :=
              (hδ_le t₀ ht₀F).trans (hfold_ge _ _ ht₀_mem)
            have hle' : maxOn A q' y ≤ maxOn A q y - δ := by
              apply hfold_le _ _ _ (by linarith)
              intro t ht
              by_cases htF : t ∈ F
              · have h1 : q t ≤ maxOn A q y := hfold_ge _ _ ht
                have h2 : q' t = q t - δ := by simp [q', htF]
                linarith
              · simp [q', htF]; linarith
            linarith
        · simp only [hy, ↓reduceIte, add_zero]
          have hnoF : ∀ t ∈ S.filter (fun t => y - t ∈ A), t ∉ F := by
            intro t ht htF
            apply hy
            refine Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨y - t, (Finset.mem_filter.mp ht).2, ?_⟩⟩
            abel
          have h1 : maxOn A q y = 0 := hfold_zero _ _ fun t ht => by
            have htS := (Finset.mem_filter.mp ht).1
            have htnotF := hnoF t ht
            have : ¬ 0 < q t := fun hp => htnotF (Finset.mem_filter.mpr ⟨htS, hp⟩)
            linarith [hq t htS]
          have h2 : maxOn A q' y = 0 := hfold_zero _ _ fun t ht => by
            simp [q', hnoF t ht]
          rw [h1, h2]
      have hFX_sub : F.biUnion (fun t => X.image fun x => t + x) ⊆
          S.biUnion (fun t => X.image fun x => t + x) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
      have hFQ_sub : F.biUnion (fun t => Q.image fun r => t + r) ⊆
          S.biUnion (fun t => Q.image fun r => t + r) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
      have hsum_L : ∑ t ∈ S, b t * q t =
          (∑ t ∈ S, b t * q' t) + δ * ∑ t ∈ F, b t := by
        have h1 : ∑ t ∈ S, b t * q t =
            (∑ t ∈ S, b t * q' t) + ∑ t ∈ S, if t ∈ F then b t * δ else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hq_split t ht]
          split_ifs <;> ring
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      have hsum_X : ∑ y ∈ S.biUnion (fun t => X.image fun x => t + x), maxOn X q y =
          (∑ y ∈ S.biUnion (fun t => X.image fun x => t + x), maxOn X q' y) +
            δ * ((F.biUnion (fun t => X.image fun x => t + x)).card : ℝ) := by
        simp_rw [hmax_split X]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hFX_sub, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum_Q : ∑ y ∈ S.biUnion (fun t => Q.image fun r => t + r), maxOn Q q y =
          (∑ y ∈ S.biUnion (fun t => Q.image fun r => t + r), maxOn Q q' y) +
            δ * ((F.biUnion (fun t => Q.image fun r => t + r)).card : ℝ) := by
        simp_rw [hmax_split Q]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hFQ_sub, Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Unweighted bound on F: ∑_{t ∈ F} b t ≤ #(F+X) - #(F+Q)
      have hF_sub : (F : Set _) ⊆ interior K := fun t ht => hS (Finset.filter_subset _ _ ht)
      have hFQ_in_FX : F.biUnion (fun t => Q.image fun r => t + r) ⊆
          F.biUnion (fun t => X.image fun x => t + x) := by
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨t, htF, hty⟩
        rcases Finset.mem_image.mp hty with ⟨r, hrQ, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨r, hQ hrQ, rfl⟩⟩
      have hfilt_sub : (F.biUnion fun t => X.image fun x => t + x).filter
            (fun y => y ∉ ⋃ r ∈ Q, (fun p => p + r) '' interior K) ⊆
          (F.biUnion fun t => X.image fun x => t + x) \
            (F.biUnion fun t => Q.image fun r => t + r) := by
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨(Finset.mem_filter.mp hy).1, fun hyQ => (Finset.mem_filter.mp hy).2 ?_⟩
        rcases Finset.mem_biUnion.mp hyQ with ⟨t, htF, htQ⟩
        rcases Finset.mem_image.mp htQ with ⟨r, hrQ, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨r, hrQ, t, hF_sub htF, rfl⟩
      have hcard_diff : (((F.biUnion fun t => X.image fun x => t + x).filter
            (fun y => y ∉ ⋃ r ∈ Q, (fun p => p + r) '' interior K)).card : ℝ) ≤
          ((F.biUnion fun t => X.image fun x => t + x).card : ℝ) -
            ((F.biUnion fun t => Q.image fun r => t + r).card : ℝ) := by
        have hnat : ((F.biUnion fun t => X.image fun x => t + x).filter
            (fun y => y ∉ ⋃ r ∈ Q, (fun p => p + r) '' interior K)).card ≤
            (F.biUnion fun t => X.image fun x => t + x).card -
              (F.biUnion fun t => Q.image fun r => t + r).card := by
          rw [← Finset.card_sdiff_of_subset hFQ_in_FX]
          exact Finset.card_le_card hfilt_sub
        have hle_c : (F.biUnion fun t => Q.image fun r => t + r).card ≤
            (F.biUnion fun t => X.image fun x => t + x).card := Finset.card_le_card hFQ_in_FX
        have hreal : (((F.biUnion fun t => X.image fun x => t + x).filter
            (fun y => y ∉ ⋃ r ∈ Q, (fun p => p + r) '' interior K)).card : ℝ) ≤
            (((F.biUnion fun t => X.image fun x => t + x).card -
              (F.biUnion fun t => Q.image fun r => t + r).card : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hle_c] at hreal
      have hF_ineq : ∑ t ∈ F, b t ≤
          ((F.biUnion fun t => X.image fun x => t + x).card : ℝ) -
            ((F.biUnion fun t => Q.image fun r => t + r).card : ℝ) :=
        (hfin F hF_sub).trans hcard_diff
      have hih := ih q' hq'_nn hcard'
      rw [hsum_L, hsum_X, hsum_Q]
      nlinarith

/-- Helper: shifting reference measure and translates by `-z` preserves `measureUnionMass`. -/
private lemma measureUnionMass_eq_sub_shift
    (μ lam : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsFiniteMeasure lam]
    (A : Finset (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d))
    (hac : ∀ x ∈ A, μ.map (fun t => t - (z - x)) ≪ lam) :
    (∫⁻ u, (A.sup fun x => (μ.map (fun t => t - (z - x))).rnDeriv lam u) ∂lam).toReal =
      measureUnionMass μ A := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.addRight z).toMeasurableEquiv
  let lam' : Measure (EuclideanSpace ℝ (Fin d)) := lam.map e
  have : IsFiniteMeasure lam' := Measure.isFiniteMeasure_map lam e
  have hmap_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      (μ.map (fun t => t - (z - x))).map e = translateMeasure μ x := by
    intro x
    unfold translateMeasure
    rw [Measure.map_map e.measurable (measurable_sub_const (z - x))]
    congr 1; ext t; dsimp [e]; abel
  have hac' : ∀ x ∈ A, translateMeasure μ x ≪ lam' := by
    intro x hx
    rw [← hmap_eq x]
    exact (hac x hx).map e.measurable
  rw [measureUnionMass_eq_of_ac μ lam' A hac']
  congr 1
  have hrn_shift : ∀ x ∈ A,
      (fun u => (translateMeasure μ x).rnDeriv lam' (e u)) =ᵐ[lam]
        (μ.map (fun t => t - (z - x))).rnDeriv lam := by
    intro x hx
    have := isProbabilityMeasure_translateMeasure μ x
    have hwith_x : lam.withDensity (fun u => (translateMeasure μ x).rnDeriv lam' (e u)) =
        μ.map (fun t => t - (z - x)) := by
      ext s hs
      rw [withDensity_apply _ hs]
      have hmeas_f : Measurable (fun y => (translateMeasure μ x).rnDeriv lam' y) :=
        Measure.measurable_rnDeriv _ _
      have hes : MeasurableSet (e '' s) := e.measurableSet_image.mpr hs
      have hlin : ∫⁻ u in s, (translateMeasure μ x).rnDeriv lam' (e u) ∂lam =
          ∫⁻ y in e '' s, (translateMeasure μ x).rnDeriv lam' y ∂lam' := by
        rw [← lintegral_indicator hs, ← lintegral_indicator hes]
        dsimp only [lam']
        rw [lintegral_map (hmeas_f.indicator hes) e.measurable]
        congr 1; ext u
        by_cases hu : u ∈ s
        · have heu : e u ∈ e '' s := ⟨u, hu, rfl⟩
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem heu]
        · have heu : e u ∉ e '' s := by
            rintro ⟨v, hv, hev⟩; exact hu ((e.injective hev) ▸ hv)
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem heu]
      rw [hlin, Measure.setLIntegral_rnDeriv (hac' x hx) (e '' s), ← hmap_eq x,
        Measure.map_apply e.measurable hes, Set.preimage_image_eq s e.injective]
    have hrn := Measure.rnDeriv_withDensity lam
      ((Measure.measurable_rnDeriv (translateMeasure μ x) lam').comp e.measurable)
    change (lam.withDensity (fun u => (translateMeasure μ x).rnDeriv lam' (e u))).rnDeriv lam =ᵐ[lam]
      (fun u => (translateMeasure μ x).rnDeriv lam' (e u)) at hrn
    rw [hwith_x] at hrn
    exact hrn.symm
  have hae_all : ∀ᵐ u ∂lam, ∀ x ∈ A,
      (translateMeasure μ x).rnDeriv lam' (e u) =
        (μ.map (fun t => t - (z - x))).rnDeriv lam u :=
    ae_ball_finset lam A _ hrn_shift
  have hmeas_sup' : Measurable (fun y => A.sup fun x => (translateMeasure μ x).rnDeriv lam' y) :=
    measurable_finset_sup A (fun x y => (translateMeasure μ x).rnDeriv lam' y)
      fun x _ => Measure.measurable_rnDeriv _ _
  rw [lintegral_map hmeas_sup' e.measurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_all] with u hu
  exact Finset.sup_congr rfl fun x hx => (hu x hx).symm

/-- Monotonicity of `measureUnionMass` under subsets. -/
private lemma measureUnionMass_mono
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {A X : Finset (EuclideanSpace ℝ (Fin d))} (hAX : A ⊆ X) :
    measureUnionMass μ A ≤ measureUnionMass μ X := by
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := ∑ x ∈ X, translateMeasure μ x
  have : IsFiniteMeasure ν := isFiniteMeasure_sum_translateMeasure μ X
  have hacA : ∀ x ∈ A, translateMeasure μ x ≪ ν := by
    intro x hx
    refine Measure.absolutelyContinuous_of_le fun s => ?_
    simp only [ν, measure_finset_sum_apply]
    exact Finset.single_le_sum (f := fun z => translateMeasure μ z s) (fun _ _ => zero_le) (hAX hx)
  rw [measureUnionMass_eq_of_ac μ ν A hacA]
  unfold measureUnionMass
  dsimp only
  have hfin : ∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) ∂ν ≠ ⊤ := by
    have hle : ∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) ∂ν ≤
        ∫⁻ y, (∑ x ∈ X, (translateMeasure μ x).rnDeriv ν y) ∂ν :=
      lintegral_mono fun y => Finset.sup_le fun x hx =>
        Finset.single_le_sum (f := fun z => (translateMeasure μ z).rnDeriv ν y) (fun _ _ => zero_le) hx
    have hsum_le : ∫⁻ y, (∑ x ∈ X, (translateMeasure μ x).rnDeriv ν y) ∂ν ≤ (X.card : ℝ≥0∞) := by
      rw [lintegral_finset_sum_local ν X _ fun x _ => Measure.measurable_rnDeriv _ _]
      calc
        ∑ x ∈ X, ∫⁻ y, (translateMeasure μ x).rnDeriv ν y ∂ν
            ≤ ∑ x ∈ X, translateMeasure μ x Set.univ :=
          Finset.sum_le_sum fun x _ => Measure.lintegral_rnDeriv_le
        _ = ∑ _x ∈ X, (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have := isProbabilityMeasure_translateMeasure μ x
          exact measure_univ
        _ = (X.card : ℝ≥0∞) := by simp
    exact ne_of_lt (lt_of_le_of_lt (hle.trans hsum_le) (ENNReal.natCast_lt_top _))
  exact ENNReal.toReal_mono hfin (lintegral_mono fun y => Finset.sup_mono hAX)

/-- Rational-span integer lattice basis for a finite set `X` relative to base point `x₀ ∈ X`. -/
private lemma exists_rat_span_lattice
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d))
      (cx : EuclideanSpace ℝ (Fin d) → Fin r → ℤ) (C : ℕ),
      Function.Injective (fun a : Fin r → ℤ => ∑ i : Fin r, (a i : ℝ) • w i) ∧
      (∀ x ∈ X, x - x₀ = ∑ i : Fin r, (cx x i : ℝ) • w i) ∧
      (∀ x ∈ X, ∀ i : Fin r, |(cx x i : ℤ)| ≤ (C : ℤ)) := by
  let diffSet : Set (EuclideanSpace ℝ (Fin d)) := (fun x => x - x₀) '' (X : Set _)
  let V : Submodule ℚ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℚ diffSet
  have hfin_diff : diffSet.Finite := X.finite_toSet.image _
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ hfin_diff
  let r : ℕ := Module.finrank ℚ V
  let B : Module.Basis (Fin r) ℚ V := Module.finBasis ℚ V
  have hmemV : ∀ x ∈ X, x - x₀ ∈ V := fun x hx =>
    Submodule.subset_span ⟨x, hx, rfl⟩
  let coeffQ (x : EuclideanSpace ℝ (Fin d)) (i : Fin r) : ℚ :=
    if h : x ∈ X then B.repr ⟨x - x₀, hmemV x h⟩ i else 0
  let D : ℕ := ∏ x ∈ X, ∏ i : Fin r, (coeffQ x i).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun x _ => Finset.prod_pos fun i _ => (coeffQ x i).pos
  let w : Fin r → EuclideanSpace ℝ (Fin d) :=
    fun i => ((D : ℝ)⁻¹) • (B i : EuclideanSpace ℝ (Fin d))
  have hqsmul : ∀ (q : ℚ) (v : EuclideanSpace ℝ (Fin d)), q • v = (q : ℝ) • v := by
    intro q v
    rw [← algebraMap_smul ℝ q v]
    rfl
  have hw_inj : Function.Injective (fun a : Fin r → ℤ => ∑ i : Fin r, (a i : ℝ) • w i) := by
    intro a₁ a₂ hEq
    have hdiff : ∑ i : Fin r, (((a₁ i - a₂ i : ℤ) : ℚ) : ℝ) • (B i : EuclideanSpace ℝ (Fin d)) = 0 := by
      have hsub : ∑ i : Fin r, ((a₁ i : ℝ) - (a₂ i : ℝ)) • w i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
      have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) => (D : ℝ) • v) hsub
      simp only [smul_zero, Finset.smul_sum, w, smul_smul] at hmul
      have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      push_cast
      field_simp
    have hsubV : (∑ i : Fin r, ((a₁ i - a₂ i : ℤ) : ℚ) • B i : V) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      calc
        ∑ i : Fin r, (((a₁ i - a₂ i : ℤ) : ℚ) • B i : EuclideanSpace ℝ (Fin d))
            = ∑ i : Fin r, (((a₁ i - a₂ i : ℤ) : ℚ) : ℝ) • (B i : EuclideanSpace ℝ (Fin d)) := by
          refine Finset.sum_congr rfl fun i _ => hqsmul _ _
        _ = 0 := hdiff
    have hlin := Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun i => ((a₁ i - a₂ i : ℤ) : ℚ)) hsubV
    ext i
    have hi : ((a₁ i - a₂ i : ℤ) : ℚ) = 0 := hlin i
    have hiZ : a₁ i - a₂ i = 0 := by exact_mod_cast hi
    omega
  let cx (x : EuclideanSpace ℝ (Fin d)) (i : Fin r) : ℤ :=
    (coeffQ x i).num * ((D / (coeffQ x i).den : ℕ) : ℤ)
  have hcx : ∀ x ∈ X, x - x₀ = ∑ i : Fin r, (cx x i : ℝ) • w i := by
    intro x hx
    have hrepr : (⟨x - x₀, hmemV x hx⟩ : V) = ∑ i : Fin r, coeffQ x i • B i := by
      have hr := (B.sum_repr ⟨x - x₀, hmemV x hx⟩).symm
      rw [hr]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coeffQ, hx]
    have hval : x - x₀ = ∑ i : Fin r, ((coeffQ x i : ℚ) : ℝ) • (B i : EuclideanSpace ℝ (Fin d)) := by
      have h : x - x₀ = ∑ i : Fin r, ((coeffQ x i • B i : V) : EuclideanSpace ℝ (Fin d)) := by
        simpa only [Submodule.coe_sum] using congrArg Subtype.val hrepr
      rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, hqsmul]
    rw [hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : (coeffQ x i).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j => (coeffQ x j).den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun y => ∏ j : Fin r, (coeffQ y j).den) hx)
    dsimp only [cx, w]
    rw [smul_smul]
    congr 1
    generalize (coeffQ x i) = q at hdvd ⊢
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdiv_cast : (((D / q.den : ℕ) : ℤ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Rat.cast_def, Int.cast_mul, mul_assoc, ← div_eq_mul_inv, mul_div_assoc',
      div_eq_div_iff hden_ne hDne, mul_assoc, hdiv_cast]
  let C : ℕ := X.sup fun x => Finset.univ.sup fun i => (cx x i).natAbs
  have hcx_le : ∀ x ∈ X, ∀ i : Fin r, |(cx x i : ℤ)| ≤ (C : ℤ) := by
    intro x hx i
    have h1 : (cx x i).natAbs ≤ C :=
      le_trans (Finset.le_sup (f := fun j => (cx x j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun y => Finset.univ.sup fun j => (cx y j).natAbs) hx)
    have h2 : |(cx x i : ℤ)| = ((cx x i).natAbs : ℤ) := Int.abs_eq_natAbs _
    rw [h2]; exact_mod_cast h1
  exact ⟨r, w, cx, C, hw_inj, hcx, hcx_le⟩

/-- **Lemma 2.1 (`transfer`):** Variable-weight finite-to-measure transfer.
For `Q ⊆ X`, `X` nonempty, and bounded nonnegative Borel `b` on `ℝ^d`, if every finite
`F ⊆ interior K` satisfies `#((F + X) \ (U + Q)) ≥ ∑_{t ∈ F} b(t)`, then
`V_μ(X) - V_μ(Q) ≥ ∫ b dμ` for every Borel probability `μ` with `μ(interior K) = 1`. -/
theorem lemma_2_1_transfer
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q ⊆ X) (hXne : X.Nonempty)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb_meas : Measurable b)
    (hb_nn : ∀ t ∈ interior K, 0 ≤ b t)
    (hb_bdd : ∃ M : ℝ, ∀ t ∈ interior K, b t ≤ M)
    (hfin : ∀ F : Finset (EuclideanSpace ℝ (Fin d)), (F : Set _) ⊆ interior K →
      ∑ t ∈ F, b t ≤
        ((F.biUnion fun t => X.image fun x => t + x).filter
          (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)).card)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    ∫ t, b t ∂μ ≤ measureUnionMass μ X - measureUnionMass μ Q := by
  obtain ⟨M, hM⟩ := hb_bdd
  -- Replace b by b₀ = indicator (interior K) b, which is bounded & nonnegative everywhere
  let b₀ : EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator (interior K) b
  have hb₀_meas : Measurable b₀ := hb_meas.indicator isOpen_interior.measurableSet
  have hb₀_nn : ∀ t, 0 ≤ b₀ t := fun t => by
    by_cases ht : t ∈ interior K
    · simp [b₀, ht, hb_nn t ht]
    · simp [b₀, ht]
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hb₀_bdd : ∀ t, b₀ t ≤ max M 0 := fun t => by
    by_cases ht : t ∈ interior K
    · simp only [b₀, Set.indicator_of_mem ht]; exact le_trans (hM t ht) (le_max_left M 0)
    · simp only [b₀, Set.indicator_of_notMem ht]; exact hM_nn
  have hμUc : μ (interior K)ᶜ = 0 := by
    rw [measure_compl isOpen_interior.measurableSet (measure_ne_top μ _),
      measure_univ, hμU, tsub_self]
  have hb_ae : b =ᵐ[μ] b₀ := by
    filter_upwards [ae_iff.mpr hμUc] with t ht
    have ht' : t ∈ interior K := by simpa using ht
    simp [b₀, ht']
  rw [integral_congr_ae hb_ae]
  have hfin₀ : ∀ F : Finset (EuclideanSpace ℝ (Fin d)), (F : Set _) ⊆ interior K →
      ∑ t ∈ F, b₀ t ≤
        ((F.biUnion fun t => X.image fun x => t + x).filter
          (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)).card := by
    intro F hF
    have heq : ∑ t ∈ F, b₀ t = ∑ t ∈ F, b t :=
      Finset.sum_congr rfl fun t ht => Set.indicator_of_mem (hF ht) b
    rw [heq]; exact hfin F hF
  -- Step 2: Rational-span basis and integer boxes G_N
  obtain ⟨x₀, _⟩ := hXne
  obtain ⟨r, w, cx, C, hw_inj, hcx, hcx_le⟩ := exists_rat_span_lattice X x₀
  let box (M : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Fintype.piFinset fun _ : Fin r => Finset.Icc (-(M : ℤ)) (M : ℤ)).image
      (fun a => ∑ i : Fin r, (a i : ℝ) • w i)
  have hbox_card : ∀ M : ℕ, (box M).card = (2 * M + 1) ^ r := by
    intro M
    rw [Finset.card_image_of_injective _ hw_inj]
    simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  -- Step 3: For every N ≥ C, prove the box inequality
  have hbox_ineq : ∀ N : ℕ, C ≤ N →
      ((2 * N + 1 : ℝ) ^ r) * ∫ t, b₀ t ∂μ ≤
        ((2 * (N + C) + 1 : ℝ) ^ r) * measureUnionMass μ X -
        ((2 * (N - C) + 1 : ℝ) ^ r) * measureUnionMass μ Q := by
    intro N hCN
    let G : Finset (EuclideanSpace ℝ (Fin d)) := box N
    let μg (g : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
      μ.map (fun t => t - g)
    let lam : Measure (EuclideanSpace ℝ (Fin d)) := ∑ g ∈ G, μg g
    have hμg_prob : ∀ g, IsProbabilityMeasure (μg g) := fun g => ⟨by
      unfold μg
      rw [Measure.map_apply (measurable_sub_const g) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have : IsFiniteMeasure lam := ⟨by
      simp only [lam, measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun g _ => measure_lt_top _ _⟩
    have hμg_ac : ∀ g ∈ G, μg g ≪ lam := by
      intro g hg
      refine Measure.absolutelyContinuous_of_le fun s => ?_
      simp only [lam, measure_finset_sum_apply]
      exact Finset.single_le_sum (f := fun h => μg h s) (fun _ _ => zero_le) hg
    let pg (g : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ((μg g).rnDeriv lam u).toReal
    have hpg_nn : ∀ g u, 0 ≤ pg g u := fun _ _ => ENNReal.toReal_nonneg
    have hpg_meas : ∀ g, Measurable (pg g) := fun g =>
      (Measure.measurable_rnDeriv (μg g) lam).ennreal_toReal
    have hpg_lt_top : ∀ g ∈ G, ∀ᵐ u ∂lam, (μg g).rnDeriv lam u < ⊤ := fun g _ =>
      Measure.rnDeriv_lt_top (μg g) lam
    -- For lam-a.e. u, pg g u > 0 implies u + g ∈ interior K
    have hpg_int : ∀ g ∈ G, ∀ᵐ u ∂lam, 0 < pg g u → u + g ∈ interior K := by
      intro g hg
      have hmeas_s : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | u + g ∉ interior K} :=
        isOpen_interior.measurableSet.compl.preimage (measurable_add_const g)
      have hnull : μg g {u | u + g ∉ interior K} = 0 := by
        unfold μg
        rw [Measure.map_apply (measurable_sub_const g) hmeas_s]
        have hpre : (fun t => t - g) ⁻¹' {u | u + g ∉ interior K} = (interior K)ᶜ := by
          ext t; simp
        rw [hpre, hμUc]
      have hzero_int : ∫⁻ u in {u | u + g ∉ interior K}, (μg g).rnDeriv lam u ∂lam = 0 := by
        rw [Measure.setLIntegral_rnDeriv (hμg_ac g hg) {u | u + g ∉ interior K}, hnull]
      have hzero_ae : ∀ᵐ u ∂(lam.restrict {u | u + g ∉ interior K}),
          (μg g).rnDeriv lam u = 0 :=
        (lintegral_eq_zero_iff (Measure.measurable_rnDeriv (μg g) lam)).mp hzero_int
      rw [ae_restrict_iff' hmeas_s] at hzero_ae
      filter_upwards [hzero_ae] with u hu hpos
      by_contra hnot
      have h0 := hu hnot
      simp [pg, h0] at hpos
    -- Combine a.e. conditions across finite G
    have hae_good : ∀ᵐ u ∂lam, ∀ g ∈ G,
        ((μg g).rnDeriv lam u < ⊤) ∧ (0 < pg g u → u + g ∈ interior K) :=
      ae_ball_finset lam G _ fun g hg => (hpg_lt_top g hg).and (hpg_int g hg)
    -- Pointwise weighted inequality for a.e. u
    let GX : Finset (EuclideanSpace ℝ (Fin d)) := G.biUnion fun g => X.image fun x => g + x
    let GQ : Finset (EuclideanSpace ℝ (Fin d)) := G.biUnion fun g => Q.image fun q => g + q
    have hpt : ∀ᵐ u ∂lam,
        ∑ g ∈ G, b₀ (u + g) * pg g u ≤
          (∑ z ∈ GX, ((X.filter fun x => z - x ∈ G).sup
            fun x => (μg (z - x)).rnDeriv lam u).toReal) -
          (∑ z ∈ GQ, ((Q.filter fun q => z - q ∈ G).sup
            fun q => (μg (z - q)).rnDeriv lam u).toReal) := by
      filter_upwards [hae_good] with u hu
      let Gpos : Finset (EuclideanSpace ℝ (Fin d)) := G.filter fun g => 0 < pg g u
      let S : Finset (EuclideanSpace ℝ (Fin d)) := Gpos.image fun g => u + g
      have hS_int : (S : Set _) ⊆ interior K := by
        intro t ht
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨g, hg, rfl⟩
        exact (hu g (Finset.mem_filter.mp hg).1).2 (Finset.mem_filter.mp hg).2
      let pS (t : EuclideanSpace ℝ (Fin d)) : ℝ := pg (t - u) u
      have hpS_nn : ∀ t ∈ S, 0 ≤ pS t := fun t _ => hpg_nn (t - u) u
      have hwf := weighted_finite_transfer hQ b₀ hfin₀ S hS_int pS hpS_nn
      -- Rewrite LHS of hwf to ∑ g ∈ G, b₀ (u + g) * pg g u
      have hLHS : ∑ t ∈ S, b₀ t * pS t = ∑ g ∈ G, b₀ (u + g) * pg g u := by
        rw [Finset.sum_image (fun g₁ _ g₂ _ h => add_left_cancel h)]
        have hcongr : ∑ g ∈ Gpos, b₀ (u + g) * pS (u + g) = ∑ g ∈ Gpos, b₀ (u + g) * pg g u :=
          Finset.sum_congr rfl fun g _ => by simp [pS]
        rw [hcongr]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun g hgG hnot => ?_
        have h0 : pg g u = 0 := by
          have : ¬ 0 < pg g u := fun h => hnot (Finset.mem_filter.mpr ⟨hgG, h⟩)
          linarith [hpg_nn g u]
        simp [h0]
      -- Helper to match fold max with Finset.sup .toReal for any A ⊆ X
      have hmatch : ∀ (A : Finset (EuclideanSpace ℝ (Fin d)))
          (GA : Finset (EuclideanSpace ℝ (Fin d))),
          GA = G.biUnion (fun g => A.image fun a => g + a) →
          ∑ y ∈ S.biUnion (fun t => A.image fun a => t + a),
              (S.filter fun t => y - t ∈ A).fold max (0 : ℝ) pS =
            ∑ z ∈ GA, ((A.filter fun a => z - a ∈ G).sup
              fun a => (μg (z - a)).rnDeriv lam u).toReal := by
        intro A GA hGA
        let GA_pos : Finset (EuclideanSpace ℝ (Fin d)) :=
          Gpos.biUnion (fun g => A.image fun a => g + a)
        have himg_eq : S.biUnion (fun t => A.image fun a => t + a) = GA_pos.image (fun z => u + z) := by
          ext y
          simp only [S, GA_pos, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨t, ⟨g, hg, rfl⟩, a, ha, rfl⟩
            exact ⟨g + a, ⟨g, hg, a, ha, rfl⟩, by abel⟩
          · rintro ⟨z, ⟨g, hg, a, ha, rfl⟩, rfl⟩
            exact ⟨u + g, ⟨g, hg, rfl⟩, a, ha, by abel⟩
        rw [himg_eq, Finset.sum_image (fun z₁ _ z₂ _ h => add_left_cancel h)]
        have hGA_pos_sub : GA_pos ⊆ GA := by
          rw [hGA]
          exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
        -- Helper: for any z ∈ GA, the fold on S equals the sup on A.filter (z - a ∈ G)
        have hterm : ∀ z ∈ GA,
            (S.filter fun t => (u + z) - t ∈ A).fold max (0 : ℝ) pS =
              ((A.filter fun a => z - a ∈ G).sup fun a => (μg (z - a)).rnDeriv lam u).toReal := by
          intro z _
          have hfin_sup : ((A.filter fun a => z - a ∈ G).sup
              fun a => (μg (z - a)).rnDeriv lam u) < ⊤ := by
            rw [Finset.sup_lt_iff (ENNReal.zero_lt_top)]
            intro a ha
            exact (hu (z - a) (Finset.mem_filter.mp ha).2).1
          apply le_antisymm
          · -- fold ≤ sup.toReal
            have hfold_le' : ∀ (T : Finset (EuclideanSpace ℝ (Fin d))) (c : ℝ),
                0 ≤ c → (∀ t ∈ T, pS t ≤ c) → T.fold max (0 : ℝ) pS ≤ c := by
              intro T c hc hT
              induction T using Finset.induction_on with
              | empty => simpa using hc
              | @insert a s ha ih =>
                rw [Finset.fold_insert ha]
                exact max_le (hT a (Finset.mem_insert_self a s))
                  (ih fun t ht => hT t (Finset.mem_insert_of_mem ht))
            apply hfold_le' _ _ ENNReal.toReal_nonneg
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htS, hsubA⟩
            rcases Finset.mem_image.mp htS with ⟨g, hg, rfl⟩
            have hgG : g ∈ G := (Finset.mem_filter.mp hg).1
            set a := (u + z) - (u + g)
            have ha_eq : z - a = g := by dsimp [a]; abel
            have ha_mem : a ∈ A.filter fun a => z - a ∈ G :=
              Finset.mem_filter.mpr ⟨hsubA, ha_eq ▸ hgG⟩
            have hle_enn : (μg g).rnDeriv lam u ≤
                (A.filter fun a => z - a ∈ G).sup fun a => (μg (z - a)).rnDeriv lam u := by
              rw [← ha_eq]
              exact Finset.le_sup (f := fun a => (μg (z - a)).rnDeriv lam u) ha_mem
            simpa [pS, pg] using ENNReal.toReal_mono (ne_of_lt hfin_sup) hle_enn
          · -- sup.toReal ≤ fold
            have hfold_nn : 0 ≤ (S.filter fun t => (u + z) - t ∈ A).fold max (0 : ℝ) pS := by
              generalize (S.filter fun t => (u + z) - t ∈ A) = T
              induction T using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
            by_cases hsup0 : ((A.filter fun a => z - a ∈ G).sup
                fun a => (μg (z - a)).rnDeriv lam u) = 0
            · simp [hsup0, hfold_nn]
            · have hneA : (A.filter fun a => z - a ∈ G).Nonempty := by
                by_contra h
                rw [Finset.not_nonempty_iff_eq_empty] at h
                simp [h] at hsup0
              obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup _ hneA
                (fun a => (μg (z - a)).rnDeriv lam u)
              rw [hmax]
              have hg0G : z - a₀ ∈ G := (Finset.mem_filter.mp ha₀).2
              have ha0A : a₀ ∈ A := (Finset.mem_filter.mp ha₀).1
              have hpos0 : 0 < pg (z - a₀) u := by
                have hne0 : (μg (z - a₀)).rnDeriv lam u ≠ 0 := by rw [← hmax]; exact hsup0
                exact ENNReal.toReal_pos hne0 (ne_of_lt (hu (z - a₀) hg0G).1)
              have ht0_mem : u + (z - a₀) ∈ S.filter fun t => (u + z) - t ∈ A := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨hg0G, hpos0⟩), ?_⟩
                have : (u + z) - (u + (z - a₀)) = a₀ := by abel
                rwa [this]
              have hge : pS (u + (z - a₀)) ≤ (S.filter fun t => (u + z) - t ∈ A).fold max (0 : ℝ) pS := by
                clear hsup0 hmax hneA
                generalize (S.filter fun t => (u + z) - t ∈ A) = T at ht0_mem ⊢
                induction T using Finset.induction_on with
                | empty => exact absurd ht0_mem (Finset.notMem_empty _)
                | @insert b s hb ih =>
                  rw [Finset.fold_insert hb]
                  rcases Finset.mem_insert.mp ht0_mem with rfl | hs
                  · exact le_max_left _ _
                  · exact le_max_of_le_right (ih hs)
              simpa [pS, pg] using hge
        have hzero_out : ∀ z ∈ GA, z ∉ GA_pos →
            ((A.filter fun a => z - a ∈ G).sup fun a => (μg (z - a)).rnDeriv lam u).toReal = 0 := by
          intro z _ hznot
          have hsup0 : ((A.filter fun a => z - a ∈ G).sup fun a => (μg (z - a)).rnDeriv lam u) = 0 := by
            apply le_antisymm _ bot_le
            refine Finset.sup_le fun a ha => ?_
            have hgG : z - a ∈ G := (Finset.mem_filter.mp ha).2
            have haA : a ∈ A := (Finset.mem_filter.mp ha).1
            have hnotpos : ¬ 0 < pg (z - a) u := fun hpos => by
              apply hznot
              refine Finset.mem_biUnion.mpr ⟨z - a, Finset.mem_filter.mpr ⟨hgG, hpos⟩,
                Finset.mem_image.mpr ⟨a, haA, by abel⟩⟩
            have h0 : pg (z - a) u = 0 := le_antisymm (not_lt.mp hnotpos) (hpg_nn _ _)
            have hlt := (hu (z - a) hgG).1
            by_contra hne0
            have hne0' : (μg (z - a)).rnDeriv lam u ≠ 0 := fun h => hne0 (by simp [h])
            have := ENNReal.toReal_pos hne0' (ne_of_lt hlt)
            linarith
          simp [hsup0]
        calc
          ∑ z ∈ GA_pos, (S.filter fun t => (u + z) - t ∈ A).fold max (0 : ℝ) pS
              = ∑ z ∈ GA_pos, ((A.filter fun a => z - a ∈ G).sup
                  fun a => (μg (z - a)).rnDeriv lam u).toReal :=
            Finset.sum_congr rfl fun z hz => hterm z (hGA_pos_sub hz)
          _ = ∑ z ∈ GA, ((A.filter fun a => z - a ∈ G).sup
                  fun a => (μg (z - a)).rnDeriv lam u).toReal :=
            Finset.sum_subset hGA_pos_sub fun z hz hnot => hzero_out z hz hnot
      rw [hLHS, hmatch X GX rfl, hmatch Q GQ rfl] at hwf
      exact hwf
    -- Now integrate hpt with respect to lam!
    have hint_L : ∀ g ∈ G, Integrable (fun u => b₀ (u + g) * pg g u) lam := by
      intro g hg
      have hmeas : Measurable (fun u => b₀ (u + g) * pg g u) :=
        (hb₀_meas.comp (continuous_id.add continuous_const).measurable).mul (hpg_meas g)
      have hint_pg : Integrable (pg g) lam := by
        refine ⟨(hpg_meas g).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        calc
          ∫⁻ u, ‖pg g u‖ₑ ∂lam
              = ∫⁻ u, (μg g).rnDeriv lam u ∂lam := by
            refine lintegral_congr_ae ?_
            filter_upwards [hpg_lt_top g hg] with u hu
            rw [Real.eNorm_eq_ofReal (hpg_nn g u), ENNReal.ofReal_toReal (ne_of_lt hu)]
          _ ≤ μg g Set.univ := Measure.lintegral_rnDeriv_le
          _ < ⊤ := measure_lt_top _ _
      exact (hint_pg.const_mul (max M 0)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (mul_nonneg (hb₀_nn _) (hpg_nn _ _))]
          calc b₀ (u + g) * pg g u ≤ max M 0 * pg g u :=
            mul_le_mul_of_nonneg_right (hb₀_bdd _) (hpg_nn _ _))
    have hint_sup : ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)),
        Integrable (fun u => ((A.filter fun a => z - a ∈ G).sup
          fun a => (μg (z - a)).rnDeriv lam u).toReal) lam := by
      intro A z
      have hmeas : Measurable (fun u => ((A.filter fun a => z - a ∈ G).sup
          fun a => (μg (z - a)).rnDeriv lam u).toReal) :=
        (measurable_finset_sup _ _ fun _ _ => Measure.measurable_rnDeriv _ _).ennreal_toReal
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∫⁻ u, ‖((A.filter fun a => z - a ∈ G).sup
            fun a => (μg (z - a)).rnDeriv lam u).toReal‖ₑ ∂lam ≤
          ∫⁻ u, (A.filter fun a => z - a ∈ G).sup fun a => (μg (z - a)).rnDeriv lam u ∂lam := by
        refine lintegral_mono fun u => ?_
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      have hle2 : ∫⁻ u, (A.filter fun a => z - a ∈ G).sup fun a => (μg (z - a)).rnDeriv lam u ∂lam ≤
          ∑ a ∈ A.filter (fun a => z - a ∈ G), ∫⁻ u, (μg (z - a)).rnDeriv lam u ∂lam := by
        rw [← lintegral_finset_sum_local lam _ _ fun _ _ => Measure.measurable_rnDeriv _ _]
        exact lintegral_mono fun u => Finset.sup_le fun a ha =>
          Finset.single_le_sum (f := fun b => (μg (z - b)).rnDeriv lam u) (fun _ _ => zero_le) ha
      have hle3 : ∑ a ∈ A.filter (fun a => z - a ∈ G), ∫⁻ u, (μg (z - a)).rnDeriv lam u ∂lam < ⊤ :=
        ENNReal.sum_lt_top.mpr fun a _ =>
          lt_of_le_of_lt Measure.lintegral_rnDeriv_le (measure_lt_top _ _)
      exact lt_of_le_of_lt (hle.trans hle2) hle3
    have hint_sum_int : ∀ (s : Finset (EuclideanSpace ℝ (Fin d)))
        (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ a ∈ s, Integrable (f a) lam) →
        Integrable (fun u => ∑ a ∈ s, f a u) lam ∧
          ∫ u, (∑ a ∈ s, f a u) ∂lam = ∑ a ∈ s, ∫ u, f a u ∂lam := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 := hf a (Finset.mem_insert_self a s)
        have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
        simp_rw [Finset.sum_insert ha]
        exact ⟨h1.add h2.1, by rw [integral_add h1 h2.1, h2.2]⟩
    have hL_sum := hint_sum_int G (fun g u => b₀ (u + g) * pg g u) hint_L
    have hX_sum := hint_sum_int GX
      (fun z u => ((X.filter fun x => z - x ∈ G).sup fun x => (μg (z - x)).rnDeriv lam u).toReal)
      (fun z _ => hint_sup X z)
    have hQ_sum := hint_sum_int GQ
      (fun z u => ((Q.filter fun q => z - q ∈ G).sup fun q => (μg (z - q)).rnDeriv lam u).toReal)
      (fun z _ => hint_sup Q z)
    have hint_int := integral_mono_ae hL_sum.1 (hX_sum.1.sub hQ_sum.1) hpt
    dsimp only [Pi.sub_apply] at hint_int
    rw [hL_sum.2, integral_sub hX_sum.1 hQ_sum.1, hX_sum.2, hQ_sum.2] at hint_int
    -- Evaluate LHS integral: ∑ g ∈ G, ∫ u, b₀ (u + g) * pg g u ∂lam = #G * ∫ t, b₀ t ∂μ
    have hLHS_eval : ∑ g ∈ G, ∫ u, b₀ (u + g) * pg g u ∂lam =
        ((2 * N + 1 : ℝ) ^ r) * ∫ t, b₀ t ∂μ := by
      have hterm_g : ∀ g ∈ G, ∫ u, b₀ (u + g) * pg g u ∂lam = ∫ t, b₀ t ∂μ := by
        intro g hg
        have hmeas_shift : Measurable (fun u => b₀ (u + g)) :=
          hb₀_meas.comp (measurable_add_const g)
        have h1 : ∫ u, b₀ (u + g) * pg g u ∂lam = ∫ u, b₀ (u + g) ∂(μg g) := by
          rw [integral_eq_lintegral_of_nonneg_ae
              (Filter.Eventually.of_forall fun u => mul_nonneg (hb₀_nn _) (hpg_nn _ _))
              (hmeas_shift.mul (hpg_meas g)).aestronglyMeasurable,
            integral_eq_lintegral_of_nonneg_ae
              (Filter.Eventually.of_forall fun u => hb₀_nn _)
              hmeas_shift.aestronglyMeasurable]
          congr 1
          have hwith_g : lam.withDensity ((μg g).rnDeriv lam) = μg g :=
            Measure.withDensity_rnDeriv_eq (μg g) lam (hμg_ac g hg)
          have hmeas_ofR : Measurable (fun u => ENNReal.ofReal (b₀ (u + g))) :=
            ENNReal.measurable_ofReal.comp hmeas_shift
          rw [← hwith_g, lintegral_withDensity_eq_lintegral_mul lam
            (Measure.measurable_rnDeriv (μg g) lam) hmeas_ofR]
          refine lintegral_congr_ae ?_
          filter_upwards [hpg_lt_top g hg] with u hu
          rw [ENNReal.ofReal_mul (hb₀_nn _), ENNReal.ofReal_toReal (ne_of_lt hu), mul_comm]
          rfl
        rw [h1]
        unfold μg
        rw [integral_map (measurable_sub_const g).aemeasurable hmeas_shift.aestronglyMeasurable]
        simp
      rw [Finset.sum_congr rfl hterm_g, Finset.sum_const, nsmul_eq_mul, hbox_card N]
      push_cast; rfl
    -- Evaluate each sup integral via measureUnionMass_eq_sub_shift
    have hsup_eval : ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)),
        ∫ u, ((A.filter fun a => z - a ∈ G).sup
          fun a => (μg (z - a)).rnDeriv lam u).toReal ∂lam =
        measureUnionMass μ (A.filter fun a => z - a ∈ G) := by
      intro A z
      have hfin_ae : ∀ᵐ u ∂lam, ((A.filter fun a => z - a ∈ G).sup
          fun a => (μg (z - a)).rnDeriv lam u) < ⊤ := by
        filter_upwards [hae_good] with u hu
        rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
        intro a ha
        exact (hu (z - a) (Finset.mem_filter.mp ha).2).1
      rw [integral_toReal
        (measurable_finset_sup _ _ fun _ _ => Measure.measurable_rnDeriv _ _).aemeasurable hfin_ae]
      exact measureUnionMass_eq_sub_shift μ lam (A.filter fun a => z - a ∈ G) z
        fun a ha => hμg_ac (z - a) (Finset.mem_filter.mp ha).2
    -- Upper bound GX sum
    have hGX_card : GX.card ≤ (2 * (N + C) + 1) ^ r := by
      have hsub : GX ⊆ (box (N + C)).image (fun p => p + x₀) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨g, hgG, hgx⟩
        rcases Finset.mem_image.mp hgx with ⟨x, hxX, rfl⟩
        rcases Finset.mem_image.mp hgG with ⟨a, haBox, rfl⟩
        refine Finset.mem_image.mpr ⟨(∑ i : Fin r, (a i : ℝ) • w i) + (x - x₀), ?_, by abel⟩
        refine Finset.mem_image.mpr ⟨fun i => a i + cx x i, ?_, ?_⟩
        · rw [Fintype.mem_piFinset] at haBox ⊢
          intro i
          have hai := Finset.mem_Icc.mp (haBox i)
          have hci := abs_le.mp (hcx_le x hxX i)
          rw [Finset.mem_Icc]
          constructor <;> omega
        · rw [hcx x hxX, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; rw [add_smul]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq (hbox_card (N + C))))
    have hX_sum_le :
        ∑ z ∈ GX, ∫ u, ((X.filter fun a => z - a ∈ G).sup
          fun a => (μg (z - a)).rnDeriv lam u).toReal ∂lam ≤
        ((2 * (N + C) + 1 : ℝ) ^ r) * measureUnionMass μ X := by
      calc
        ∑ z ∈ GX, ∫ u, ((X.filter fun a => z - a ∈ G).sup
            fun a => (μg (z - a)).rnDeriv lam u).toReal ∂lam
            = ∑ z ∈ GX, measureUnionMass μ (X.filter fun a => z - a ∈ G) :=
          Finset.sum_congr rfl fun z _ => hsup_eval X z
        _ ≤ ∑ _z ∈ GX, measureUnionMass μ X :=
          Finset.sum_le_sum fun z _ => measureUnionMass_mono μ (Finset.filter_subset _ _)
        _ = (GX.card : ℝ) * measureUnionMass μ X := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * (N + C) + 1 : ℝ) ^ r) * measureUnionMass μ X := by
          have hVX_nn : 0 ≤ measureUnionMass μ X := ENNReal.toReal_nonneg
          have hcast : (GX.card : ℝ) ≤ (2 * (N + C) + 1 : ℝ) ^ r := by exact_mod_cast hGX_card
          exact mul_le_mul_of_nonneg_right hcast hVX_nn
    -- Lower bound GQ sum
    have hQ_sum_ge :
        ((2 * (N - C) + 1 : ℝ) ^ r) * measureUnionMass μ Q ≤
        ∑ z ∈ GQ, ∫ u, ((Q.filter fun a => z - a ∈ G).sup
          fun a => (μg (z - a)).rnDeriv lam u).toReal ∂lam := by
      by_cases hQempty : Q = ∅
      · subst hQempty
        simp [measureUnionMass_empty, GQ]
      · have hQne : Q.Nonempty := Finset.ne_empty_iff_nonempty.mp hQempty
        let Ginner : Finset (EuclideanSpace ℝ (Fin d)) := (box (N - C)).image (fun p => p + x₀)
        have hGinner_card : Ginner.card = (2 * (N - C) + 1) ^ r := by
          rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => add_right_cancel h), hbox_card (N - C)]
        have hGinner_all : ∀ z ∈ Ginner, ∀ q ∈ Q, z - q ∈ G := by
          intro z hz q hqQ
          rcases Finset.mem_image.mp hz with ⟨p, hpBox, rfl⟩
          rcases Finset.mem_image.mp hpBox with ⟨a, haBox, rfl⟩
          refine Finset.mem_image.mpr ⟨fun i => a i - cx q i, ?_, ?_⟩
          · rw [Fintype.mem_piFinset] at haBox ⊢
            intro i
            have hai := Finset.mem_Icc.mp (haBox i)
            have hci := abs_le.mp (hcx_le q (hQ hqQ) i)
            rw [Finset.mem_Icc]
            constructor <;> omega
          · have hsub : (∑ i : Fin r, (a i : ℝ) • w i) + x₀ - q =
                (∑ i : Fin r, (a i : ℝ) • w i) - (q - x₀) := by abel
            rw [hsub, hcx q (hQ hqQ), ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast; rw [sub_smul]
        have hGinner_sub : Ginner ⊆ GQ := by
          intro z hz
          obtain ⟨q₀, hq₀⟩ := hQne
          exact Finset.mem_biUnion.mpr ⟨z - q₀, hGinner_all z hz q₀ hq₀,
            Finset.mem_image.mpr ⟨q₀, hq₀, by abel⟩⟩
        calc
          ((2 * (N - C) + 1 : ℝ) ^ r) * measureUnionMass μ Q
              = (Ginner.card : ℝ) * measureUnionMass μ Q := by
            rw [hGinner_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hCN]
            push_cast; rfl
          _ = ∑ _z ∈ Ginner, measureUnionMass μ Q := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ z ∈ Ginner, measureUnionMass μ (Q.filter fun a => z - a ∈ G) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [Finset.filter_true_of_mem fun q hq => hGinner_all z hz q hq]
          _ ≤ ∑ z ∈ GQ, measureUnionMass μ (Q.filter fun a => z - a ∈ G) :=
            Finset.sum_le_sum_of_subset_of_nonneg hGinner_sub fun z _ _ => ENNReal.toReal_nonneg
          _ = ∑ z ∈ GQ, ∫ u, ((Q.filter fun a => z - a ∈ G).sup
                fun a => (μg (z - a)).rnDeriv lam u).toReal ∂lam :=
            Finset.sum_congr rfl fun z _ => (hsup_eval Q z).symm
    rw [hLHS_eval] at hint_int
    linarith
  -- Step 4: Divide by (2N+1)^r and take N → ∞
  have hlim_ratio : ∀ (c : ℤ),
      Filter.Tendsto (fun N : ℕ => ((2 * (N : ℝ) + 2 * (c : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r)
        Filter.atTop (nhds 1) := by
    intro c
    have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + (2 * (c : ℝ)) / (2 * (N : ℝ) + 1))
        Filter.atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hden : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have h2 : Filter.Tendsto (fun N : ℕ => (2 * (N : ℝ) + 2 * (c : ℝ) + 1) / (2 * (N : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      refine (by simpa using h1 : Filter.Tendsto
        (fun N : ℕ => (1 : ℝ) + (2 * (c : ℝ)) / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 1)).congr fun N => ?_
      have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    simpa using h2.pow r
  have hlim_rhs : Filter.Tendsto
      (fun N : ℕ =>
        ((2 * ((N + C : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r * measureUnionMass μ X -
        ((2 * ((N - C : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r * measureUnionMass μ Q)
      Filter.atTop (nhds (1 * measureUnionMass μ X - 1 * measureUnionMass μ Q)) := by
    have hplus : Filter.Tendsto
        (fun N : ℕ => ((2 * ((N + C : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r)
        Filter.atTop (nhds 1) := by
      refine (hlim_ratio (C : ℤ)).congr fun N => ?_
      congr 1; push_cast; ring
    have hminus : Filter.Tendsto
        (fun N : ℕ => ((2 * ((N - C : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r)
        Filter.atTop (nhds 1) := by
      refine (hlim_ratio (-(C : ℤ))).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop C] with N hCN
      congr 1
      rw [Nat.cast_sub hCN]
      push_cast; ring
    exact (hplus.mul_const _).sub (hminus.mul_const _)
  rw [one_mul, one_mul] at hlim_rhs
  refine ge_of_tendsto hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop C] with N hCN
  have hpos : (0 : ℝ) < (2 * (N : ℝ) + 1) ^ r := by positivity
  have hineq := hbox_ineq N hCN
  have hdiv : ∫ t, b₀ t ∂μ ≤
      (((2 * ((N + C : ℕ) : ℝ) + 1) ^ r) * measureUnionMass μ X -
       ((2 * ((N - C : ℕ) : ℝ) + 1) ^ r) * measureUnionMass μ Q) / (2 * (N : ℝ) + 1) ^ r := by
    rw [le_div_iff₀ hpos, mul_comm, Nat.cast_add, Nat.cast_sub hCN]
    exact hineq
  have hrhs_eq :
      (((2 * ((N + C : ℕ) : ℝ) + 1) ^ r) * measureUnionMass μ X -
       ((2 * ((N - C : ℕ) : ℝ) + 1) ^ r) * measureUnionMass μ Q) / (2 * (N : ℝ) + 1) ^ r =
      ((2 * ((N + C : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r * measureUnionMass μ X -
      ((2 * ((N - C : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ r * measureUnionMass μ Q := by
    rw [sub_div, mul_div_right_comm, mul_div_right_comm, div_pow, div_pow]
  rwa [hrhs_eq] at hdiv

end HadwigerThreeClasses
