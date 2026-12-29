-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.BipartiteCollisions
public import HadwigerThreeClasses.Rigidity

/-!
# Two Successive Lists and a Fourth Antipodal Class (Section 5)

Proves Theorem 1.5 (`four`): both the measure/exclusivity bounds (`theorem_1_5_measure_proof`)
and the rigidity conclusion (`theorem_1_5_rigidity_proof`).
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped Classical

variable {d : ℕ}

private lemma affine_linear_sub (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (y x : EuclideanSpace ℝ (Fin d)) :
    f.linear (y - x) = f y - f x := by
  simpa only [vsub_eq_sub] using f.linear_apply_vsub y x

private lemma slack_pos_of_mem_interior
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (hf : IsSupportingSlack K f)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ interior K) :
    0 < f u := by
  rcases hf with ⟨hlin, hnn, ⟨x₀, _, hfx₀⟩⟩
  have hmax : ∀ z ∈ K, (-f.linear) z ≤ (-f.linear) x₀ := by
    intro z hzK
    have hsub : f.linear z - f.linear x₀ = f z - f x₀ := by
      rw [← map_sub, affine_linear_sub]
    have hfz : 0 ≤ f z := hnn z hzK
    simp only [LinearMap.neg_apply]
    linarith
  have hlt : (-f.linear) u < (-f.linear) x₀ :=
    linear_lt_of_mem_interior hu hmax (neg_ne_zero.mpr hlin)
  have hsub : f.linear u - f.linear x₀ = f u - f x₀ := by
    rw [← map_sub, affine_linear_sub]
  simp only [LinearMap.neg_apply] at hlt
  linarith

private lemma slack_lt_one_of_mem_interior
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (hf : IsSupportingSlack K f) (hm : IsMaxOneOn K f)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ interior K) :
    f u < 1 := by
  rcases hm with ⟨hle1, ⟨x₁, _, hfx₁⟩⟩
  have hmax : ∀ z ∈ K, f.linear z ≤ f.linear x₁ := by
    intro z hzK
    have hsub : f.linear z - f.linear x₁ = f z - f x₁ := by
      rw [← map_sub, affine_linear_sub]
    have hfz : f z ≤ 1 := hle1 z hzK
    linarith
  have hlt : f.linear u < f.linear x₁ :=
    linear_lt_of_mem_interior hu hmax hf.1
  have hsub : f.linear u - f.linear x₁ = f u - f x₁ := by
    rw [← map_sub, affine_linear_sub]
  linarith

private lemma passesAt_of_add_mem_interior
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    {x v u : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) (hu : u ∈ interior K) (hEq : x + v = u) :
    PassesAt F v x := by
  intro f hf
  rcases hF.1 x hx f hf with ⟨hsupp, hfx0, _⟩
  have hv : v = u - x := by rw [← hEq, add_sub_cancel_left]
  rw [hv, affine_linear_sub, hfx0, sub_zero]
  exact slack_pos_of_mem_interior hsupp hu

private lemma isColorable_mono
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {Y X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hYX : Y ⊆ X) (hcol : IsColorable K X k) :
    IsColorable K Y k := by
  rcases hcol with ⟨c, hc⟩
  exact ⟨fun y => c ⟨y.1, hYX y.2⟩, fun x y hxy => hc ⟨x.1, hYX x.2⟩ ⟨y.1, hYX y.2⟩ hxy⟩

private lemma validChosenSlacks_mono
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {Y X : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hYX : Y ⊆ X) (hF : ValidChosenSlacks K X F) :
    ValidChosenSlacks K Y F :=
  ⟨fun x hx => hF.1 x (hYX hx),
   fun v => let ⟨w, hw⟩ := hF.2 v; ⟨w, fun x hx => hw x (hYX hx)⟩⟩

private lemma exclusive_unique
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    {t x z p : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) (ht : t ∈ interior K) (hexcl : IsExclusiveAt K X t x)
    (hz : z ∈ X) (hp : p ∈ interior K) (heq : p + z = t + x) :
    z = x ∧ p = t := by
  classical
  unfold IsExclusiveAt at hexcl
  rcases Finset.card_eq_one.mp hexcl with ⟨a, ha⟩
  have hx_mem : x ∈ X.filter (fun y => t + x ∈ (fun q => q + y) '' interior K) :=
    Finset.mem_filter.mpr ⟨hx, ⟨t, ht, rfl⟩⟩
  have hz_mem : z ∈ X.filter (fun y => t + x ∈ (fun q => q + y) '' interior K) :=
    Finset.mem_filter.mpr ⟨hz, ⟨p, hp, heq⟩⟩
  rw [ha, Finset.mem_singleton] at hx_mem hz_mem
  have hzx : z = x := hz_mem.trans hx_mem.symm
  refine ⟨hzx, ?_⟩
  rw [hzx] at heq
  exact add_right_cancel heq

private lemma measurableSet_isExclusiveAt
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {t : EuclideanSpace ℝ (Fin d) | IsExclusiveAt K X t u} := by
  classical
  let S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x => {t | t + u ∈ (fun p => p + x) '' interior K}
  have hS_meas : ∀ x, MeasurableSet (S x) := by
    intro x
    have hS_eq : S x = (fun t => t + u - x) ⁻¹' interior K := by
      ext t
      simp only [S, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨p, hp, hpx⟩
        have hpeq : p = t + u - x := by rw [← hpx, add_sub_cancel_right]
        rwa [← hpeq]
      · intro ht
        exact ⟨t + u - x, ht, sub_add_cancel (t + u) x⟩
    rw [hS_eq]
    exact (isOpen_interior.preimage
      ((continuous_id.add continuous_const).sub continuous_const)).measurableSet
  have hEq : {t | IsExclusiveAt K X t u} =
      ⋃ x ∈ X, (S x ∩ ⋂ y ∈ X.erase x, (S y)ᶜ) := by
    ext t
    simp only [S, IsExclusiveAt, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro hcard
      rcases Finset.card_eq_one.mp hcard with ⟨x, hx_eq⟩
      have hx_in : x ∈ X.filter (fun z => t + u ∈ (fun p => p + z) '' interior K) := by
        rw [hx_eq]
        exact Finset.mem_singleton_self x
      rcases Finset.mem_filter.mp hx_in with ⟨hxX, htSx⟩
      refine ⟨x, hxX, htSx, fun y hy_er htSy => ?_⟩
      rcases Finset.mem_erase.mp hy_er with ⟨hy_ne, hyX⟩
      have hy_in : y ∈ X.filter (fun z => t + u ∈ (fun p => p + z) '' interior K) :=
        Finset.mem_filter.mpr ⟨hyX, htSy⟩
      rw [hx_eq, Finset.mem_singleton] at hy_in
      exact hy_ne hy_in
    · rintro ⟨x, hxX, htSx, hrest⟩
      suffices hfilt : X.filter (fun z => t + u ∈ (fun p => p + z) '' interior K) = {x} by
        rw [hfilt, Finset.card_singleton]
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzX, htSz⟩
        by_contra hne
        exact hrest z (Finset.mem_erase.mpr ⟨hne, hzX⟩) htSz
      · rintro rfl
        exact ⟨hxX, htSx⟩
  rw [hEq]
  exact X.measurableSet_biUnion fun x _ =>
    (hS_meas x).inter ((X.erase x).measurableSet_biInter fun y _ => (hS_meas y).compl)

private lemma measurableSet_exclusivitySet
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (exclusivitySet K X u v) := by
  have hEq : exclusivitySet K X u v =
      interior K ∩ ({t | IsExclusiveAt K X t u} ∩ {t | IsExclusiveAt K X t v}) := by
    ext t
    simp only [exclusivitySet, Set.mem_setOf_eq, Set.mem_inter_iff]
  rw [hEq]
  exact isOpen_interior.measurableSet.inter
    ((measurableSet_isExclusiveAt K X u).inter (measurableSet_isExclusiveAt K X v))

private lemma normalizedVolume_exclusivitySet_toReal
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) :
    (normalizedVolume K (exclusivitySet K P u v)).toReal / 2 =
      (volume (exclusivitySet K P u v)).toReal / (2 * (volume K).toReal) := by
  let E := exclusivitySet K P u v
  have hE_meas : MeasurableSet E := measurableSet_exclusivitySet K P u v
  have hE_sub : E ⊆ K := fun _ ht => interior_subset ht.1
  have hval : normalizedVolume K E = (volume K)⁻¹ * volume E := by
    unfold normalizedVolume
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE_meas,
      Set.inter_eq_self_of_subset_left hE_sub]
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

private def Active
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (t x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ q ∈ Q, ¬ PassesAt F (t - q) x

private noncomputable def tAct
    (Q T : Finset (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  open scoped Classical in
  T.filter (Active Q F t)

private def Excluded
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Fset Q T R : Finset (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (j t : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ t₀ ∈ Fset, ∃ w ∈ Fset, ∃ a ∈ T,
    Active Q F w a ∧ t₀ + j = w + a ∧
    ∃ (n : ℕ) (seq : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ k : Fin n, seq k ∈ R ∧ Compatible K j (seq k)) ∧
      t = t₀ + ∑ k : Fin n, (seq k - j)

private noncomputable def bSet
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Fset Q T R : Finset (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  open scoped Classical in
  R.filter (fun j => Active Q F t j ∧ ¬ Excluded K Fset Q T R F j t)

private lemma bSet_subset_R
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    {t : EuclideanSpace ℝ (Fin d)} :
    bSet K Fset Q T R F t ⊆ R := by
  unfold bSet
  exact Finset.filter_subset _ R

private lemma not_active_of_mem_Q
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Q : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F) (hQX : Q ⊆ X)
    {t q : EuclideanSpace ℝ (Fin d)} (ht : t ∈ interior K) (hq : q ∈ Q) :
    ¬ Active Q F t q := by
  intro hact
  exact hact q hq (passesAt_of_add_mem_interior hF (hQX hq) ht (add_sub_cancel q t))

private lemma not_mem_translate_Q_of_active
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Q : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    {t x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hact : Active Q F t x) :
    t + x ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K := by
  intro hmem
  simp only [Set.mem_iUnion, Set.mem_image] at hmem
  rcases hmem with ⟨q, hq, u, hu, huq⟩
  have hxv : x + (t - q) = u := by
    calc x + (t - q) = (t + x) - q := by abel
      _ = (u + q) - q := by rw [huq]
      _ = u := add_sub_cancel_right u q
  exact hact q hq (passesAt_of_add_mem_interior hF hx hu hxv)

private lemma excluded_base
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    {t w a j : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Fset) (hw : w ∈ Fset) (haT : a ∈ T) (haAct : Active Q F w a)
    (heq : t + j = w + a) :
    Excluded K Fset Q T R F j t :=
  ⟨t, ht, w, hw, a, haT, haAct, heq, 0, Fin.elim0, fun k => Fin.elim0 k, by simp⟩

private lemma excluded_step
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    {t s i j : EuclideanSpace ℝ (Fin d)}
    (hex : Excluded K Fset Q T R F j t)
    (hiR : i ∈ R) (hcomp : Compatible K j i) (heq : t + i = s + j) :
    Excluded K Fset Q T R F j s := by
  rcases hex with ⟨t₀, ht₀, w, hw, a, haT, haAct, ht₀eq, n, seq, hseq, htsum⟩
  refine ⟨t₀, ht₀, w, hw, a, haT, haAct, ht₀eq, n + 1, Fin.cases i seq, ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cases_zero]
      exact ⟨hiR, hcomp⟩
    · intro k₀
      simp only [Fin.cases_succ]
      exact hseq k₀
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hs_eq : s = t + (i - j) := by
      calc s = (s + j) - j := (add_sub_cancel_right s j).symm
        _ = (t + i) - j := by rw [heq]
        _ = t + (i - j) := by abel
    rw [hs_eq, htsum]
    abel

private lemma excluded_invariant
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hXK : (X : Set _) ⊆ K) (hFset : (Fset : Set _) ⊆ interior K)
    (hQT : Disjoint Q T) (hTR : Disjoint T R)
    (hQX : Q ⊆ X) (hTX : T ⊆ X) (hRX : R ⊆ X)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    (hmargin : SlackMarginCond K Q T R F)
    {j t : EuclideanSpace ℝ (Fin d)}
    (hjR : j ∈ R) (ht : t ∈ Fset)
    (hex : Excluded K Fset Q T R F j t) :
    ∃ a ∈ T, Active Q F t a ∧ PassesAt F (t - a) j := by
  rcases hex with ⟨t₀, ht₀, w, hw, a, haT, haAct, ht₀eq, n, seq, hseq, htsum⟩
  have ht_int : t ∈ interior K := hFset (Finset.mem_coe.mpr ht)
  have ht₀_int : t₀ ∈ interior K := hFset (Finset.mem_coe.mpr ht₀)
  have hw_int : w ∈ interior K := hFset (Finset.mem_coe.mpr hw)
  have haX : a ∈ X := hTX haT
  have hjX : j ∈ X := hRX hjR
  have haK : a ∈ K := hXK (Finset.mem_coe.mpr haX)
  have hjK : j ∈ K := hXK (Finset.mem_coe.mpr hjX)
  refine ⟨a, haT, ?_, ?_⟩
  · intro q hq hpass_a
    have hqX : q ∈ X := hQX hq
    have ha_ne_q : a ≠ q := fun h => Finset.disjoint_left.mp hQT hq (h ▸ haT)
    by_cases hcomp_aq : Compatible K a q
    · have hnot_pass_w : ¬ PassesAt F (w - q) a := haAct q hq
      unfold PassesAt at hnot_pass_w
      push_neg at hnot_pass_w
      rcases hnot_pass_w with ⟨f, hf, hfwq⟩
      rcases hF.1 a haX f hf with ⟨hf_supp, hfa0, hf_max1⟩
      have hfw_le_fq : f w ≤ f q := by
        rw [affine_linear_sub] at hfwq
        linarith
      have ha_ne_j : a ≠ j := fun h => Finset.disjoint_left.mp hTR haT (h ▸ hjR)
      have hcomp_aj : Compatible K a j := by
        rw [compatible_iff_inter_interior_nonempty hK.1 haK hjK ha_ne_j]
        exact ⟨w + a, ⟨w, hw_int, rfl⟩, ⟨t₀, ht₀_int, ht₀eq⟩⟩
      have hft₀_eq : f t₀ = f w - f j := by
        have h1 : f.linear (t₀ - a) = f.linear (w - j) := by
          congr 1
          calc t₀ - a = (t₀ + j) - j - a := by abel
            _ = (w + a) - j - a := by rw [ht₀eq]
            _ = w - j := by abel
        rw [affine_linear_sub, affine_linear_sub, hfa0, sub_zero] at h1
        exact h1
      have hft₀_pos : 0 < f t₀ := slack_pos_of_mem_interior hf_supp ht₀_int
      have hft_lt_one : f t < 1 := slack_lt_one_of_mem_interior hf_supp hf_max1 ht_int
      have hfj_lt_fq : f j < f q := by linarith
      have hsum_eq : ∑ k : Fin n, (f (seq k) - f j) = f t - f t₀ := by
        calc ∑ k : Fin n, (f (seq k) - f j)
            = ∑ k : Fin n, f.linear (seq k - j) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [affine_linear_sub]
          _ = f.linear (∑ k : Fin n, (seq k - j)) := (map_sum f.linear _ _).symm
          _ = f.linear (t - t₀) := by
                congr 1
                rw [htsum, add_sub_cancel_left]
          _ = f t - f t₀ := affine_linear_sub f t t₀
      have hsum_lt_one : ∑ k : Fin n, (f (seq k) - f j) < 1 := by linarith
      have hsum_le_fj : ∑ k : Fin n, (f (seq k) - f j) ≤ f j :=
        hmargin a haT j hjR hcomp_aj f hf ⟨q, hq, hcomp_aq, hfj_lt_fq⟩ n seq hseq hsum_lt_one
      have hft_le_fq : f t ≤ f q := by linarith
      have hftq_pos : 0 < f.linear (t - q) := hpass_a f hf
      rw [affine_linear_sub] at hftq_pos
      linarith
    · rcases hF.2 (t - q) with ⟨v_light, hv_light⟩
      have hil_a : Illuminates K v_light a := hv_light a haX hpass_a
      have hpass_q : PassesAt F (t - q) q :=
        passesAt_of_add_mem_interior hF hqX ht_int (add_sub_cancel q t)
      have hil_q : Illuminates K v_light q := hv_light q hqX hpass_q
      exact hcomp_aq ⟨ha_ne_q, v_light, hil_a, hil_q⟩
  · intro g hg
    rcases hF.1 j hjX g hg with ⟨hg_supp, hgj0, _⟩
    have hgw_pos : 0 < g w := slack_pos_of_mem_interior hg_supp hw_int
    have hgt₀a : g.linear (t₀ - a) = g w := by
      have h1 : t₀ - a = w - j := by
        calc t₀ - a = (t₀ + j) - j - a := by abel
          _ = (w + a) - j - a := by rw [ht₀eq]
          _ = w - j := by abel
      rw [h1, affine_linear_sub, hgj0, sub_zero]
    have hsum_nn : 0 ≤ ∑ k : Fin n, g.linear (seq k - j) := by
      refine Finset.sum_nonneg fun k _ => ?_
      have hseqK : seq k ∈ K := hXK (Finset.mem_coe.mpr (hRX (hseq k).1))
      rw [affine_linear_sub, hgj0, sub_zero]
      exact hg_supp.2.1 (seq k) hseqK
    have hta_eq : t - a = (t₀ - a) + ∑ k : Fin n, (seq k - j) := by
      rw [htsum]
      abel
    rw [hta_eq, map_add, map_sum, hgt₀a]
    exact add_pos_of_pos_of_nonneg hgw_pos hsum_nn

private lemma coverage_bound
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hXK : (X : Set _) ⊆ K) (hFset : (Fset : Set _) ⊆ interior K)
    (hQT : Disjoint Q T) (hTR : Disjoint T R)
    (hpart : X = Q ∪ T ∪ R)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    (hmargin : SlackMarginCond K Q T R F)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Fset) :
    minLights K X ≤ Q.card + (tAct Q T F t).card + minLights K (bSet K Fset Q T R F t) := by
  classical
  have hQX : Q ⊆ X := by
    rw [hpart]; exact (Finset.subset_union_left : Q ⊆ Q ∪ T).trans Finset.subset_union_left
  have hTX : T ⊆ X := by
    rw [hpart]; exact (Finset.subset_union_right : T ⊆ Q ∪ T).trans Finset.subset_union_left
  have hRX : R ⊆ X := by rw [hpart]; exact Finset.subset_union_right
  have ht_int : t ∈ interior K := hFset (Finset.mem_coe.mpr ht)
  rcases exists_finset_minLights hK (bSet K Fset Q T R F t) with ⟨VB, hVB_card, hVB_ill⟩
  let lightOf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun v => Classical.choose (hF.2 v)
  have hlightOf : ∀ (v x : EuclideanSpace ℝ (Fin d)), x ∈ X →
      PassesAt F v x → Illuminates K (lightOf v) x :=
    fun v => Classical.choose_spec (hF.2 v)
  let VQ : Finset (EuclideanSpace ℝ (Fin d)) := Q.image (fun q => lightOf (t - q))
  let VT : Finset (EuclideanSpace ℝ (Fin d)) := (tAct Q T F t).image (fun a => lightOf (t - a))
  let V : Finset (EuclideanSpace ℝ (Fin d)) := VQ ∪ VT ∪ VB
  have hV_ill : IlluminatesSet K V (X : Set _) := by
    intro x hx_coe
    have hx : x ∈ X := Finset.mem_coe.mp hx_coe
    by_cases hact : Active Q F t x
    · have hx_part : x ∈ Q ∪ T ∪ R := hpart ▸ hx
      rcases Finset.mem_union.mp hx_part with hxQT | hxR
      · rcases Finset.mem_union.mp hxQT with hxQ | hxT
        · exact False.elim (not_active_of_mem_Q hF hQX ht_int hxQ hact)
        · have hx_tAct : x ∈ tAct Q T F t := by
            unfold tAct
            exact Finset.mem_filter.mpr ⟨hxT, hact⟩
          have hpass_x : PassesAt F (t - x) x :=
            passesAt_of_add_mem_interior hF hx ht_int (add_sub_cancel x t)
          refine ⟨lightOf (t - x), ?_, hlightOf (t - x) x hx hpass_x⟩
          exact Finset.mem_union_left VB
            (Finset.mem_union_right VQ (Finset.mem_image_of_mem _ hx_tAct))
      · by_cases hex : Excluded K Fset Q T R F x t
        · rcases excluded_invariant hK hXK hFset hQT hTR hQX hTX hRX hF hmargin hxR ht hex with
            ⟨a, haT, haAct, hpass_ax⟩
          have ha_tAct : a ∈ tAct Q T F t := by
            unfold tAct
            exact Finset.mem_filter.mpr ⟨haT, haAct⟩
          refine ⟨lightOf (t - a), ?_, hlightOf (t - a) x hx hpass_ax⟩
          exact Finset.mem_union_left VB
            (Finset.mem_union_right VQ (Finset.mem_image_of_mem _ ha_tAct))
        · have hxB : x ∈ bSet K Fset Q T R F t := by
            unfold bSet
            exact Finset.mem_filter.mpr ⟨hxR, hact, hex⟩
          rcases hVB_ill x (Finset.mem_coe.mpr hxB) with ⟨w, hwVB, hwil⟩
          exact ⟨w, Finset.mem_union_right (VQ ∪ VT) hwVB, hwil⟩
    · unfold Active at hact
      push_neg at hact
      rcases hact with ⟨q, hqQ, hpass_qx⟩
      refine ⟨lightOf (t - q), ?_, hlightOf (t - q) x hx hpass_qx⟩
      exact Finset.mem_union_left VB
        (Finset.mem_union_left VT (Finset.mem_image_of_mem _ hqQ))
  have hmin : minLights K X ≤ V.card := minLights_le_of_illuminatesSet hV_ill
  have hcard1 : V.card ≤ (VQ ∪ VT).card + VB.card := Finset.card_union_le (VQ ∪ VT) VB
  have hcard2 : (VQ ∪ VT).card ≤ VQ.card + VT.card := Finset.card_union_le VQ VT
  have hcardQ : VQ.card ≤ Q.card := Finset.card_image_le
  have hcardT : VT.card ≤ (tAct Q T F t).card := Finset.card_image_le
  omega

private lemma bSet_collision_one
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hXK : (X : Set _) ⊆ K) (hFset : (Fset : Set _) ⊆ interior K)
    (hRX : R ⊆ X)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    {t s i j : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Fset) (hs : s ∈ Fset)
    (hi : i ∈ bSet K Fset Q T R F t)
    (hj : j ∈ bSet K Fset Q T R F s)
    (heq : t + i = s + j) :
    j ∈ bSet K Fset Q T R F t := by
  classical
  by_cases hij : i = j
  · have hts : t = s := by
      rw [hij] at heq
      exact add_right_cancel heq
    rwa [hts]
  · unfold bSet at hi hj ⊢
    rcases Finset.mem_filter.mp hi with ⟨hiR, _, _⟩
    rcases Finset.mem_filter.mp hj with ⟨hjR, hj_act, hj_notex⟩
    have hjX : j ∈ X := hRX hjR
    have hiK : i ∈ K := hXK (Finset.mem_coe.mpr (hRX hiR))
    have hjK : j ∈ K := hXK (Finset.mem_coe.mpr hjX)
    have ht_int : t ∈ interior K := hFset (Finset.mem_coe.mpr ht)
    have hs_int : s ∈ interior K := hFset (Finset.mem_coe.mpr hs)
    refine Finset.mem_filter.mpr ⟨hjR, ?_, ?_⟩
    · intro q hq hpass_tj
      have hnot_pass_sj : ¬ PassesAt F (s - q) j := hj_act q hq
      unfold PassesAt at hnot_pass_sj
      push_neg at hnot_pass_sj
      rcases hnot_pass_sj with ⟨f, hf, hfsq⟩
      rcases hF.1 j hjX f hf with ⟨hf_supp, hfj0, _⟩
      have hfs_le_fq : f s ≤ f q := by
        rw [affine_linear_sub] at hfsq
        linarith
      have hfi_nn : 0 ≤ f i := hf_supp.2.1 i hiK
      have hft_sub_fs : f t - f s = f j - f i := by
        rw [← affine_linear_sub, ← affine_linear_sub]
        congr 1
        calc t - s = (t + i) - i - s := by abel
          _ = (s + j) - i - s := by rw [heq]
          _ = j - i := by abel
      have hftq_pos : 0 < f.linear (t - q) := hpass_tj f hf
      rw [affine_linear_sub] at hftq_pos
      linarith
    · intro hex_jt
      have hcomp_ji : Compatible K j i := by
        rw [compatible_iff_inter_interior_nonempty hK.1 hjK hiK (Ne.symm hij)]
        exact ⟨s + j, ⟨s, hs_int, rfl⟩, ⟨t, ht_int, heq⟩⟩
      exact hj_notex (excluded_step hex_jt hiR hcomp_ji heq)

private lemma resSet_card
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T : Finset (EuclideanSpace ℝ (Fin d))}
    (hXK : (X : Set _) ⊆ K) (hFset : (Fset : Set _) ⊆ interior K)
    (hTX : T ⊆ X) (hT : PairwiseAntipodal K T)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)} :
    (Fset.biUnion fun w => (tAct Q T F w).image fun a => w + a).card =
      ∑ w ∈ Fset, (tAct Q T F w).card := by
  have hdisj : (Fset : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun w => (tAct Q T F w).image fun a => w + a) := by
    intro w₁ hw₁ w₂ hw₂ hw_ne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
    rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁_act, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂_act, heq⟩
    have ha₁T : a₁ ∈ T := by
      unfold tAct at ha₁_act
      exact (Finset.mem_filter.mp ha₁_act).1
    have ha₂T : a₂ ∈ T := by
      unfold tAct at ha₂_act
      exact (Finset.mem_filter.mp ha₂_act).1
    by_cases ha_eq : a₁ = a₂
    · rw [ha_eq] at heq
      exact hw_ne (add_right_cancel heq).symm
    · have ha₁K : a₁ ∈ K := hXK (Finset.mem_coe.mpr (hTX ha₁T))
      have ha₂K : a₂ ∈ K := hXK (Finset.mem_coe.mpr (hTX ha₂T))
      have hant : Antipodal K a₁ a₂ := hT a₁ ha₁T a₂ ha₂T ha_eq
      have hdisj_tr : Disjoint ((fun p => p + a₁) '' interior K)
          ((fun p => p + a₂) '' interior K) :=
        (antipodal_iff_disjoint_interior_translates hK ha₁K ha₂K).mp hant
      have hm₁ : w₁ + a₁ ∈ (fun p => p + a₁) '' interior K := ⟨w₁, hFset hw₁, rfl⟩
      have hm₂ : w₁ + a₁ ∈ (fun p => p + a₂) '' interior K := ⟨w₂, hFset hw₂, heq⟩
      exact Set.disjoint_left.mp hdisj_tr hm₁ hm₂
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

private lemma resSet_subset_validOut
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Fset Q T : Finset (EuclideanSpace ℝ (Fin d))}
    (hTX : T ⊆ X)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F) :
    open scoped Classical in
    (Fset.biUnion fun w => (tAct Q T F w).image fun a => w + a) ⊆
      (Fset.biUnion fun t => X.image fun x => t + x).filter
        (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K) := by
  classical
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
  rcases Finset.mem_image.mp hyw with ⟨a, ha_act, rfl⟩
  unfold tAct at ha_act
  rcases Finset.mem_filter.mp ha_act with ⟨haT, hact⟩
  have haX : a ∈ X := hTX haT
  refine Finset.mem_filter.mpr ⟨?_, not_mem_translate_Q_of_active hF haX hact⟩
  exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ haX⟩

private lemma retSet_subset_validOut
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hRX : R ⊆ X)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F) :
    open scoped Classical in
    (Fset.biUnion fun t => (bSet K Fset Q T R F t).image fun j => t + j) ⊆
      (Fset.biUnion fun t => X.image fun x => t + x).filter
        (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K) := by
  classical
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨t, ht, hyt⟩
  rcases Finset.mem_image.mp hyt with ⟨j, hjB, rfl⟩
  unfold bSet at hjB
  rcases Finset.mem_filter.mp hjB with ⟨hjR, hact, _⟩
  have hjX : j ∈ X := hRX hjR
  refine Finset.mem_filter.mpr ⟨?_, not_mem_translate_Q_of_active hF hjX hact⟩
  exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hjX⟩

private lemma disjoint_resSet_retSet
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)} :
    Disjoint
      (Fset.biUnion fun w => (tAct Q T F w).image fun a => w + a)
      (Fset.biUnion fun t => (bSet K Fset Q T R F t).image fun j => t + j) := by
  classical
  refine Finset.disjoint_left.mpr fun y hy_res hy_ret => ?_
  rcases Finset.mem_biUnion.mp hy_res with ⟨w, hw, hyw⟩
  rcases Finset.mem_image.mp hyw with ⟨a, ha_act, rfl⟩
  rcases Finset.mem_biUnion.mp hy_ret with ⟨t, ht, hyt⟩
  rcases Finset.mem_image.mp hyt with ⟨j, hjB, heq⟩
  unfold tAct at ha_act
  rcases Finset.mem_filter.mp ha_act with ⟨haT, ha_active⟩
  unfold bSet at hjB
  rcases Finset.mem_filter.mp hjB with ⟨_, _, hj_notex⟩
  exact hj_notex (excluded_base ht hw haT ha_active heq)

private lemma retSet_card_ge
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set _) ⊆ frontier K) (hFset : (Fset : Set _) ⊆ interior K)
    (hRX : R ⊆ X) (hR : IsColorable K R 2)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    (G : Finset (EuclideanSpace ℝ (Fin d)))
    (hG : ∀ t ∈ G, t ∈ Fset ∧ ∃ u ∈ bSet K Fset Q T R F t, ∃ v ∈ bSet K Fset Q T R F t,
      Compatible K u v ∧ IsExclusiveAt K X t u ∧ IsExclusiveAt K X t v) :
    (∑ t ∈ Fset, (minLights K (bSet K Fset Q T R F t) : ℝ)) + (G.card : ℝ) / 2 ≤
      ((Fset.biUnion fun t => (bSet K Fset Q T R F t).image fun i => t + i).card : ℝ) := by
  classical
  have hXK : (X : Set _) ⊆ K := hX.trans hK.frontier_subset
  exact lemma_3_1_local hK hX hFset (bSet K Fset Q T R F)
    (fun _ _ => bSet_subset_R.trans hRX)
    (fun _ _ => isColorable_mono bSet_subset_R hR)
    (fun _ ht _ hs _ hi _ hj heq =>
      ⟨bSet_collision_one hK hXK hFset hRX hF hs ht hj hi heq.symm,
       bSet_collision_one hK hXK hFset hRX hF ht hs hi hj heq⟩)
    G hG

private lemma finite_bound_part_a
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set _) ⊆ frontier K)
    (hQT : Disjoint Q T) (hTR : Disjoint T R)
    (hpart : X = Q ∪ T ∪ R)
    (hT : PairwiseAntipodal K T) (hR : IsColorable K R 2)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    (hmargin : SlackMarginCond K Q T R F)
    (hFset : (Fset : Set _) ⊆ interior K) :
    open scoped Classical in
    ∑ _ ∈ Fset, max (0 : ℝ) ((minLights K X : ℝ) - (Q.card : ℝ)) ≤
      (((Fset.biUnion fun t => X.image fun x => t + x).filter
        (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)).card : ℝ) := by
  classical
  have hXK : (X : Set _) ⊆ K := hX.trans hK.frontier_subset
  have hTX : T ⊆ X := by
    rw [hpart]; exact (Finset.subset_union_right : T ⊆ Q ∪ T).trans Finset.subset_union_left
  have hRX : R ⊆ X := by rw [hpart]; exact Finset.subset_union_right
  let validOut := (Fset.biUnion fun t => X.image fun x => t + x).filter
    (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)
  let resSet := Fset.biUnion fun w => (tAct Q T F w).image fun a => w + a
  let retSet := Fset.biUnion fun t => (bSet K Fset Q T R F t).image fun j => t + j
  have hcard_union : resSet.card + retSet.card ≤ validOut.card := by
    rw [← Finset.card_union_of_disjoint disjoint_resSet_retSet]
    exact Finset.card_le_card
      (Finset.union_subset (resSet_subset_validOut hTX hF) (retSet_subset_validOut hRX hF))
  have hcard_unionR : (resSet.card : ℝ) + (retSet.card : ℝ) ≤ (validOut.card : ℝ) := by
    exact_mod_cast hcard_union
  have hres_cardR : (resSet.card : ℝ) = ∑ t ∈ Fset, ((tAct Q T F t).card : ℝ) := by
    rw [resSet_card hK hXK hFset hTX hT, Nat.cast_sum]
  have hret_lb : ∑ t ∈ Fset, (minLights K (bSet K Fset Q T R F t) : ℝ) ≤ (retSet.card : ℝ) := by
    have h := retSet_card_ge (Q := Q) (T := T) hK hX hFset hRX hR hF ∅
      (fun t ht => False.elim (Finset.notMem_empty t ht))
    rw [Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at h
    exact h
  have hsum_cov : ∑ _ ∈ Fset, max (0 : ℝ) ((minLights K X : ℝ) - (Q.card : ℝ)) ≤
      ∑ t ∈ Fset, (((tAct Q T F t).card : ℝ) +
        (minLights K (bSet K Fset Q T R F t) : ℝ)) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have hcov := coverage_bound hK hXK hFset hQT hTR hpart hF hmargin ht
    have hcovR : (minLights K X : ℝ) ≤
        (Q.card : ℝ) + ((tAct Q T F t).card : ℝ) +
          (minLights K (bSet K Fset Q T R F t) : ℝ) := by
      exact_mod_cast hcov
    exact max_le (by positivity) (by linarith)
  rw [Finset.sum_add_distrib] at hsum_cov
  linarith

private lemma finite_bound_part_b
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Fset Q T R : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set _) ⊆ frontier K)
    (hQT : Disjoint Q T) (hQR : Disjoint Q R) (hTR : Disjoint T R)
    (hpart : X = Q ∪ T ∪ R)
    (hT : PairwiseAntipodal K T) (hR : IsColorable K R 2)
    {F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)}
    (hF : ValidChosenSlacks K X F)
    (hmargin : SlackMarginCond K Q T R F)
    {u v : EuclideanSpace ℝ (Fin d)}
    (huR : u ∈ R) (hvR : v ∈ R) (huv : Compatible K u v)
    (hFset : (Fset : Set _) ⊆ interior K) :
    open scoped Classical in
    ∑ t ∈ Fset, (max (0 : ℝ) ((minLights K X : ℝ) - (Q.card : ℝ)) +
        (exclusivitySet K X u v).indicator (fun _ => (1 / 2 : ℝ)) t) ≤
      (((Fset.biUnion fun t => X.image fun x => t + x).filter
        (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)).card : ℝ) := by
  classical
  have hXK : (X : Set _) ⊆ K := hX.trans hK.frontier_subset
  have hQX : Q ⊆ X := by
    rw [hpart]; exact (Finset.subset_union_left : Q ⊆ Q ∪ T).trans Finset.subset_union_left
  have hTX : T ⊆ X := by
    rw [hpart]; exact (Finset.subset_union_right : T ⊆ Q ∪ T).trans Finset.subset_union_left
  have hRX : R ⊆ X := by rw [hpart]; exact Finset.subset_union_right
  let validOut := (Fset.biUnion fun t => X.image fun x => t + x).filter
    (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)
  let B := bSet K Fset Q T R F
  let resSet := Fset.biUnion fun w => (tAct Q T F w).image fun a => w + a
  let retSet := Fset.biUnion fun t => (B t).image fun j => t + j
  let E := exclusivitySet K X u v
  let FE := Fset.filter (fun t => t ∈ E)
  let G := FE.filter (fun t => u ∈ B t ∧ v ∈ B t)
  let H := FE.filter (fun t => ¬ (u ∈ B t ∧ v ∈ B t))
  have hGH_card : G.card + H.card = FE.card :=
    Finset.card_filter_add_card_filter_not (fun t => u ∈ B t ∧ v ∈ B t)
  have hGH_cardR : (G.card : ℝ) + (H.card : ℝ) = (FE.card : ℝ) := by
    exact_mod_cast hGH_card
  have hret_lb : (∑ t ∈ Fset, (minLights K (B t) : ℝ)) + (G.card : ℝ) / 2 ≤
      (retSet.card : ℝ) := by
    refine retSet_card_ge hK hX hFset hRX hR hF G ?_
    intro t htG
    rcases Finset.mem_filter.mp htG with ⟨htFE, huB, hvB⟩
    rcases Finset.mem_filter.mp htFE with ⟨htF, htE⟩
    exact ⟨htF, u, huB, v, hvB, huv, htE.2.1, htE.2.2⟩
  let pick : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t => if u ∉ B t then u else v
  have hpick : ∀ t ∈ H, t ∈ Fset ∧ t ∈ interior K ∧ pick t ∈ R ∧
      pick t ∉ B t ∧ IsExclusiveAt K X t (pick t) := by
    intro t htH
    rcases Finset.mem_filter.mp htH with ⟨htFE, hnot_both⟩
    rcases Finset.mem_filter.mp htFE with ⟨htF, htE⟩
    by_cases hu_not : u ∉ B t
    · have hp : pick t = u := if_pos hu_not
      rw [hp]
      exact ⟨htF, htE.1, huR, hu_not, htE.2.1⟩
    · have hp : pick t = v := if_neg hu_not
      push_neg at hu_not
      have hv_not : v ∉ B t := fun hvB => hnot_both ⟨hu_not, hvB⟩
      rw [hp]
      exact ⟨htF, htE.1, hvR, hv_not, htE.2.2⟩
  let extSet := H.image (fun t => t + pick t)
  have hext_sub : extSet ⊆ validOut := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, htH, rfl⟩
    rcases hpick t htH with ⟨htF, ht_int, hpR, _, hp_excl⟩
    have hpX : pick t ∈ X := hRX hpR
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image_of_mem _ hpX⟩
    · intro hmemQ
      simp only [Set.mem_iUnion, Set.mem_image] at hmemQ
      rcases hmemQ with ⟨q, hqQ, p, hp_int, hpq⟩
      have hq_eq : q = pick t :=
        (exclusive_unique hpX ht_int hp_excl (hQX hqQ) hp_int hpq).1
      exact Finset.disjoint_left.mp hQR hqQ (hq_eq ▸ hpR)
  have hdisj_res_ext : Disjoint resSet extSet := by
    refine Finset.disjoint_left.mpr fun y hy_res hy_ext => ?_
    rcases Finset.mem_biUnion.mp hy_res with ⟨w, hw, hyw⟩
    rcases Finset.mem_image.mp hyw with ⟨a, ha_act, rfl⟩
    rcases Finset.mem_image.mp hy_ext with ⟨t, htH, heq⟩
    rcases hpick t htH with ⟨_, ht_int, hpR, _, hp_excl⟩
    unfold tAct at ha_act
    have haT : a ∈ T := (Finset.mem_filter.mp ha_act).1
    have hw_int : w ∈ interior K := hFset (Finset.mem_coe.mpr hw)
    have ha_eq : a = pick t :=
      (exclusive_unique (hRX hpR) ht_int hp_excl (hTX haT) hw_int heq.symm).1
    exact Finset.disjoint_left.mp hTR haT (ha_eq ▸ hpR)
  have hdisj_ret_ext : Disjoint retSet extSet := by
    refine Finset.disjoint_left.mpr fun y hy_ret hy_ext => ?_
    rcases Finset.mem_biUnion.mp hy_ret with ⟨s, hs, hys⟩
    rcases Finset.mem_image.mp hys with ⟨j, hjB, rfl⟩
    rcases Finset.mem_image.mp hy_ext with ⟨t, htH, heq⟩
    rcases hpick t htH with ⟨_, ht_int, hpR, hp_notB, hp_excl⟩
    have hjR : j ∈ R := by
      dsimp only [B] at hjB
      exact bSet_subset_R hjB
    have hjX : j ∈ X := hRX hjR
    have hs_int : s ∈ interior K := hFset (Finset.mem_coe.mpr hs)
    rcases exclusive_unique (hRX hpR) ht_int hp_excl hjX hs_int heq.symm with ⟨hj_eq, hs_eq⟩
    rw [hj_eq, hs_eq] at hjB
    exact hp_notB hjB
  have hext_card : extSet.card = H.card := by
    refine Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq => ?_
    rcases hpick t₁ (Finset.mem_coe.mp ht₁) with ⟨_, ht₁_int, hp₁R, _, hp₁_excl⟩
    rcases hpick t₂ (Finset.mem_coe.mp ht₂) with ⟨_, ht₂_int, hp₂R, _, _⟩
    exact (exclusive_unique (hRX hp₁R) ht₁_int hp₁_excl (hRX hp₂R) ht₂_int heq.symm).2.symm
  have hdisj_12_3 : Disjoint (resSet ∪ retSet) extSet :=
    Finset.disjoint_union_left.mpr ⟨hdisj_res_ext, hdisj_ret_ext⟩
  have hcard_3 : resSet.card + retSet.card + extSet.card ≤ validOut.card := by
    rw [← Finset.card_union_of_disjoint disjoint_resSet_retSet,
        ← Finset.card_union_of_disjoint hdisj_12_3]
    exact Finset.card_le_card
      (Finset.union_subset
        (Finset.union_subset (resSet_subset_validOut hTX hF) (retSet_subset_validOut hRX hF))
        hext_sub)
  have hcard_3R : (resSet.card : ℝ) + (retSet.card : ℝ) + (H.card : ℝ) ≤ (validOut.card : ℝ) := by
    rw [← hext_card]
    exact_mod_cast hcard_3
  have hres_cardR : (resSet.card : ℝ) = ∑ t ∈ Fset, ((tAct Q T F t).card : ℝ) := by
    rw [resSet_card hK hXK hFset hTX hT, Nat.cast_sum]
  have hH_nn : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg H.card
  have hsum_cov : ∑ _ ∈ Fset, max (0 : ℝ) ((minLights K X : ℝ) - (Q.card : ℝ)) ≤
      ∑ t ∈ Fset, (((tAct Q T F t).card : ℝ) + (minLights K (B t) : ℝ)) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have hcov := coverage_bound hK hXK hFset hQT hTR hpart hF hmargin ht
    have hcovR : (minLights K X : ℝ) ≤
        (Q.card : ℝ) + ((tAct Q T F t).card : ℝ) + (minLights K (B t) : ℝ) := by
      exact_mod_cast hcov
    exact max_le (by positivity) (by linarith)
  have hind_sum : ∑ t ∈ Fset, E.indicator (fun _ => (1 / 2 : ℝ)) t = (FE.card : ℝ) / 2 := by
    have h1 : ∑ t ∈ Fset, E.indicator (fun _ => (1 / 2 : ℝ)) t =
        ∑ t ∈ Fset, (if t ∈ E then (1 / 2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun t _ => Set.indicator_apply E (fun _ => (1 / 2 : ℝ)) t
    rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (FE.card : ℝ) * (1 / 2 : ℝ) + _ * 0 = (FE.card : ℝ) / 2
    ring
  rw [Finset.sum_add_distrib] at hsum_cov ⊢
  linarith

/-- Proof of Theorem 1.5 (`four`, measure and exclusivity parts). -/
theorem theorem_1_5_measure_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q T R : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K)
    (hQT : Disjoint Q T) (hQR : Disjoint Q R) (hTR : Disjoint T R)
    (hpart : X = Q ∪ T ∪ R)
    (hT : PairwiseAntipodal K T) (hR : IsColorable K R 2)
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (hF : ValidChosenSlacks K X F)
    (hmargin : SlackMarginCond K Q T R F)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    ((minLights K X : ℝ) - (Q.card : ℝ) ≤ measureUnionMass μ X - measureUnionMass μ Q) ∧
      (PairwiseAntipodal K Q →
        (minLights K X : ℝ) ≤ measureUnionMass μ X ∧
          ∀ u ∈ R, ∀ v ∈ R, Compatible K u v →
            (minLights K X : ℝ) + (μ (exclusivitySet K X u v)).toReal / 2 ≤
              measureUnionMass μ X) := by
  classical
  have hQX : Q ⊆ X := by
    rw [hpart]; exact (Finset.subset_union_left : Q ⊆ Q ∪ T).trans Finset.subset_union_left
  have hRX : R ⊆ X := by rw [hpart]; exact Finset.subset_union_right
  have hXK : (X : Set _) ⊆ K := hX.trans hK.frontier_subset
  rcases X.eq_empty_or_nonempty with hXemp | hXne
  · have hQemp : Q = ∅ := Finset.subset_empty.mp (hXemp ▸ hQX)
    have hRemp : R = ∅ := Finset.subset_empty.mp (hXemp ▸ hRX)
    rw [hXemp, hQemp, hRemp, minLights_empty, measureUnionMass_empty, Finset.card_empty]
    refine ⟨by norm_num, fun _ => ⟨by norm_num, fun u hu => ?_⟩⟩
    exact False.elim (Finset.notMem_empty u hu)
  · let c : ℝ := max 0 ((minLights K X : ℝ) - (Q.card : ℝ))
    have hc_nn : 0 ≤ c := le_max_left 0 _
    have hc_ge : (minLights K X : ℝ) - (Q.card : ℝ) ≤ c := le_max_right 0 _
    have hpart_a : (minLights K X : ℝ) - (Q.card : ℝ) ≤
        measureUnionMass μ X - measureUnionMass μ Q := by
      have htr := lemma_2_1_transfer hK hQX hXne (fun _ => c)
        measurable_const
        (fun _ _ => hc_nn)
        ⟨c, fun _ _ => le_rfl⟩
        (fun Fset hFset =>
          finite_bound_part_a hK hX hQT hTR hpart hT hR hF hmargin hFset)
        μ hμU
      have hint : (∫ _ : EuclideanSpace ℝ (Fin d), c ∂μ) = c := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      linarith
    refine ⟨hpart_a, fun hQ => ?_⟩
    have hQK : (Q : Set _) ⊆ K := (Finset.coe_subset.mpr hQX).trans hXK
    have hVQ : measureUnionMass μ Q = (Q.card : ℝ) :=
      measureUnionMass_antipodal_eq_card hK hQK hQ μ hμU
    refine ⟨by linarith, fun u huR v hvR huv => ?_⟩
    let E := exclusivitySet K X u v
    have hE_meas : MeasurableSet E := measurableSet_exclusivitySet K X u v
    let b : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t => c + E.indicator (fun _ => (1 / 2 : ℝ)) t
    have hb_meas : Measurable b :=
      measurable_const.add (measurable_const.indicator hE_meas)
    have hb_nn : ∀ t ∈ interior K, 0 ≤ b t := by
      intro t _
      exact add_nonneg hc_nn (Set.indicator_nonneg (fun _ _ => by norm_num) t)
    have hb_bdd : ∃ M : ℝ, ∀ t ∈ interior K, b t ≤ M := by
      refine ⟨c + 1 / 2, fun t _ => add_le_add (le_refl c) ?_⟩
      exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by norm_num)
    have htr := lemma_2_1_transfer hK hQX hXne b hb_meas hb_nn hb_bdd
      (fun Fset hFset =>
        finite_bound_part_b hK hX hQT hQR hTR hpart hT hR hF hmargin huR hvR huv hFset)
      μ hμU
    have hint_b : (∫ t, b t ∂μ) = c + (μ E).toReal / 2 := by
      have hi1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => c) μ := integrable_const c
      have hi2 : Integrable (E.indicator (fun _ => (1 / 2 : ℝ))) μ :=
        (integrable_const (1 / 2 : ℝ)).indicator hE_meas
      have hadd : (∫ t, b t ∂μ) =
          (∫ _ : EuclideanSpace ℝ (Fin d), c ∂μ) +
            (∫ t, E.indicator (fun _ => (1 / 2 : ℝ)) t ∂μ) :=
        integral_add hi1 hi2
      rw [hadd, integral_const, integral_indicator_const (1 / 2 : ℝ) hE_meas,
        measureReal_def, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, smul_eq_mul]
      ring
    linarith

/-- Proof of Theorem 1.5 (`four`, rigidity part). -/
theorem theorem_1_5_rigidity_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (hF : ValidChosenSlacks K X F)
    (hpair : ∀ u ∈ X, ∀ v ∈ X, Compatible K u v →
      ∃ Q T R : Finset (EuclideanSpace ℝ (Fin d)),
        Disjoint Q T ∧ Disjoint Q R ∧ Disjoint T R ∧ X = Q ∪ T ∪ R ∧
        PairwiseAntipodal K Q ∧ PairwiseAntipodal K T ∧ IsColorable K R 2 ∧
        u ∈ R ∧ v ∈ R ∧ SlackMarginCond K Q T R F) :
    minLights K X ≤ 2 ^ d ∧
      (minLights K X = 2 ^ d ↔
        IsParallelotope K ∧ Set.extremePoints ℝ K ⊆ (X : Set _)) := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin d)) := hullVertices X
  have hPX : P ⊆ X := by
    dsimp only [P]
    unfold hullVertices
    exact Finset.filter_subset _ X
  have hPF : (P : Set _) ⊆ frontier K := (Finset.coe_subset.mpr hPX).trans hX
  have hPK : (P : Set _) ⊆ K := hPF.trans hK.frontier_subset
  have hFP : ValidChosenSlacks K P F := validChosenSlacks_mono hPX hF
  haveI : IsProbabilityMeasure (normalizedVolume K) := isProbabilityMeasure_normalizedVolume hK
  have hμU : normalizedVolume K (interior K) = 1 := normalizedVolume_interior_eq_one hK
  have hgain : ∀ u ∈ P, ∀ v ∈ P, Compatible K u v →
      (minLights K P : ℝ) +
        (volume (exclusivitySet K P u v)).toReal / (2 * (volume K).toReal) ≤
        volumeRatio K P := by
    intro u huP v hvP huv
    rcases hpair u (hPX huP) v (hPX hvP) huv with
      ⟨Q, T, R, hQT, hQR, hTR, hpart, hQ, hT, hR, huR, hvR, hmargin⟩
    let Q' : Finset (EuclideanSpace ℝ (Fin d)) := Q ∩ P
    let T' : Finset (EuclideanSpace ℝ (Fin d)) := T ∩ P
    let R' : Finset (EuclideanSpace ℝ (Fin d)) := R ∩ P
    have hQ'T' : Disjoint Q' T' := hQT.mono Finset.inter_subset_left Finset.inter_subset_left
    have hQ'R' : Disjoint Q' R' := hQR.mono Finset.inter_subset_left Finset.inter_subset_left
    have hT'R' : Disjoint T' R' := hTR.mono Finset.inter_subset_left Finset.inter_subset_left
    have hpart' : P = Q' ∪ T' ∪ R' := by
      ext x
      simp only [Q', T', R', Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hxP
        have hxX : x ∈ Q ∪ T ∪ R := hpart ▸ hPX hxP
        simp only [Finset.mem_union] at hxX
        rcases hxX with (hxQ | hxT) | hxR
        · exact Or.inl (Or.inl ⟨hxQ, hxP⟩)
        · exact Or.inl (Or.inr ⟨hxT, hxP⟩)
        · exact Or.inr ⟨hxR, hxP⟩
      · rintro ((⟨_, hxP⟩ | ⟨_, hxP⟩) | ⟨_, hxP⟩) <;> exact hxP
    have hQ' : PairwiseAntipodal K Q' :=
      fun x hx y hy hne => hQ x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne
    have hT' : PairwiseAntipodal K T' :=
      fun x hx y hy hne => hT x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne
    have hR' : IsColorable K R' 2 := isColorable_mono Finset.inter_subset_left hR
    have hmargin' : SlackMarginCond K Q' T' R' F := by
      intro a haT' j hjR' hcomp_aj f hf hex_q n seq hseq hsum_lt
      rcases hex_q with ⟨q, hqQ', hcomp_aq, hfj_lt_fq⟩
      exact hmargin a (Finset.mem_inter.mp haT').1 j (Finset.mem_inter.mp hjR').1
        hcomp_aj f hf ⟨q, (Finset.mem_inter.mp hqQ').1, hcomp_aq, hfj_lt_fq⟩
        n seq (fun k => ⟨(Finset.mem_inter.mp (hseq k).1).1, (hseq k).2⟩) hsum_lt
    have hmeas := theorem_1_5_measure_proof hd K hK P Q' T' R' hPF
      hQ'T' hQ'R' hT'R' hpart' hT' hR' F hFP hmargin' (normalizedVolume K) hμU
    have hexcl_bound := (hmeas.2 hQ').2 u (Finset.mem_inter.mpr ⟨huR, huP⟩)
      v (Finset.mem_inter.mpr ⟨hvR, hvP⟩) huv
    rw [measureUnionMass_normalizedVolume hK P,
        normalizedVolume_exclusivitySet_toReal K P u v] at hexcl_bound
    exact hexcl_bound
  have hbound : (minLights K P : ℝ) ≤ volumeRatio K P := by
    by_cases hcomp : ∃ u ∈ P, ∃ v ∈ P, Compatible K u v
    · rcases hcomp with ⟨u, huP, v, hvP, huv⟩
      have h1 := hgain u huP v hvP huv
      have hnn : 0 ≤ (volume (exclusivitySet K P u v)).toReal / (2 * (volume K).toReal) :=
        div_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      linarith
    · have hantP : PairwiseAntipodal K P := by
        intro x hxP y hyP hne
        have hnc : ¬ Compatible K x y := fun hc => hcomp ⟨x, hxP, y, hyP, hc⟩
        exact (not_compatible_iff_antipodal hK
          (hPK (Finset.mem_coe.mpr hxP)) (hPK (Finset.mem_coe.mpr hyP)) hne).mp hnc
      rw [volumeRatio_antipodal_eq_card hK hPK hantP]
      exact Nat.cast_le.mpr (minLights_le_card hK P)
  exact rigidity_of_exclusivity_bound hd K hK X hX hbound hgain

end HadwigerThreeClasses
