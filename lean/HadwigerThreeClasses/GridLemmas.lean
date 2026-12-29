-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Prelims

/-!
# Counting on an Integer Grid (Section 7)

Proves:
- **Lemma 7.1 (`lemma_7_1_grid`):** Offset integral over `[-b, b]^N ∩ ℤ^N` + rank-nullity
  gives a nonzero finitely supported family `g : (Fin N → ℤ) → (Fin r → ℝ)` supported over
  `interior K` with `∑ k, ⟨v k, g (m - e_k)⟩ = 0` whenever `t_m ∉ U + Q`.
- **Lemma 7.2 (`lemma_7_2_pareto`):** Disagreement of two representations in `r`-independent
  columns on a nonnegative margin region forces at least `r + 1` distinct minimal tuples `D(k)`.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped ENNReal Classical

variable {d : ℕ}

/-- Standard basis vector `e_k` in `Fin N → ℤ`. -/
def gridUnit {N : ℕ} (k : Fin N) : Fin N → ℤ :=
  Pi.single k 1

/-- Grid projection `t_n = w + ∑_k n_k • x_k`. -/
def gridPoint {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  w + ∑ k : Fin N, (n k : ℝ) • x k

/-- **Lemma 7.1 (`grid`):** When `V(X) - V(Q) < r` (`r ≥ 1`), for any `N` labels `x : Fin N → R`
and real columns `v : Fin N → Fin r → ℝ`, there exist `w ∈ ℝ^d` and a nonzero finitely supported
`g : (Fin N → ℤ) → (Fin r → ℝ)` such that `g n ≠ 0 → t_n ∈ interior K` and
`∑ k, ∑ j, v k j * g (m - e_k) j = 0` whenever `t_m ∉ ⋃ q ∈ Q, (· + q) '' interior K`. -/
theorem lemma_7_1_grid
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q ⊆ X)
    {r : ℕ} (hr : 1 ≤ r) (hV : volumeRatio K X - volumeRatio K Q < (r : ℝ))
    {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (hx : ∀ k, x k ∈ X \ Q)
    (v : Fin N → Fin r → ℝ) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (g : (Fin N → ℤ) → (Fin r → ℝ)),
      (Function.support g).Finite ∧
      (∃ n, g n ≠ 0) ∧
      (∀ n, g n ≠ 0 → gridPoint w x n ∈ interior K) ∧
      (∀ m : Fin N → ℤ,
        gridPoint w x m ∉ (⋃ q ∈ Q, (fun p => p + q) '' interior K) →
        ∑ k : Fin N, ∑ j : Fin r, v k j * g (m - gridUnit k) j = 0) := by
  let UQ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ q ∈ Q, (fun p => p + q) '' interior K
  let UX : Set (EuclideanSpace ℝ (Fin d)) := translateUnion K X
  have hUQ_open : IsOpen UQ :=
    isOpen_biUnion fun q _ => (Homeomorph.addRight q).isOpenMap _ isOpen_interior
  have hUQ_meas : MeasurableSet UQ := hUQ_open.measurableSet
  have hUX_closed : IsClosed UX :=
    X.finite_toSet.isClosed_biUnion fun p _ => (Homeomorph.addRight p).isClosedMap _ hK.isClosed
  have hUX_meas : MeasurableSet UX := hUX_closed.measurableSet
  have hUQ_sub : UQ ⊆ UX := by
    intro y hy
    rcases mem_iUnion₂.mp hy with ⟨q, hqQ, p, hpInt, rfl⟩
    exact mem_iUnion₂.mpr ⟨q, hQ hqQ, p, interior_subset hpInt, rfl⟩
  have hUX_lt_top : volume UX < ⊤ := by
    have hcomp : IsCompact UX :=
      X.isCompact_biUnion fun p _ => hK.2.1.image (continuous_id.add continuous_const)
    exact hcomp.measure_lt_top
  have hUQ_vol : volume UQ = volume (translateUnion K Q) :=
    (volume_translateUnion_eq_interior hK Q).symm
  have hUQ_le_UX : volume UQ ≤ volume UX := measure_mono hUQ_sub
  have hUQ_ne_top : volume UQ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hUQ_le_UX hUX_lt_top)
  have hUX_ne_top : volume UX ≠ ⊤ := ne_of_lt hUX_lt_top
  have hdiff_vol : volume (UX \ UQ) = volume UX - volume UQ :=
    measure_sdiff hUQ_sub hUQ_meas.nullMeasurableSet hUQ_ne_top
  have hdiff_toReal :
      (volume (UX \ UQ)).toReal = (volumeRatio K X - volumeRatio K Q) * (volume K).toReal := by
    rw [hdiff_vol, ENNReal.toReal_sub_of_le hUQ_le_UX hUX_ne_top, hUQ_vol]
    dsimp only [UX]
    unfold volumeRatio
    have hKpos : (volume K).toReal ≠ 0 := ne_of_gt hK.volume_toReal_pos
    field_simp
  have hdiff_ne_top : volume (UX \ UQ) ≠ ⊤ := by
    rw [hdiff_vol]
    exact ne_of_lt (lt_of_le_of_lt tsub_le_self hUX_lt_top)
  set α : ℝ := volumeRatio K X - volumeRatio K Q
  have hα_nn : 0 ≤ α := by
    have h1 : 0 ≤ (volume (UX \ UQ)).toReal := ENNReal.toReal_nonneg
    rw [hdiff_toReal] at h1
    exact nonneg_of_mul_nonneg_left h1 hK.volume_toReal_pos
  -- Choose box radius b so that ((2b+2)/(2b+1))^N * α < r
  have hb_exists : ∃ b : ℕ, ((2 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1)) ^ N * α < (r : ℝ) := by
    have h1 : Filter.Tendsto (fun b : ℕ => (1 : ℝ) + 1 / (2 * (b : ℝ) + 1))
        Filter.atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hden : Filter.Tendsto (fun b : ℕ => 2 * (b : ℝ) + 1) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have h2 : Filter.Tendsto (fun b : ℕ => ((2 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1)) ^ N * α)
        Filter.atTop (nhds ((1 : ℝ) ^ N * α)) := by
      have hratio : Filter.Tendsto (fun b : ℕ => (2 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        refine (by simpa using h1 : Filter.Tendsto (fun b : ℕ => (1 : ℝ) + 1 / (2 * (b : ℝ) + 1))
          Filter.atTop (nhds 1)).congr fun b => ?_
        have hpos : (2 * (b : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      exact (hratio.pow N).mul_const α
    rw [one_pow, one_mul] at h2
    exact (h2.eventually (gt_mem_nhds hV)).exists
  obtain ⟨b, hb⟩ := hb_exists
  let BoxIn : Finset (Fin N → ℤ) :=
    Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(b : ℤ)) (b : ℤ))
  let BoxOut : Finset (Fin N → ℤ) :=
    Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(b : ℤ)) ((b : ℤ) + 1))
  have hBoxIn_card : BoxIn.card = (2 * b + 1) ^ N := by
    simp only [BoxIn, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hBoxOut_card : BoxOut.card = (2 * b + 2) ^ N := by
    simp only [BoxOut, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  let InSet (w : EuclideanSpace ℝ (Fin d)) : Finset (Fin N → ℤ) :=
    BoxIn.filter fun n => gridPoint w x n ∈ interior K
  let OutSet (w : EuclideanSpace ℝ (Fin d)) : Finset (Fin N → ℤ) :=
    BoxOut.filter fun m => gridPoint w x m ∈ UX \ UQ
  -- Compute lintegrals of #OutSet and r * #InSet over w ∈ ℝ^d
  have hshift_vol : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      volume {w : EuclideanSpace ℝ (Fin d) | w + c ∈ S} = volume S := by
    intro S c
    exact measure_preimage_add_right volume c S
  have hlint_sum : ∀ (s : Finset (Fin N → ℤ))
      (f : (Fin N → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      (∀ a ∈ s, Measurable (f a)) →
      ∫⁻ w, (∑ a ∈ s, f a w) ∂volume = ∑ a ∈ s, ∫⁻ w, f a w ∂volume := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
  have hmeas_out : ∀ m : Fin N → ℤ,
      MeasurableSet {w : EuclideanSpace ℝ (Fin d) | gridPoint w x m ∈ UX \ UQ} := fun m =>
    (hUX_meas.diff hUQ_meas).preimage (continuous_id.add continuous_const).measurable
  have hmeas_in : ∀ n : Fin N → ℤ,
      MeasurableSet {w : EuclideanSpace ℝ (Fin d) | gridPoint w x n ∈ interior K} := fun n =>
    isOpen_interior.measurableSet.preimage (continuous_id.add continuous_const).measurable
  let fOut (m : Fin N → ℤ) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    Set.indicator {w | gridPoint w x m ∈ UX \ UQ} (fun _ => (1 : ℝ≥0∞))
  let fIn (n : Fin N → ℤ) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    Set.indicator {w | gridPoint w x n ∈ interior K} (fun _ => (1 : ℝ≥0∞))
  have hint_out :
      ∫⁻ w, ((OutSet w).card : ℝ≥0∞) ∂volume = (BoxOut.card : ℝ≥0∞) * volume (UX \ UQ) := by
    have hfun : (fun w => ((OutSet w).card : ℝ≥0∞)) = fun w => ∑ m ∈ BoxOut, fOut m w := by
      ext w
      simp only [OutSet, fOut, Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [hfun, hlint_sum BoxOut fOut fun m _ => Measurable.indicator measurable_const (hmeas_out m)]
    calc
      ∑ m ∈ BoxOut, ∫⁻ w, fOut m w ∂volume
          = ∑ m ∈ BoxOut, volume {w | gridPoint w x m ∈ UX \ UQ} := by
        refine Finset.sum_congr rfl fun m _ => lintegral_indicator_one (hmeas_out m)
      _ = ∑ _m ∈ BoxOut, volume (UX \ UQ) := by
        refine Finset.sum_congr rfl fun m _ => hshift_vol (UX \ UQ) _
      _ = (BoxOut.card : ℝ≥0∞) * volume (UX \ UQ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hint_in :
      ∫⁻ w, ((r * (InSet w).card : ℕ) : ℝ≥0∞) ∂volume =
        (r : ℝ≥0∞) * (BoxIn.card : ℝ≥0∞) * volume K := by
    have hfun : (fun w => ((r * (InSet w).card : ℕ) : ℝ≥0∞)) =
        fun w => (r : ℝ≥0∞) * ∑ n ∈ BoxIn, fIn n w := by
      ext w
      simp only [InSet, fIn, Finset.card_filter, Nat.cast_mul, Nat.cast_sum, Set.indicator_apply,
        Set.mem_ofPred_eq]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hfun]
    have hsum_meas : Measurable (fun w => ∑ n ∈ BoxIn, fIn n w) :=
      Finset.measurable_sum _ fun n _ => Measurable.indicator measurable_const (hmeas_in n)
    rw [lintegral_const_mul _ hsum_meas,
      hlint_sum BoxIn fIn fun n _ => Measurable.indicator measurable_const (hmeas_in n)]
    calc
      (r : ℝ≥0∞) * ∑ n ∈ BoxIn, ∫⁻ w, fIn n w ∂volume
          = (r : ℝ≥0∞) * ∑ n ∈ BoxIn, volume {w | gridPoint w x n ∈ interior K} := by
        congr 1
        refine Finset.sum_congr rfl fun n _ => lintegral_indicator_one (hmeas_in n)
      _ = (r : ℝ≥0∞) * ∑ _n ∈ BoxIn, volume (interior K) := by
        congr 1
        refine Finset.sum_congr rfl fun n _ => hshift_vol (interior K) _
      _ = (r : ℝ≥0∞) * (BoxIn.card : ℝ≥0∞) * volume K := by
        rw [Finset.sum_const, nsmul_eq_mul, hK.volume_interior_eq, mul_assoc]
  -- Compare the two lintegrals
  have hlt_int :
      ∫⁻ w, ((OutSet w).card : ℝ≥0∞) ∂volume <
        ∫⁻ w, ((r * (InSet w).card : ℕ) : ℝ≥0∞) ∂volume := by
    rw [hint_out, hint_in]
    have hL_ne_top : (BoxOut.card : ℝ≥0∞) * volume (UX \ UQ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hdiff_ne_top
    have hR_ne_top : (r : ℝ≥0∞) * (BoxIn.card : ℝ≥0∞) * volume K ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
        hK.volume_ne_top
    rw [← ENNReal.toReal_lt_toReal hL_ne_top hR_ne_top]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hdiff_toReal, hBoxOut_card, hBoxIn_card]
    have hpos1 : (0 : ℝ) < (2 * (b : ℝ) + 1) ^ N := by positivity
    have hmul : ((2 * (b : ℝ) + 2) ^ N) * α < (r : ℝ) * (2 * (b : ℝ) + 1) ^ N := by
      have hdiv : ((2 * (b : ℝ) + 2) ^ N / (2 * (b : ℝ) + 1) ^ N) * α < (r : ℝ) := by
        rwa [← div_pow]
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hpos1] at hdiv
    have hcast1 : (((2 * b + 2) ^ N : ℕ) : ℝ) = (2 * (b : ℝ) + 2) ^ N := by push_cast; rfl
    have hcast2 : (((2 * b + 1) ^ N : ℕ) : ℝ) = (2 * (b : ℝ) + 1) ^ N := by push_cast; rfl
    rw [hcast1, hcast2, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hmul hK.volume_toReal_pos
  -- Therefore some w satisfies OutSet(w).card < r * InSet(w).card
  have hw_exists : ∃ w : EuclideanSpace ℝ (Fin d), (OutSet w).card < r * (InSet w).card := by
    by_contra h
    push Not at h
    have hle : ∫⁻ w, ((r * (InSet w).card : ℕ) : ℝ≥0∞) ∂volume ≤
        ∫⁻ w, ((OutSet w).card : ℝ≥0∞) ∂volume :=
      lintegral_mono fun w => Nat.cast_le.mpr (h w)
    exact not_lt_of_ge hle hlt_int
  obtain ⟨w, hw_lt⟩ := hw_exists
  -- Linear map from (InSet w → Fin r → ℝ) to (OutSet w → ℝ)
  let T : (↥(InSet w) → Fin r → ℝ) →ₗ[ℝ] (↥(OutSet w) → ℝ) :=
    { toFun := fun g m =>
        ∑ k : Fin N, ∑ j : Fin r,
          v k j * (if h : m.1 - gridUnit k ∈ InSet w then g ⟨m.1 - gridUnit k, h⟩ j else 0)
      map_add' := fun g₁ g₂ => by
        ext m
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      map_smul' := fun c g => by
        ext m
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank ℝ (↥(InSet w) → Fin r → ℝ) = r * (InSet w).card := by
      simp [Module.finrank_pi_fintype, Nat.mul_comm]
    have hcod : Module.finrank ℝ (↥(OutSet w) → ℝ) = (OutSet w).card := by
      simp
    have hran : Module.finrank ℝ (LinearMap.range T) ≤ (OutSet w).card := by
      rw [← hcod]
      exact Submodule.finrank_le _
    omega
  obtain ⟨g₀, hg₀_ker, hg₀_ne⟩ : ∃ g₀ ∈ LinearMap.ker T, g₀ ≠ 0 := by
    obtain ⟨⟨g₀, hg₀⟩, hne⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker T)).mp hker_pos
    exact ⟨g₀, hg₀, fun h0 => hne (Subtype.ext h0)⟩
  let g : (Fin N → ℤ) → (Fin r → ℝ) := fun n =>
    if h : n ∈ InSet w then g₀ ⟨n, h⟩ else 0
  refine ⟨w, g, ?_, ?_, ?_, ?_⟩
  · exact (InSet w).finite_toSet.subset fun n hn => by
      by_contra hnot
      have hnot' : n ∉ InSet w := hnot
      exact hn (by simp [g, hnot'])
  · have : ∃ n : ↥(InSet w), g₀ n ≠ 0 := by
      by_contra h
      push Not at h
      exact hg₀_ne (funext h)
    obtain ⟨⟨n, hn⟩, hne⟩ := this
    exact ⟨n, by simp [g, hn, hne]⟩
  · intro n hn
    by_cases hmem : n ∈ InSet w
    · exact (Finset.mem_filter.mp hmem).2
    · exfalso; exact hn (by simp [g, hmem])
  · intro m hmUQ
    by_cases hex : ∃ k : Fin N, m - gridUnit k ∈ InSet w
    · obtain ⟨k₀, hk₀⟩ := hex
      have hm_box : m ∈ BoxOut := by
        have hk₀_box : m - gridUnit k₀ ∈ BoxIn := (Finset.mem_filter.mp hk₀).1
        rw [Fintype.mem_piFinset] at hk₀_box ⊢
        intro i
        have hi := hk₀_box i
        simp only [Finset.mem_Icc, Pi.sub_apply, gridUnit, Pi.single_apply] at hi ⊢
        split_ifs at hi with h
        · omega
        · omega
      have hm_UX : gridPoint w x m ∈ UX := by
        have hk₀_int : gridPoint w x (m - gridUnit k₀) ∈ interior K :=
          (Finset.mem_filter.mp hk₀).2
        have hxX : x k₀ ∈ X := (Finset.mem_sdiff.mp (hx k₀)).1
        refine mem_iUnion₂.mpr ⟨x k₀, hxX, gridPoint w x (m - gridUnit k₀),
          interior_subset hk₀_int, ?_⟩
        simp only [gridPoint]
        have hsum : (∑ k : Fin N, ((m - gridUnit k₀) k : ℝ) • x k) + x k₀ =
            ∑ k : Fin N, (m k : ℝ) • x k := by
          have hsub : ∑ k : Fin N, ((m - gridUnit k₀) k : ℝ) • x k =
              (∑ k : Fin N, (m k : ℝ) • x k) - ∑ k : Fin N, (gridUnit k₀ k : ℝ) • x k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Pi.sub_apply, sub_smul]
          have hsingle : ∑ k : Fin N, (gridUnit k₀ k : ℝ) • x k = x k₀ := by
            simp [gridUnit, Pi.single_apply]
          rw [hsub, hsingle, sub_add_cancel]
        rw [add_assoc, hsum]
      have hm_out : m ∈ OutSet w := Finset.mem_filter.mpr ⟨hm_box, hm_UX, hmUQ⟩
      have hTm := congrFun (LinearMap.mem_ker.mp hg₀_ker) ⟨m, hm_out⟩
      rw [Pi.zero_apply] at hTm
      rw [← hTm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [T, g]
      split_ifs <;> simp
    · push Not at hex
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
      simp [g, hex k]

/-- **Lemma 7.2 (`pareto`):** If every `r` of the `N ≥ r` columns `v_k : Fin r → ℝ` are linearly
independent, margins `b : (Fin N → ℤ) → (ι → ℝ)` shift by `D(k) - D(l)` along `e_l - e_k`,
and two scalar lists `a, a'` represent the same vector on `{n | ∀ c, 0 ≤ b n c}`, differ at
finitely many (at least one) indices there, and preserve differences along permitted moves, then
at least `r + 1` distinct tuples `D(k)` are coordinatewise minimal. -/
theorem lemma_7_2_pareto
    {N r : ℕ} {ι : Type*} [Fintype ι]
    (hrN : r ≤ N)
    (v : Fin N → Fin r → ℝ)
    (hv : ∀ S : Finset (Fin N), S.card = r →
      LinearIndependent ℝ (fun k : ↥S => v k.1))
    (D : Fin N → ι → ℝ)
    (b : (Fin N → ℤ) → ι → ℝ)
    (hb : ∀ n k l, b (n + gridUnit l - gridUnit k) = fun c => b n c + D k c - D l c)
    (a a' : (Fin N → ℤ) → Fin N → ℝ)
    (hrep : ∀ n, (∀ c, 0 ≤ b n c) →
      (fun j => ∑ k, a n k * v k j) = (fun j => ∑ k, a' n k * v k j))
    (hfin : {n : Fin N → ℤ | (∀ c, 0 ≤ b n c) ∧ a n ≠ a' n}.Finite)
    (hmove : ∀ n k l, (∀ c, 0 ≤ b n c) → (∀ c, 0 ≤ b (n + gridUnit l - gridUnit k) c) →
      a (n + gridUnit l - gridUnit k) l - a' (n + gridUnit l - gridUnit k) l =
        a n k - a' n k)
    (hne : ∃ n, (∀ c, 0 ≤ b n c) ∧ a n ≠ a' n) :
    let S : Set (ι → ℝ) := Set.range D
    r + 1 ≤ {τ ∈ S | ∀ τ' ∈ S, (∀ c, τ' c ≤ τ c) → τ' = τ}.ncard := by
  dsimp only
  let rank (k : Fin N) : ℕ :=
    (Finset.univ.filter fun m : Fin N => (∀ c, D k c ≤ D m c) ∧ D k ≠ D m).card
  let W (k : Fin N) : ℝ := (rank k : ℝ) * (N + 1 : ℝ) + (k.1 : ℝ)
  have hW_inj : Function.Injective W := by
    intro k₁ k₂ hEq
    have hk₁ : (k₁.1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt k₁.2
    have hk₂ : (k₂.1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt k₂.2
    have hrank_eq : rank k₁ = rank k₂ := by
      by_contra hne_r
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · have hstep : (rank k₁ : ℝ) + 1 ≤ (rank k₂ : ℝ) := by exact_mod_cast hlt
        have : W k₁ < W k₂ := by
          dsimp [W]; nlinarith [Nat.cast_nonneg (α := ℝ) k₂.1]
        linarith
      · have hstep : (rank k₂ : ℝ) + 1 ≤ (rank k₁ : ℝ) := by exact_mod_cast hgt
        have : W k₂ < W k₁ := by
          dsimp [W]; nlinarith [Nat.cast_nonneg (α := ℝ) k₁.1]
        linarith
    dsimp [W] at hEq
    rw [hrank_eq] at hEq
    have : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective this)
  have hW_lt : ∀ l k : Fin N, (∀ c, D l c ≤ D k c) → D l ≠ D k → W k < W l := by
    intro l k hle hneD
    have hrank_lt : rank k < rank l := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun m hm => ?_, fun hEq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        refine ⟨fun c => le_trans (hle c) (hm.1 c), fun heq => ?_⟩
        apply hneD
        ext c
        exact le_antisymm (hle c) (heq ▸ hm.1 c)
      · have hk_in : k ∈ Finset.univ.filter (fun m : Fin N => (∀ c, D l c ≤ D m c) ∧ D l ≠ D m) := by
          simp [hle, hneD]
        rw [← hEq] at hk_in
        simp at hk_in
    have hstep : (rank k : ℝ) + 1 ≤ (rank l : ℝ) := by exact_mod_cast hrank_lt
    have hk_lt : (k.1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt k.2
    dsimp [W]
    nlinarith [Nat.cast_nonneg (α := ℝ) l.1]
  let Φ (n : Fin N → ℤ) : ℝ := ∑ k : Fin N, (n k : ℝ) * W k
  have hΦ_move : ∀ n k l, Φ (n + gridUnit l - gridUnit k) = Φ n + W l - W k := by
    intro n k l
    have h2 : ∀ p : Fin N, ∑ m : Fin N, (gridUnit p m : ℝ) * W m = W p := by
      intro p
      simp [gridUnit, Pi.single_apply]
    dsimp only [Φ]
    rw [← h2 l, ← h2 k, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub, Int.cast_add]
    ring
  let Efin : Finset (Fin N → ℤ) := hfin.toFinset
  have hEne : Efin.Nonempty := by
    obtain ⟨n, hn⟩ := hne
    exact ⟨n, hfin.mem_toFinset.mpr hn⟩
  obtain ⟨n₀, hn₀_mem, hn₀_max⟩ := Efin.exists_max_image Φ hEne
  have hn₀ : (∀ c, 0 ≤ b n₀ c) ∧ a n₀ ≠ a' n₀ := hfin.mem_toFinset.mp hn₀_mem
  let K₀ : Finset (Fin N) := Finset.univ.filter fun k => a n₀ k ≠ a' n₀ k
  have hK₀_ne : K₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hn₀.2
    ext k
    by_contra hk
    have : k ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [h] at this
    exact Finset.notMem_empty k this
  have hK₀_card : r + 1 ≤ K₀.card := by
    by_contra hlt
    have hle : K₀.card ≤ r := by omega
    have hrem : r - K₀.card ≤ (Finset.univ \ K₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let S : Finset (Fin N) := K₀ ∪ T
    have hdisj : Disjoint K₀ T :=
      Finset.disjoint_left.mpr fun k hkK hkT => (Finset.mem_sdiff.mp (hTsub hkT)).2 hkK
    have hScard : S.card = r := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    have hlin := Fintype.linearIndependent_iff.mp (hv S hScard)
      (fun k : ↥S => a n₀ k.1 - a' n₀ k.1)
    have hsum0 : ∑ k : ↥S, (a n₀ k.1 - a' n₀ k.1) • v k.1 = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort S (fun k => (a n₀ k - a' n₀ k) * v k j)]
      have hfull : ∑ k ∈ S, (a n₀ k - a' n₀ k) * v k j =
          ∑ k : Fin N, (a n₀ k - a' n₀ k) * v k j := by
        refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS => ?_
        have hkK : k ∉ K₀ := fun hk => hkS (Finset.mem_union_left T hk)
        have heq : a n₀ k = a' n₀ k := by
          by_contra hne'
          exact hkK (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne'⟩)
        simp [heq]
      rw [hfull]
      have hrepj := congrFun (hrep n₀ hn₀.1) j
      simp only [sub_mul, Finset.sum_sub_distrib, hrepj, sub_self]
    have hall0 := hlin hsum0
    obtain ⟨k, hkK⟩ := hK₀_ne
    have h0 := hall0 ⟨k, Finset.mem_union_left T hkK⟩
    exact (Finset.mem_filter.mp hkK).2 (sub_eq_zero.mp h0)
  let MinSet : Set (ι → ℝ) :=
    {τ ∈ Set.range D | ∀ τ' ∈ Set.range D, (∀ c, τ' c ≤ τ c) → τ' = τ}
  have hmaps : D '' (K₀ : Set (Fin N)) ⊆ MinSet := by
    rintro _ ⟨k, hkK, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    rintro _ ⟨l, rfl⟩ hle
    by_contra hneD
    have hW := hW_lt l k hle hneD
    let n' : Fin N → ℤ := n₀ + gridUnit l - gridUnit k
    have hbn' : ∀ c, 0 ≤ b n' c := by
      intro c
      rw [hb n₀ k l]
      linarith [hn₀.1 c, hle c]
    have hdiff : a n' l - a' n' l ≠ 0 := by
      rw [hmove n₀ k l hn₀.1 hbn']
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hkK).2
    have hn'_mem : n' ∈ Efin :=
      hfin.mem_toFinset.mpr ⟨hbn', fun hEq => hdiff (by simp [hEq])⟩
    have hmax := hn₀_max n' hn'_mem
    rw [hΦ_move] at hmax
    linarith
  have hinj : Set.InjOn D (K₀ : Set (Fin N)) := by
    intro k₁ hk₁ k₂ hk₂ hEq
    by_contra hne_k
    have hWne : W k₁ ≠ W k₂ := fun h => hne_k (hW_inj h)
    rcases lt_or_gt_of_ne hWne with hlt | hgt
    · let n' : Fin N → ℤ := n₀ + gridUnit k₂ - gridUnit k₁
      have hbn' : ∀ c, 0 ≤ b n' c := by
        intro c
        rw [hb n₀ k₁ k₂, hEq]
        linarith [hn₀.1 c]
      have hdiff : a n' k₂ - a' n' k₂ ≠ 0 := by
        rw [hmove n₀ k₁ k₂ hn₀.1 hbn']
        exact sub_ne_zero.mpr (Finset.mem_filter.mp hk₁).2
      have hn'_mem : n' ∈ Efin :=
        hfin.mem_toFinset.mpr ⟨hbn', fun hEq' => hdiff (by simp [hEq'])⟩
      have hmax := hn₀_max n' hn'_mem
      rw [hΦ_move] at hmax
      linarith
    · let n' : Fin N → ℤ := n₀ + gridUnit k₁ - gridUnit k₂
      have hbn' : ∀ c, 0 ≤ b n' c := by
        intro c
        rw [hb n₀ k₂ k₁, hEq]
        linarith [hn₀.1 c]
      have hdiff : a n' k₁ - a' n' k₁ ≠ 0 := by
        rw [hmove n₀ k₂ k₁ hn₀.1 hbn']
        exact sub_ne_zero.mpr (Finset.mem_filter.mp hk₂).2
      have hn'_mem : n' ∈ Efin :=
        hfin.mem_toFinset.mpr ⟨hbn', fun hEq' => hdiff (by simp [hEq'])⟩
      have hmax := hn₀_max n' hn'_mem
      rw [hΦ_move] at hmax
      linarith
  have hMin_fin : MinSet.Finite := (Set.finite_range D).subset fun _ h => h.1
  have hcard_img : (K₀.image D).card = K₀.card := Finset.card_image_of_injOn hinj
  have hsub_img : ((K₀.image D : Finset (ι → ℝ)) : Set (ι → ℝ)) ⊆ MinSet := by
    rw [Finset.coe_image]
    exact hmaps
  calc
    r + 1 ≤ K₀.card := hK₀_card
    _ = (K₀.image D).card := hcard_img.symm
    _ = ((K₀.image D : Finset (ι → ℝ)) : Set (ι → ℝ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ MinSet.ncard := Set.ncard_le_ncard hsub_img hMin_fin

end HadwigerThreeClasses
