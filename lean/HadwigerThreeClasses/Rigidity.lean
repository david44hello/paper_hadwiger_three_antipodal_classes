-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Prelims

/-!
# Rigidity at the Body Bound (Section 4)

Proves the self-contained rigidity engine shared by Theorem 1.1 (`body`), Corollary 1.2
(`cor:polytopes`), and Theorem 1.5 (`four`):
- Hull vertex reduction `minLights K X = minLights K (hullVertices X)`,
- Polytope vertex illumination `illuminationNumber K = minLights K V`,
- General rigidity theorem (`rigidity_of_exclusivity_bound`): if `m(X) ≤ V(X)` and every
  compatible pair `u, v ∈ hullVertices X` enjoys the exclusivity volume gain
  `m(P) + vol(E(P, u, v)) / (2 vol K) ≤ V(P)`, then `m(X) ≤ 2^d` with equality iff
  `IsParallelotope K ∧ extremePoints ℝ K ⊆ X`.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped Classical Pointwise

variable {d : ℕ}

/-- Every extreme point of `conv X` lies in `X`, so `hullVertices X` is exact. -/
theorem coe_hullVertices (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (hullVertices X : Set (EuclideanSpace ℝ (Fin d))) =
      Set.extremePoints ℝ (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) := by
  ext x
  simp only [hullVertices, Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩

/-- Helper: every point of a compact convex hull of a finite set `S` is a convex combination of
`extremePoints ℝ (convexHull ℝ S)`. -/
private lemma convexHull_eq_convexHull_extremePoints
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hcomp : IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hkm : closure (convexHull ℝ
      (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
    closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite :=
    S.finite_toSet.subset extremePoints_convexHull_subset
  calc
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
        = closure (convexHull ℝ
            (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))) := hkm.symm
    _ = convexHull ℝ
            (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :=
      (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq

private lemma mem_convexHull_sum
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ S) :
    ∃ (ι : Type) (t : Finset ι) (w : ι → ℝ) (z : ι → EuclideanSpace ℝ (Fin d)),
      (∀ i ∈ t, 0 ≤ w i) ∧ ∑ i ∈ t, w i = 1 ∧ (∀ i ∈ t, z i ∈ S) ∧
      ∑ i ∈ t, w i • z i = x := by
  rw [convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩
  refine ⟨ι, t, w, z, hw0, hw1, hz, ?_⟩
  rw [← hcm, t.centerMass_eq_of_sum_1 z hw1]

private lemma sum_mem_convexHull
    {S : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} {t : Finset ι}
    {w : ι → ℝ} {z : ι → EuclideanSpace ℝ (Fin d)}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ S) :
    ∑ i ∈ t, w i • z i ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S).sum_mem hw0 hw1 fun i hi => subset_convexHull ℝ S (hz i hi)

/-- Helper: if `V` illuminates all points of a set `S ⊆ K`, then `V` illuminates `convexHull ℝ S`. -/
private lemma illuminatesSet_convexHull
    {K : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ K)
    {V : Finset (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSK : S ⊆ K) (hV : IlluminatesSet K V S) :
    IlluminatesSet K V (convexHull ℝ S) := by
  intro x hx
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_sum hx
  have hex : ∃ i₀ ∈ t, 0 < w i₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ t, w i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw0 i hi)
    linarith
  obtain ⟨i₀, hi₀, hwi₀⟩ := hex
  obtain ⟨v, hvV, hvol⟩ := hV (z i₀) (hz i₀ hi₀)
  exact ⟨v, hvV, illuminates_convexComb hconv hw0 hw1 (fun i hi => hSK (hz i hi)) hi₀ hwi₀ hvol⟩

/-- Replacing `X` by `hullVertices X` preserves `minLights K`. -/
theorem minLights_eq_hullVertices
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : (X : Set _) ⊆ K) :
    minLights K X = minLights K (hullVertices X) := by
  apply le_antisymm _ (minLights_mono hK (Finset.filter_subset _ _))
  obtain ⟨V, hVcard, hV⟩ := exists_finset_minLights hK (hullVertices X)
  change minLights K X ≤ minLights K (hullVertices X)
  rw [← hVcard]
  apply minLights_le_of_illuminatesSet
  have hhull : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆
      convexHull ℝ (hullVertices X : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_hullVertices, ← convexHull_eq_convexHull_extremePoints]
    exact subset_convexHull ℝ _
  have hsubK : (hullVertices X : Set _) ⊆ K := fun p hp => hX (Finset.filter_subset _ _ hp)
  exact fun x hx => illuminatesSet_convexHull hK.1 hsubK hV x (hhull hx)

/-- For a full-dimensional polytope `K` with vertex set `V = extremePoints ℝ K`,
`illuminationNumber K = minLights K V`. -/
theorem illuminationNumber_eq_minLights_vertices
    (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hPoly : IsPolytope K) (hInt : (interior K).Nonempty)
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : (V : Set _) = Set.extremePoints ℝ K) :
    illuminationNumber K = minLights K V := by
  have hK : IsConvexBody K := isConvexBody_of_isPolytope hPoly hInt
  have hVf : (V : Set _) ⊆ frontier K := by
    rw [hV]; exact hK.extremePoints_subset_frontier hd
  have hVK : (V : Set _) ⊆ K := fun x hx => hK.frontier_subset (hVf hx)
  have hKeq : K = convexHull ℝ (V : Set _) := by
    rcases hPoly with ⟨S, rfl⟩
    rw [hV]
    exact convexHull_eq_convexHull_extremePoints S
  obtain ⟨W₀, hW₀card, hW₀⟩ := exists_finset_minLights hK V
  have hW₀_all : IlluminatesSet K W₀ (frontier K) := fun x hx =>
    illuminatesSet_convexHull hK.1 hVK hW₀ x (hKeq ▸ hK.frontier_subset hx)
  apply le_antisymm
  · rw [← hW₀card]
    exact Nat.sInf_le ⟨W₀, rfl, hW₀_all⟩
  · have hne : {n : ℕ | ∃ W : Finset (EuclideanSpace ℝ (Fin d)),
        W.card = n ∧ IlluminatesSet K W (frontier K)}.Nonempty :=
      ⟨W₀.card, W₀, rfl, hW₀_all⟩
    obtain ⟨W, hWcard, hW⟩ := Nat.sInf_mem hne
    change W.card = illuminationNumber K at hWcard
    rw [← hWcard]
    exact minLights_le_of_illuminatesSet fun x hx => hW x (hVf hx)

/-! ### Exposed faces, 2D parallelograms, and prism induction (Section 4) -/

private def IsExposedFace (K F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧
  ∃ φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, (∀ z ∈ K, 0 ≤ φ z) ∧ F = {z ∈ K | φ z = 0}

private lemma affineMap_sum_eq {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin d)) (hw1 : ∑ i ∈ t, w i = 1)
    (φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    φ (∑ i ∈ t, w i • z i) = ∑ i ∈ t, w i * φ (z i) := by
  have hbase : ∀ x : EuclideanSpace ℝ (Fin d), φ x = φ.linear x + φ 0 := fun x => by
    have := φ.map_vadd 0 x
    simpa [vadd_eq_add] using this
  calc
    φ (∑ i ∈ t, w i • z i)
        = φ.linear (∑ i ∈ t, w i • z i) + φ 0 := hbase _
    _ = (∑ i ∈ t, w i * φ.linear (z i)) + (∑ i ∈ t, w i) * φ 0 := by
      rw [map_sum, hw1, one_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    _ = ∑ i ∈ t, w i * (φ.linear (z i) + φ 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ t, w i * φ (z i) := Finset.sum_congr rfl fun i _ => by rw [← hbase (z i)]

private lemma isExposedFace_convexHull_filter
    {S : Finset (EuclideanSpace ℝ (Fin d))} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsExposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) F) :
    F = convexHull ℝ ((S.filter fun x => x ∈ F : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
  rcases hF with ⟨hFsub, _, φ, hφnn, hFeq⟩
  have hFconv : Convex ℝ F := by
    rw [hFeq]
    intro x hx y hy a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
    have hsum : a • x + b • y = ∑ i : Fin 2, (![a, b] i) • (![x, y] i) := by
      simp [Fin.sum_univ_two]
    rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_two, hab])]
    simp [Fin.sum_univ_two, hx.2, hy.2]
  apply le_antisymm
  · intro z hz
    have hzK : z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := hFsub hz
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hzK
    let t' := t.filter fun i => 0 < w i
    have hsum_t' : ∑ i ∈ t', w i = 1 := by
      calc ∑ i ∈ t', w i = ∑ i ∈ t, w i :=
            Finset.sum_subset (Finset.filter_subset _ _) fun i hit hi' => by
              have : ¬ 0 < w i := fun h => hi' (Finset.mem_filter.mpr ⟨hit, h⟩)
              linarith [hw0 i hit]
        _ = 1 := hw1
    have hvec_t' : ∑ i ∈ t', w i • pts i = ∑ i ∈ t, w i • pts i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hit hi' => ?_
      have : ¬ 0 < w i := fun h => hi' (Finset.mem_filter.mpr ⟨hit, h⟩)
      have hwz : w i = 0 := by linarith [hw0 i hit]
      simp [hwz]
    have hφ0 : φ (∑ i ∈ t', w i • pts i) = 0 := by
      rw [hvec_t']; exact (hFeq ▸ hz).2
    rw [affineMap_sum_eq t' w pts hsum_t' φ] at hφ0
    have hpts_in : ∀ i ∈ t', pts i ∈ ((S.filter fun x => x ∈ F : Finset _) : Set _) := by
      intro i hi
      have hit : i ∈ t := (Finset.mem_filter.mp hi).1
      have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
      have hptS : pts i ∈ S := Finset.mem_coe.mp (hpts i hit)
      have hptK : pts i ∈ convexHull ℝ (S : Set _) := subset_convexHull ℝ _ hptS
      have hterm0 : w i * φ (pts i) = 0 := by
        have hle := Finset.single_le_sum
          (fun j hj => mul_nonneg (hw0 j (Finset.mem_filter.mp hj).1)
            (hφnn _ (subset_convexHull ℝ _ (hpts j (Finset.mem_filter.mp hj).1)))) hi
        have hnn := mul_nonneg (le_of_lt hwi) (hφnn _ hptK)
        linarith
      have hφi : φ (pts i) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwi)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hptS, hFeq.symm ▸ ⟨hptK, hφi⟩⟩)
    rw [← hvec_t']
    exact sum_mem_convexHull (fun i hi => hw0 i (Finset.mem_filter.mp hi).1) hsum_t' hpts_in
  · exact convexHull_min (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) hFconv

private lemma isExposedFace_extremePoints
    {K F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsExposedFace K F) :
    Set.extremePoints ℝ F = F ∩ Set.extremePoints ℝ K := by
  rcases hF with ⟨hFsub, _, φ, hφnn, hFeq⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, hFsub hx.1, fun a ha b hb hopen => ?_⟩
    rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
    have hφx : φ x = 0 := (hFeq ▸ hx.1).2
    have hsum : s • a + t • b = ∑ i : Fin 2, (![s, t] i) • (![a, b] i) := by
      simp [Fin.sum_univ_two]
    have hφsum : s * φ a + t * φ b = 0 := by
      have h1 := congrArg φ hcomb
      rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_two, hst])] at h1
      simpa [Fin.sum_univ_two, hφx] using h1
    have hφa : φ a = 0 := by nlinarith [hφnn a ha, hφnn b hb]
    have hφb : φ b = 0 := by nlinarith [hφnn a ha, hφnn b hb]
    exact hx.2 (hFeq.symm ▸ ⟨ha, hφa⟩) (hFeq.symm ▸ ⟨hb, hφb⟩) ⟨s, t, hs, ht, hst, hcomb⟩
  · rintro ⟨hxF, hxE⟩
    exact ⟨hxF, fun a ha b hb hopen => hxE.2 (hFsub ha) (hFsub hb) hopen⟩

private lemma isExposedFace_trans
    {S : Finset (EuclideanSpace ℝ (Fin d))} {G H : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsExposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) G)
    (hH : IsExposedFace G H) :
    IsExposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) H := by
  rcases hG with ⟨hGsub, _, φ, hφnn, hGeq⟩
  rcases hH with ⟨hHsub, hHne, ψ, hψnn, hHeq⟩
  let Sout := S.filter fun x => x ∉ G
  have hφ_pos : ∀ x ∈ Sout, 0 < φ x := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hxK : x ∈ convexHull ℝ (S : Set _) := subset_convexHull ℝ _ hxS
    have hxnotG : x ∉ G := (Finset.mem_filter.mp hx).2
    have hne : φ x ≠ 0 := fun h0 => hxnotG (hGeq.symm ▸ ⟨hxK, h0⟩)
    exact lt_of_le_of_ne (hφnn x hxK) (Ne.symm hne)
  let Mval : ℝ := 1 + ∑ x ∈ Sout, max 0 ((1 - ψ x) / φ x)
  have hM_pos : 0 < Mval := by
    have hnn : 0 ≤ ∑ x ∈ Sout, max 0 ((1 - ψ x) / φ x) :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    linarith
  let χ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun z => Mval * φ z + ψ z
      linear := Mval • φ.linear + ψ.linear
      map_vadd' := fun z v => by
        simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have h1 := φ.map_vadd z v
        have h2 := ψ.map_vadd z v
        simp only [vadd_eq_add] at h1 h2
        rw [h1, h2]; ring }
  have hχ_pos_out : ∀ x ∈ Sout, 0 < χ x := by
    intro x hx
    have hφx : 0 < φ x := hφ_pos x hx
    have hle : max 0 ((1 - ψ x) / φ x) ≤ ∑ y ∈ Sout, max 0 ((1 - ψ y) / φ y) :=
      Finset.single_le_sum (f := fun y => max 0 ((1 - ψ y) / φ y)) (fun y _ => le_max_left _ _) hx
    have hMge : (1 - ψ x) / φ x < Mval := by
      have : (1 - ψ x) / φ x ≤ max 0 ((1 - ψ x) / φ x) := le_max_right _ _
      linarith
    have hmul : 1 - ψ x < Mval * φ x := (div_lt_iff₀ hφx).mp hMge
    dsimp [χ]; linarith
  have hχ_nn_S : ∀ x ∈ S, 0 ≤ χ x := by
    intro x hx
    by_cases hxG : x ∈ G
    · have hφ0 : φ x = 0 := (hGeq ▸ hxG).2
      dsimp [χ]; rw [hφ0, mul_zero, zero_add]; exact hψnn x hxG
    · exact le_of_lt (hχ_pos_out x (Finset.mem_filter.mpr ⟨hx, hxG⟩))
  have hχ_nn : ∀ z ∈ convexHull ℝ (S : Set _), 0 ≤ χ z := by
    intro z hz
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
    rw [affineMap_sum_eq t w pts hw1 χ]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hχ_nn_S _ (hpts i hi))
  refine ⟨hHsub.trans hGsub, hHne, χ, hχ_nn, ?_⟩
  ext z
  constructor
  · intro hzH
    have hzG : z ∈ G := hHsub hzH
    refine ⟨hGsub hzG, ?_⟩
    have hφz : φ z = 0 := (show z ∈ {z ∈ convexHull ℝ (S : Set _) | φ z = 0} from hGeq ▸ hzG).2
    have hψz : ψ z = 0 := (show z ∈ {z ∈ G | ψ z = 0} from hHeq ▸ hzH).2
    dsimp [χ]; rw [hφz, hψz]; ring
  · rintro ⟨hzK, hχz⟩
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hzK
    have hsum0 : ∑ i ∈ t, w i * χ (pts i) = 0 := by
      rw [← affineMap_sum_eq t w pts hw1 χ]; exact hχz
    have hφ_all0 : ∀ i ∈ t, w i * φ (pts i) = 0 := by
      intro i hi
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hwpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi)
        have hterm0 : w i * χ (pts i) = 0 := by
          have hle := Finset.single_le_sum (fun j hj => mul_nonneg (hw0 j hj) (hχ_nn_S _ (hpts j hj))) hi
          have hnn := mul_nonneg (le_of_lt hwpos) (hχ_nn_S _ (hpts i hi))
          linarith
        have hχi : χ (pts i) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwpos)
        have hinG : pts i ∈ G := by
          by_contra hnotG
          have hpos := hχ_pos_out (pts i) (Finset.mem_filter.mpr ⟨hpts i hi, hnotG⟩)
          linarith
        have hφpt : φ (pts i) = 0 :=
          (show pts i ∈ {z ∈ convexHull ℝ (S : Set _) | φ z = 0} from hGeq ▸ hinG).2
        rw [hφpt, mul_zero]
    have hφz : φ (∑ i ∈ t, w i • pts i) = 0 := by
      rw [affineMap_sum_eq t w pts hw1 φ]
      exact Finset.sum_eq_zero hφ_all0
    have hzK' : ∑ i ∈ t, w i • pts i ∈ convexHull ℝ (S : Set _) := sum_mem_convexHull hw0 hw1 hpts
    have hzG : ∑ i ∈ t, w i • pts i ∈ G := hGeq.symm ▸ ⟨hzK', hφz⟩
    have hψz : ψ (∑ i ∈ t, w i • pts i) = 0 := by
      dsimp [χ] at hχz; rw [hφz, mul_zero, zero_add] at hχz; exact hχz
    exact hHeq.symm ▸ ⟨hzG, hψz⟩

/-- Separating an extreme point `v` of a polytope `K = conv S` by a supporting affine functional. -/
private lemma exists_exposing_point_functional
    {S : Finset (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      (∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ φ z) ∧
      φ v = 0 ∧
      (∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), φ z = 0 → z = v) := by
  let S' : Finset (EuclideanSpace ℝ (Fin d)) := S.erase v
  by_cases hS' : S' = ∅
  · refine ⟨0, fun _ _ => le_rfl, rfl, fun z hz _ => ?_⟩
    have hSsub : S ⊆ {v} := fun x hx => by
      by_contra hne
      have : x ∈ S' := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hx⟩
      rw [hS'] at this; exact Finset.notMem_empty x this
    have hz1 : z ∈ convexHull ℝ ({v} : Set _) := convexHull_mono (by exact_mod_cast hSsub) hz
    simpa [convexHull_singleton] using hz1
  · have hv_notQ : v ∉ convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d))) := by
      intro hvQ
      obtain ⟨ι, t, w, pts, hw0, hw1, hpts, hv_eq⟩ := mem_convexHull_sum hvQ
      have hex : ∃ i₀ ∈ t, 0 < w i₀ := by
        by_contra h; push Not at h
        have : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hw0 i hi)
        linarith
      obtain ⟨i₀, hi₀, hwi₀⟩ := hex
      have hpts_ne : pts i₀ ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp (hpts i₀ hi₀))).1
      have hpts_K : ∀ i ∈ t, pts i ∈ convexHull ℝ (S : Set _) := fun i hi =>
        subset_convexHull ℝ _ (Finset.mem_of_mem_erase (Finset.mem_coe.mp (hpts i hi)))
      by_cases hwi1 : w i₀ = 1
      · have hrem0 : ∑ i ∈ t.erase i₀, w i • pts i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hit := Finset.mem_of_mem_erase hi
          have hsum_er : w i₀ + ∑ j ∈ t.erase i₀, w j = 1 := by
            rw [Finset.add_sum_erase t w hi₀, hw1]
          have hle := Finset.single_le_sum (fun j hj => hw0 j (Finset.mem_of_mem_erase hj)) hi
          have : w i = 0 := by linarith [hw0 i hit]
          simp [this]
        have : pts i₀ = v := by
          rw [← hv_eq, ← Finset.add_sum_erase t (fun i => w i • pts i) hi₀, hwi1, one_smul,
            hrem0, add_zero]
        exact hpts_ne this
      · have hwi_lt1 : w i₀ < 1 := by
          have hle := Finset.single_le_sum hw0 hi₀
          exact lt_of_le_of_ne (hle.trans hw1.le) hwi1
        set W : ℝ := 1 - w i₀
        have hW_pos : 0 < W := by linarith
        set y : EuclideanSpace ℝ (Fin d) := ∑ i ∈ t.erase i₀, (w i / W) • pts i
        have hW_sum : ∑ i ∈ t.erase i₀, w i = W := by
          have := Finset.add_sum_erase t w hi₀; linarith
        have hyK : y ∈ convexHull ℝ (S : Set _) := by
          apply (convex_convexHull ℝ _).sum_mem
          · intro i hi; exact div_nonneg (hw0 i (Finset.mem_of_mem_erase hi)) (le_of_lt hW_pos)
          · rw [← Finset.sum_div, hW_sum, div_self (ne_of_gt hW_pos)]
          · intro i hi; exact hpts_K i (Finset.mem_of_mem_erase hi)
        have hopen : v ∈ openSegment ℝ (pts i₀) y := by
          refine ⟨w i₀, W, hwi₀, hW_pos, by ring, ?_⟩
          rw [← hv_eq, ← Finset.add_sum_erase t (fun i => w i • pts i) hi₀]
          congr 1
          dsimp [y]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hW_pos)]
        exact hpts_ne (hv.2 (hpts_K i₀ hi₀) hyK hopen)
    have hQclosed : IsClosed (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d)))) :=
      (S'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, c, hfv, hfQ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQclosed hv_notQ
    let φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
      { toFun := fun z => f z - f v
        linear := f.toLinearMap
        map_vadd' := fun z u => by
          simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring }
    have hφS : ∀ x ∈ S, 0 ≤ φ x := by
      intro x hx
      by_cases hxv : x = v
      · subst hxv; simp [φ]
      · have hxQ : x ∈ convexHull ℝ (S' : Set _) :=
          subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        dsimp [φ]; linarith [hfQ x hxQ]
    have hφnn : ∀ z ∈ convexHull ℝ (S : Set _), 0 ≤ φ z := by
      intro z hz
      obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
      rw [affineMap_sum_eq t w pts hw1 φ]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hφS _ (hpts i hi))
    refine ⟨φ, hφnn, by simp [φ], fun z hz hφz => ?_⟩
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
    have hsum0 : ∑ i ∈ t, w i * φ (pts i) = 0 := by
      rw [← affineMap_sum_eq t w pts hw1 φ]; exact hφz
    have hall_v : ∀ i ∈ t, w i • pts i = w i • v := by
      intro i hi
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hwpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi)
        have hterm0 : w i * φ (pts i) = 0 := by
          have hle := Finset.single_le_sum (fun j hj => mul_nonneg (hw0 j hj) (hφS _ (hpts j hj))) hi
          have hnn := mul_nonneg (le_of_lt hwpos) (hφS _ (hpts i hi))
          linarith
        have hφi : φ (pts i) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwpos)
        have hxv : pts i = v := by
          by_contra hne
          have hxQ : pts i ∈ convexHull ℝ (S' : Set _) :=
            subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hne, hpts i hi⟩)
          dsimp [φ] at hφi; linarith [hfQ (pts i) hxQ]
        rw [hxv]
    rw [Finset.sum_congr rfl hall_v, ← Finset.sum_smul, hw1, one_smul]

/-- A 1-dimensional polytope `F = conv S` is a closed segment `[u, v]` between two distinct
extreme points `u, v ∈ S`. -/
private lemma polytope_dim1_eq_segment
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) = 1) :
    ∃ u v : EuclideanSpace ℝ (Fin d), u ≠ v ∧
      u ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      v ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) = segment ℝ u v := by
  set F := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hV_eq : F = convexHull ℝ (Set.extremePoints ℝ F) := convexHull_eq_convexHull_extremePoints S
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : F = ∅ := by simp [F, h]
    rw [this, vectorSpan_empty] at hdim
    simp at hdim
  -- Pick a nonzero vector w ∈ vectorSpan ℝ F
  obtain ⟨⟨w, hw⟩, hw_ne⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := vectorSpan ℝ F)).mp (by omega)
  have hw0 : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
  -- Functional ℓ z = ⟨w, z⟩ is injective on F (up to constant)!
  have hspan_eq : vectorSpan ℝ F = ℝ ∙ w := by
    have hle : ℝ ∙ w ≤ vectorSpan ℝ F := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
    have hfin1 : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw0
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨u, huS, hu_min⟩ := S.exists_min_image (fun z => inner ℝ w z) hS_ne
  obtain ⟨v, hvS, hv_max⟩ := S.exists_max_image (fun z => inner ℝ w z) hS_ne
  have huF : u ∈ F := subset_convexHull ℝ _ huS
  have hvF : v ∈ F := subset_convexHull ℝ _ hvS
  have hbound : ∀ z ∈ F, inner ℝ w u ≤ inner ℝ w z ∧ inner ℝ w z ≤ inner ℝ w v := by
    intro z hz
    obtain ⟨ι, t, wt, pts, hwt0, hwt1, hpts, rfl⟩ := mem_convexHull_sum hz
    have hlin : inner ℝ w (∑ i ∈ t, wt i • pts i) = ∑ i ∈ t, wt i * inner ℝ w (pts i) := by
      simp [inner_sum, inner_smul_right]
    rw [hlin]
    constructor
    · calc inner ℝ w u = ∑ i ∈ t, wt i * inner ℝ w u := by rw [← Finset.sum_mul, hwt1, one_mul]
        _ ≤ ∑ i ∈ t, wt i * inner ℝ w (pts i) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu_min _ (hpts i hi)) (hwt0 i hi)
    · calc ∑ i ∈ t, wt i * inner ℝ w (pts i)
          ≤ ∑ i ∈ t, wt i * inner ℝ w v :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv_max _ (hpts i hi)) (hwt0 i hi)
        _ = inner ℝ w v := by rw [← Finset.sum_mul, hwt1, one_mul]
  have huv_lt : inner ℝ w u < inner ℝ w v := by
    by_contra hle
    push Not at hle
    have hconst : ∀ z ∈ F, inner ℝ w (z - u) = 0 := fun z hz => by
      rw [inner_sub_right]
      have hb := hbound z hz
      linarith
    have hall0 : ∀ x ∈ vectorSpan ℝ F, inner ℝ w x = 0 := by
      intro x hx
      rw [vectorSpan_def] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨a, ha, b, hb, rfl⟩
        have h1 := hconst a ha
        have h2 := hconst b hb
        simp only [vsub_eq_sub, inner_sub_right] at h1 h2 ⊢
        linarith
      | zero => simp
      | add x₁ x₂ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
      | smul c x₁ _ ih => rw [inner_smul_right, ih, mul_zero]
    have hww : inner ℝ w w = 0 := hall0 w hw
    exact hw0 (inner_self_eq_zero.mp hww)
  have huv_ne : u ≠ v := fun h => by rw [h] at huv_lt; exact lt_irrefl _ huv_lt
  -- Every z ∈ F has z - u = t • (v - u) with t ∈ [0, 1]
  have hFeq : F = segment ℝ u v := by
    apply le_antisymm
    · intro z hz
      have hzu : z - u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hz huF
      have hvu : v - u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hvF huF
      rw [hspan_eq, Submodule.mem_span_singleton] at hzu hvu
      obtain ⟨tz, htz⟩ := hzu
      obtain ⟨tv, htv⟩ := hvu
      have hww_pos : 0 < inner ℝ w w := real_inner_self_pos.mpr hw0
      have htv_pos : 0 < tv := by
        have h1 : inner ℝ w (v - u) = tv * inner ℝ w w := by rw [← htv, inner_smul_right]
        rw [inner_sub_right] at h1
        nlinarith
      have htz_bounds : 0 ≤ tz ∧ tz ≤ tv := by
        have h1 : inner ℝ w (z - u) = tz * inner ℝ w w := by rw [← htz, inner_smul_right]
        have h2 : inner ℝ w (v - u) = tv * inner ℝ w w := by rw [← htv, inner_smul_right]
        rw [inner_sub_right] at h1 h2
        have hb := hbound z hz
        constructor <;> nlinarith
      set s : ℝ := tz / tv
      have hs0 : 0 ≤ s := div_nonneg htz_bounds.1 (le_of_lt htv_pos)
      have hs1 : s ≤ 1 := (div_le_one htv_pos).mpr htz_bounds.2
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      have hz_eq : z = u + s • (v - u) := by
        have h1 : s • (v - u) = z - u := by
          rw [← htv, ← htz, smul_smul, div_mul_cancel₀ _ (ne_of_gt htv_pos)]
        calc z = u + (z - u) := by abel
          _ = u + s • (v - u) := by rw [h1]
      rw [hz_eq, smul_sub, sub_smul, one_smul]; abel
    · exact (convex_convexHull ℝ _).segment_subset huF hvF
  have hu_ext : u ∈ Set.extremePoints ℝ F := by
    refine ⟨huF, fun a ha b hb hopen => ?_⟩
    rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
    have ha_ge := (hbound a ha).1
    have hb_ge := (hbound b hb).1
    have hinner : s * inner ℝ w a + t * inner ℝ w b = inner ℝ w u := by
      have := congrArg (inner ℝ w) hcomb
      simpa [inner_add_right, inner_smul_right] using this
    have ha_eq : inner ℝ w a = inner ℝ w u := by
      by_contra hne
      have hlt : inner ℝ w u < inner ℝ w a := lt_of_le_of_ne ha_ge (Ne.symm hne)
      have h1 : s * inner ℝ w u < s * inner ℝ w a := mul_lt_mul_of_pos_left hlt hs
      have h2 : t * inner ℝ w u ≤ t * inner ℝ w b := mul_le_mul_of_nonneg_left hb_ge (le_of_lt ht)
      have h3 : s * inner ℝ w u + t * inner ℝ w u = inner ℝ w u := by rw [← add_mul, hst, one_mul]
      linarith
    have hau : a - u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ ha huF
    rw [hspan_eq, Submodule.mem_span_singleton] at hau
    obtain ⟨ta, hta⟩ := hau
    have h1 : ta * inner ℝ w w = 0 := by
      have := congrArg (inner ℝ w) hta
      simp only [inner_smul_right, inner_sub_right, ha_eq, sub_self] at this
      exact this
    have hta0 : ta = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt (real_inner_self_pos.mpr hw0))
    have : a - u = 0 := by rw [← hta, hta0, zero_smul]
    exact sub_eq_zero.mp this
  have hv_ext : v ∈ Set.extremePoints ℝ F := by
    refine ⟨hvF, fun a ha b hb hopen => ?_⟩
    rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
    have ha_le := (hbound a ha).2
    have hb_le := (hbound b hb).2
    have hinner : s * inner ℝ w a + t * inner ℝ w b = inner ℝ w v := by
      have := congrArg (inner ℝ w) hcomb
      simpa [inner_add_right, inner_smul_right] using this
    have ha_eq : inner ℝ w a = inner ℝ w v := by
      by_contra hne
      have hlt : inner ℝ w a < inner ℝ w v := lt_of_le_of_ne ha_le hne
      have h1 : s * inner ℝ w a < s * inner ℝ w v := mul_lt_mul_of_pos_left hlt hs
      have h2 : t * inner ℝ w b ≤ t * inner ℝ w v := mul_le_mul_of_nonneg_left hb_le (le_of_lt ht)
      have h3 : s * inner ℝ w v + t * inner ℝ w v = inner ℝ w v := by rw [← add_mul, hst, one_mul]
      linarith
    have hav : a - v ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ ha hvF
    rw [hspan_eq, Submodule.mem_span_singleton] at hav
    obtain ⟨ta, hta⟩ := hav
    have h1 : ta * inner ℝ w w = 0 := by
      have := congrArg (inner ℝ w) hta
      simp only [inner_smul_right, inner_sub_right, ha_eq, sub_self] at this
      exact this
    have hta0 : ta = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt (real_inner_self_pos.mpr hw0))
    have : a - v = 0 := by rw [← hta, hta0, zero_smul]
    exact sub_eq_zero.mp this
  exact ⟨u, v, huv_ne, hu_ext, hv_ext, hFeq⟩

/-- Every polytope of affine dimension `k ≥ 1` has a 1-dimensional exposed face containing any
given extreme point `u`. -/
private lemma exists_edge_at_vertex :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
        Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) = k →
        ∀ u ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))),
          ∃ G, IsExposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) G ∧
            Module.finrank ℝ (vectorSpan ℝ G) = 1 ∧ u ∈ G := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk S hdim u hu
    set F := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
    by_cases hk1 : k = 1
    · refine ⟨F, ⟨Subset.rfl, ⟨u, hu.1⟩, 0, fun _ _ => le_rfl, by ext z; simp⟩, hk1 ▸ hdim, hu.1⟩
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨φ₀, hφ₀nn, hφ₀u, hφ₀uniq⟩ := exists_exposing_point_functional hu
      -- Since finrank (vectorSpan ℝ F) ≥ 2, there exist v₁, v₂ ∈ S such that v₁ - u, v₂ - u are independent
      have hS_ne_u : ∃ v₁ ∈ S, v₁ ≠ u := by
        by_contra h
        push Not at h
        have hsub : F ⊆ {u} := convexHull_min (fun x hx => Set.mem_singleton_iff.mpr (h x hx)) (convex_singleton u)
        have hle : Module.finrank ℝ (vectorSpan ℝ F) ≤ Module.finrank ℝ (vectorSpan ℝ ({u} : Set _)) :=
          Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
        rw [vectorSpan_singleton, finrank_bot] at hle
        omega
      obtain ⟨v₁, hv₁S, hv₁ne⟩ := hS_ne_u
      have hS_indep : ∃ v₂ ∈ S, v₂ - u ∉ (ℝ ∙ (v₁ - u) : Submodule ℝ _) := by
        by_contra h
        push Not at h
        have hspan : vectorSpan ℝ F ≤ ℝ ∙ (v₁ - u) := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro x ⟨a, ha, b, hb, rfl⟩
          have hmem : ∀ z ∈ F, z - u ∈ (ℝ ∙ (v₁ - u) : Submodule ℝ _) := by
            intro z hz
            obtain ⟨ι, t, w, pts, _, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
            have hdiff : (∑ i ∈ t, w i • pts i) - u = ∑ i ∈ t, w i • (pts i - u) := by
              simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
            rw [hdiff]
            exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (h (pts i) (hpts i hi))
          have h1 := hmem a ha
          have h2 := hmem b hb
          change a - b ∈ (ℝ ∙ (v₁ - u) : Submodule ℝ _)
          have : a - b = (a - u) - (b - u) := by abel
          rw [this]
          exact Submodule.sub_mem _ h1 h2
        have hle := Submodule.finrank_mono hspan
        have hfin1 : Module.finrank ℝ (ℝ ∙ (v₁ - u)) = 1 :=
          finrank_span_singleton (sub_ne_zero.mpr hv₁ne)
        omega
      obtain ⟨v₂, hv₂S, hv₂ind⟩ := hS_indep
      have hv₂ne : v₂ ≠ u := fun h => hv₂ind (by simp [h])
      -- Build a linear functional ψ with ψ(v₂ - u) = 0 and ψ(v₁ - u) < 0 using orthogonal projection
      let w₂ := v₂ - u
      let w₁ := v₁ - u
      have hw₂_ne : w₂ ≠ 0 := sub_ne_zero.mpr hv₂ne
      let eperp : EuclideanSpace ℝ (Fin d) :=
        w₁ - (inner ℝ w₁ w₂ / inner ℝ w₂ w₂) • w₂
      have heperp_orth : inner ℝ eperp w₂ = 0 := by
        dsimp [eperp]
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          div_mul_cancel₀ _ (ne_of_gt (real_inner_self_pos.mpr hw₂_ne)), sub_self]
      have heperp_ne : eperp ≠ 0 := by
        intro h0
        apply hv₂ind
        have : w₁ = (inner ℝ w₁ w₂ / inner ℝ w₂ w₂) • w₂ := sub_eq_zero.mp h0
        -- wait: that shows w₁ ∈ ℝ ∙ w₂, so check if inner w₁ w₂ ≠ 0!
        by_cases hc : inner ℝ w₁ w₂ = 0
        · rw [hc, zero_div, zero_smul] at this
          exact absurd this (sub_ne_zero.mpr hv₁ne)
        · set c_rat : ℝ := inner ℝ w₁ w₂ / inner ℝ w₂ w₂
          have hne_c : c_rat ≠ 0 := div_ne_zero hc (ne_of_gt (real_inner_self_pos.mpr hw₂_ne))
          refine Submodule.mem_span_singleton.mpr ⟨c_rat⁻¹, ?_⟩
          change c_rat⁻¹ • w₁ = w₂
          rw [show w₁ = c_rat • w₂ from this, smul_smul, inv_mul_cancel₀ hne_c, one_smul]
      have heperp_w₁ : 0 < inner ℝ eperp w₁ := by
        have h1 : inner ℝ eperp eperp = inner ℝ eperp w₁ := by
          nth_rw 2 [show eperp = w₁ - (inner ℝ w₁ w₂ / inner ℝ w₂ w₂) • w₂ from rfl]
          rw [inner_sub_right, inner_smul_right, heperp_orth, mul_zero, sub_zero]
        rw [← h1]
        exact real_inner_self_pos.mpr heperp_ne
      let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => -inner ℝ eperp (z - u)
          linear := -(innerSL ℝ eperp).toLinearMap
          map_vadd' := fun z v => by
            simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
            rw [add_sub_assoc, inner_add_right]; ring }
      have hψu : ψ u = 0 := by simp [ψ]
      have hψv₂ : ψ v₂ = 0 := by simp [ψ, w₂, heperp_orth]
      have hψv₁ : ψ v₁ < 0 := by change -inner ℝ eperp w₁ < 0; linarith
      -- Tilt φ₀ by ψ until first vertex hits 0
      let Sneg : Finset (EuclideanSpace ℝ (Fin d)) := S.filter fun x => ψ x < 0
      have hSneg_ne : Sneg.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨hv₁S, hψv₁⟩⟩
      obtain ⟨vstar, hvstar_mem, hvstar_min⟩ :=
        Sneg.exists_min_image (fun x => φ₀ x / (-ψ x)) hSneg_ne
      have hvstar_S : vstar ∈ S := (Finset.mem_filter.mp hvstar_mem).1
      have hvstar_ψ : ψ vstar < 0 := (Finset.mem_filter.mp hvstar_mem).2
      have hvstar_ne : vstar ≠ u := fun h => by rw [h, hψu] at hvstar_ψ; exact lt_irrefl 0 hvstar_ψ
      have hvstar_φ₀ : 0 < φ₀ vstar := by
        have hnn := hφ₀nn vstar (subset_convexHull ℝ _ hvstar_S)
        have hne : φ₀ vstar ≠ 0 := fun h0 => hvstar_ne (hφ₀uniq vstar (subset_convexHull ℝ _ hvstar_S) h0)
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      let lam : ℝ := φ₀ vstar / (-ψ vstar)
      have hlam_pos : 0 < lam := div_pos hvstar_φ₀ (by linarith)
      let φ₁ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => φ₀ z + lam * ψ z
          linear := φ₀.linear + lam • ψ.linear
          map_vadd' := fun z v => by
            simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            have h1 := φ₀.map_vadd z v
            have h2 := ψ.map_vadd z v
            simp only [vadd_eq_add] at h1 h2
            rw [h1, h2]; ring }
      have hφ₁S : ∀ x ∈ S, 0 ≤ φ₁ x := by
        intro x hx
        by_cases hneg : ψ x < 0
        · have hle : lam ≤ φ₀ x / (-ψ x) := hvstar_min x (Finset.mem_filter.mpr ⟨hx, hneg⟩)
          have hmul : lam * (-ψ x) ≤ φ₀ x := (le_div_iff₀ (by linarith)).mp hle
          dsimp [φ₁]; linarith
        · push Not at hneg
          dsimp [φ₁]; nlinarith [hφ₀nn x (subset_convexHull ℝ _ hx)]
      have hφ₁nn : ∀ z ∈ F, 0 ≤ φ₁ z := by
        intro z hz
        obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
        rw [affineMap_sum_eq t w pts hw1 φ₁]
        exact Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hφ₁S _ (hpts i hi))
      let F₁ : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | φ₁ z = 0}
      have huF₁ : u ∈ F₁ := ⟨hu.1, by simp [φ₁, hφ₀u, hψu]⟩
      have hvstar_F₁ : vstar ∈ F₁ := by
        refine ⟨subset_convexHull ℝ _ hvstar_S, ?_⟩
        dsimp [φ₁, lam]
        have hne : ψ vstar ≠ 0 := ne_of_lt hvstar_ψ
        field_simp; ring
      have hF₁_exp : IsExposedFace F F₁ := ⟨fun _ h => h.1, ⟨u, huF₁⟩, φ₁, hφ₁nn, rfl⟩
      have hF₁_eq : F₁ = convexHull ℝ ((S.filter fun x => x ∈ F₁ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
        convert isExposedFace_convexHull_filter (S := S) hF₁_exp
      have hdim_ge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ F₁) := by
        have hmem : vstar - u ∈ vectorSpan ℝ F₁ := vsub_mem_vectorSpan ℝ hvstar_F₁ huF₁
        have hle : Module.finrank ℝ (ℝ ∙ (vstar - u)) ≤ Module.finrank ℝ (vectorSpan ℝ F₁) :=
          Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        rw [finrank_span_singleton (sub_ne_zero.mpr hvstar_ne)] at hle
        exact hle
      have hdim_lt : Module.finrank ℝ (vectorSpan ℝ F₁) < k := by
        rw [← hdim]
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne (vectorSpan_mono ℝ fun _ h => h.1) fun hEq => ?_
        -- If vectorSpan F₁ = vectorSpan F, then φ₁.linear vanishes on vectorSpan F, so φ₁ = 0 on F!
        have hφ₁_zero_span : ∀ x ∈ vectorSpan ℝ F₁, φ₁.linear x = 0 := by
          intro x hx
          rw [vectorSpan_def] at hx
          induction hx using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨a, ha, b, hb, rfl⟩
            have h1 := φ₁.map_vadd b (a - b)
            simp only [vadd_eq_add, sub_add_cancel] at h1
            have : φ₁.linear (a - b) = φ₁ a - φ₁ b := by linarith
            change φ₁.linear (a - b) = 0
            rw [this, ha.2, hb.2, sub_self]
          | zero => simp
          | add x₁ x₂ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
          | smul c x₁ _ ih => rw [map_smul, ih, smul_zero]
        have hv₂_span : v₂ - u ∈ vectorSpan ℝ F₁ := by
          rw [hEq]; exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ hv₂S) hu.1
        have h0 := hφ₁_zero_span (v₂ - u) hv₂_span
        have h1 := φ₁.map_vadd u (v₂ - u)
        simp only [vadd_eq_add, sub_add_cancel] at h1
        have hφ₁v₂ : φ₁ v₂ = 0 := by linarith [huF₁.2]
        dsimp [φ₁] at hφ₁v₂
        rw [hψv₂, mul_zero, add_zero] at hφ₁v₂
        exact hv₂ne (hφ₀uniq v₂ (subset_convexHull ℝ _ hv₂S) hφ₁v₂)
      have hu_F₁_ext : u ∈ Set.extremePoints ℝ F₁ := by
        rw [isExposedFace_extremePoints hF₁_exp]; exact ⟨huF₁, hu⟩
      obtain ⟨G, hG_exp, hG_dim, huG⟩ :=
        ih (Module.finrank ℝ (vectorSpan ℝ F₁)) hdim_lt hdim_ge1
          (S.filter fun x => x ∈ F₁) (by rw [← hF₁_eq]) u (by rwa [← hF₁_eq])
      rw [← hF₁_eq] at hG_exp
      exact ⟨G, isExposedFace_trans hF₁_exp hG_exp, hG_dim, huG⟩

/-- Edge-graph connectivity of a polytope: any two extreme points `p, q` are joined by a chain
of 1-dimensional exposed faces (edges). -/
private lemma edge_graph_connected
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (p q : EuclideanSpace ℝ (Fin d))
    (hp : p ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :
    Relation.ReflTransGen
      (fun a b => a ≠ b ∧ a ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
        b ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
        IsExposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) (segment ℝ a b)) p q := by
  set F := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  let Adj (a b : EuclideanSpace ℝ (Fin d)) : Prop :=
    a ≠ b ∧ a ∈ Set.extremePoints ℝ F ∧ b ∈ Set.extremePoints ℝ F ∧
    IsExposedFace F (segment ℝ a b)
  obtain ⟨φq, hφq_nn, hφq_q, hφq_uniq⟩ := exists_exposing_point_functional hq
  -- Strong induction on #{x ∈ S | φq x < φq a}
  suffices ∀ (m : ℕ) (a : EuclideanSpace ℝ (Fin d)),
      a ∈ Set.extremePoints ℝ F →
      (S.filter fun x => φq x < φq a).card ≤ m →
      Relation.ReflTransGen Adj a q by
    exact this (S.filter fun x => φq x < φq p).card p hp le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ha hm
    by_cases haq : a = q
    · subst haq; exact Relation.ReflTransGen.refl
    · have hφq_a_pos : 0 < φq a := by
        have hnn := hφq_nn a ha.1
        have hne : φq a ≠ 0 := fun h0 => haq (hφq_uniq a ha.1 h0)
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      obtain ⟨φ₀, hφ₀nn, hφ₀a, hφ₀uniq⟩ := exists_exposing_point_functional ha
      let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => φq z - φq a
          linear := φq.linear
          map_vadd' := fun z v => by
            simp only [vadd_eq_add]
            have := φq.map_vadd z v
            simp only [vadd_eq_add] at this; linarith }
      have hψa : ψ a = 0 := by simp [ψ]
      have hqS : q ∈ S := extremePoints_convexHull_subset hq
      have hψq : ψ q < 0 := by dsimp [ψ]; linarith
      let Sneg : Finset (EuclideanSpace ℝ (Fin d)) := S.filter fun x => ψ x < 0
      have hSneg_ne : Sneg.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqS, hψq⟩⟩
      obtain ⟨vstar, hvstar_mem, hvstar_min⟩ :=
        Sneg.exists_min_image (fun x => φ₀ x / (-ψ x)) hSneg_ne
      have hvstar_S : vstar ∈ S := (Finset.mem_filter.mp hvstar_mem).1
      have hvstar_ψ : ψ vstar < 0 := (Finset.mem_filter.mp hvstar_mem).2
      have hvstar_ne : vstar ≠ a := fun h => by rw [h, hψa] at hvstar_ψ; exact lt_irrefl 0 hvstar_ψ
      have hvstar_φ₀ : 0 < φ₀ vstar := by
        have hnn := hφ₀nn vstar (subset_convexHull ℝ _ hvstar_S)
        have hne : φ₀ vstar ≠ 0 := fun h0 => hvstar_ne (hφ₀uniq vstar (subset_convexHull ℝ _ hvstar_S) h0)
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      let lam : ℝ := φ₀ vstar / (-ψ vstar)
      have hlam_pos : 0 < lam := div_pos hvstar_φ₀ (by linarith)
      let φ₁ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => φ₀ z + lam * ψ z
          linear := φ₀.linear + lam • ψ.linear
          map_vadd' := fun z v => by
            simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            have h1 := φ₀.map_vadd z v
            have h2 := ψ.map_vadd z v
            simp only [vadd_eq_add] at h1 h2
            rw [h1, h2]; ring }
      have hφ₁S : ∀ x ∈ S, 0 ≤ φ₁ x := by
        intro x hx
        by_cases hneg : ψ x < 0
        · have hle : lam ≤ φ₀ x / (-ψ x) := hvstar_min x (Finset.mem_filter.mpr ⟨hx, hneg⟩)
          have hmul : lam * (-ψ x) ≤ φ₀ x := (le_div_iff₀ (by linarith)).mp hle
          dsimp [φ₁]; linarith
        · push Not at hneg
          dsimp [φ₁]; nlinarith [hφ₀nn x (subset_convexHull ℝ _ hx)]
      have hφ₁nn : ∀ z ∈ F, 0 ≤ φ₁ z := by
        intro z hz
        obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
        rw [affineMap_sum_eq t w pts hw1 φ₁]
        exact Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hφ₁S _ (hpts i hi))
      let F₁ : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | φ₁ z = 0}
      have haF₁ : a ∈ F₁ := ⟨ha.1, by simp [φ₁, hφ₀a, hψa]⟩
      have hvstar_F₁ : vstar ∈ F₁ := by
        refine ⟨subset_convexHull ℝ _ hvstar_S, ?_⟩
        dsimp [φ₁, lam]
        have hne : ψ vstar ≠ 0 := ne_of_lt hvstar_ψ
        field_simp; ring
      have hF₁_exp : IsExposedFace F F₁ := ⟨fun _ h => h.1, ⟨a, haF₁⟩, φ₁, hφ₁nn, rfl⟩
      have hF₁_eq : F₁ = convexHull ℝ ((S.filter fun x => x ∈ F₁ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
        convert isExposedFace_convexHull_filter (S := S) hF₁_exp
      have hdim_ge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ F₁) := by
        have hmem : vstar - a ∈ vectorSpan ℝ F₁ := vsub_mem_vectorSpan ℝ hvstar_F₁ haF₁
        have hle : Module.finrank ℝ (ℝ ∙ (vstar - a)) ≤ Module.finrank ℝ (vectorSpan ℝ F₁) :=
          Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        rw [finrank_span_singleton (sub_ne_zero.mpr hvstar_ne)] at hle
        exact hle
      have ha_F₁_ext : a ∈ Set.extremePoints ℝ F₁ := by
        rw [isExposedFace_extremePoints hF₁_exp]; exact ⟨haF₁, ha⟩
      obtain ⟨G, hG_exp, hG_dim, haG⟩ :=
        exists_edge_at_vertex (Module.finrank ℝ (vectorSpan ℝ F₁)) hdim_ge1
          (S.filter fun x => x ∈ F₁) (by rw [← hF₁_eq]) a (by rwa [← hF₁_eq])
      rw [← hF₁_eq] at hG_exp
      have hG_expF : IsExposedFace F G := isExposedFace_trans hF₁_exp hG_exp
      have hG_eq : G = convexHull ℝ ((S.filter fun x => x ∈ G : Finset _) : Set (EuclideanSpace ℝ (Fin d))) :=
        isExposedFace_convexHull_filter hG_expF
      obtain ⟨u, v, huv_ne, huG_ext, hvG_ext, hG_seg⟩ :=
        polytope_dim1_eq_segment (S := S.filter fun x => x ∈ G) (by rw [← hG_eq]; exact hG_dim)
      rw [← hG_eq] at huG_ext hvG_ext hG_seg
      have ha_G_ext : a ∈ Set.extremePoints ℝ G := by
        rw [isExposedFace_extremePoints hG_expF]; exact ⟨haG, ha⟩
      -- Since G = segment ℝ u v and a ∈ extremePoints ℝ G, a = u or a = v!
      have ha_end : a = u ∨ a = v := by
        have ha_seg : a ∈ segment ℝ u v := hG_seg ▸ haG
        rcases ha_seg with ⟨s, t, hs, ht, hst, hcomb⟩
        by_cases hs0 : s = 0
        · right; rw [hs0, zero_smul, zero_add] at hcomb
          have ht1 : t = 1 := by linarith
          rw [ht1, one_smul] at hcomb; exact hcomb.symm
        · by_cases ht0 : t = 0
          · left; rw [ht0, zero_smul, add_zero] at hcomb
            have hs1 : s = 1 := by linarith
            rw [hs1, one_smul] at hcomb; exact hcomb.symm
          · exfalso
            have hopen : a ∈ openSegment ℝ u v :=
              ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht (Ne.symm ht0), hst, hcomb⟩
            have h1 := ha_G_ext.2 huG_ext.1 hvG_ext.1 hopen
            have h2 := ha_G_ext.2 hvG_ext.1 huG_ext.1 (openSegment_symm ℝ u v ▸ hopen)
            exact huv_ne (h1.trans h2.symm)
      -- Let r be the other endpoint of G
      obtain ⟨r, har_ne, hrG_ext, hseg_ar⟩ :
          ∃ r, a ≠ r ∧ r ∈ Set.extremePoints ℝ G ∧ G = segment ℝ a r := by
        rcases ha_end with hEq | hEq
        · exact ⟨v, hEq ▸ huv_ne, hvG_ext, hEq ▸ hG_seg⟩
        · exact ⟨u, hEq ▸ huv_ne.symm, huG_ext, (hEq ▸ hG_seg).trans (segment_symm ℝ _ _)⟩
      have hrF_ext : r ∈ Set.extremePoints ℝ F := by
        have h := isExposedFace_extremePoints hG_expF
        rw [h] at hrG_ext
        exact hrG_ext.2
      have hrF₁ : r ∈ F₁ := hG_exp.1 hrG_ext.1
      have hφq_lt : φq r < φq a := by
        have hφ₀r_pos : 0 < φ₀ r := by
          have hnn := hφ₀nn r hrF_ext.1
          have hne : φ₀ r ≠ 0 := fun h0 => har_ne (hφ₀uniq r hrF_ext.1 h0).symm
          exact lt_of_le_of_ne hnn (Ne.symm hne)
        have h0 : φ₀ r + lam * (φq r - φq a) = 0 := hrF₁.2
        nlinarith
      have hcard_lt : (S.filter fun x => φq x < φq r).card < (S.filter fun x => φq x < φq a).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun hEq => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, lt_trans hx.2 hφq_lt⟩
        · have hrS : r ∈ S := extremePoints_convexHull_subset hrF_ext
          have hr_in : r ∈ S.filter fun x => φq x < φq a := Finset.mem_filter.mpr ⟨hrS, hφq_lt⟩
          rw [← hEq] at hr_in
          exact lt_irrefl _ (Finset.mem_filter.mp hr_in).2
      have hadj : Adj a r := ⟨har_ne, ha, hrF_ext, hseg_ar ▸ hG_expF⟩
      exact Relation.ReflTransGen.head hadj
        (ih (S.filter fun x => φq x < φq r).card (by omega) r hrF_ext le_rfl)

/-- Property inherited by every exposed face of an equality polytope in Section 4. -/
private def IsAntipodalEdgePolytope (F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsPolytope F ∧
  (∀ G, IsExposedFace F G → Module.finrank ℝ (vectorSpan ℝ G) = 1 →
    ∃ u v, u ≠ v ∧ G = segment ℝ u v ∧ Antipodal F u v) ∧
  (∀ z ∈ F, ∃ p ∈ F, ∃ v ∈ Set.extremePoints ℝ F, (2 : ℝ) • z = p + v)

private lemma isAntipodalEdgePolytope_exposedFace
    {F G : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsAntipodalEdgePolytope F) (hG : IsExposedFace F G) :
    IsAntipodalEdgePolytope G := by
  rcases hF with ⟨⟨S, rfl⟩, hedges, hdoub⟩
  have hGpoly : IsPolytope G := ⟨S.filter fun x => x ∈ G, isExposedFace_convexHull_filter hG⟩
  refine ⟨hGpoly, ?_, ?_⟩
  · intro H hH hHdim
    have hHF : IsExposedFace (convexHull ℝ (S : Set _)) H := isExposedFace_trans hG hH
    obtain ⟨u, v, huv, hseg, _, _, ℓ, hbound, hlt⟩ := hedges H hHF hHdim
    have huG : u ∈ G := hH.1 (hseg ▸ left_mem_segment ℝ u v)
    have hvG : v ∈ G := hH.1 (hseg ▸ right_mem_segment ℝ u v)
    exact ⟨u, v, huv, hseg, huG, hvG, ℓ, fun z hz => hbound z (hG.1 hz), hlt⟩
  · intro z hzG
    obtain ⟨p, hpF, v, hvExt, h2z⟩ := hdoub z (hG.1 hzG)
    rcases hG with ⟨hGsub, _, φ, hφnn, hGeq⟩
    have hφz : φ z = 0 := (hGeq ▸ hzG).2
    have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v = z := by
      have h1 : (2 : ℝ) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v) = (2 : ℝ) • z := by
        rw [smul_add, smul_smul, smul_smul]; norm_num; exact h2z.symm
      exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h1
    have hsum : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v =
        ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] i) • (![p, v] i) := by
      simp [Fin.sum_univ_two]
    have hφpv : (1 / 2 : ℝ) * φ p + (1 / 2 : ℝ) * φ v = 0 := by
      have h1 := congrArg φ hmid
      rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_two]; norm_num)] at h1
      simpa [Fin.sum_univ_two, hφz] using h1
    have hφp : φ p = 0 := by nlinarith [hφnn p hpF, hφnn v hvExt.1]
    have hφv : φ v = 0 := by nlinarith [hφnn p hpF, hφnn v hvExt.1]
    have hpG : p ∈ G := hGeq.symm ▸ ⟨hpF, hφp⟩
    have hvG : v ∈ G := hGeq.symm ▸ ⟨hvExt.1, hφv⟩
    have hvExtG : v ∈ Set.extremePoints ℝ G := by
      rw [isExposedFace_extremePoints ⟨hGsub, ⟨z, hzG⟩, φ, hφnn, hGeq⟩]
      exact ⟨hvG, hvExt⟩
    exact ⟨p, hpG, v, hvExtG, h2z⟩

private lemma no_triangle_of_doubling
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFconv : Convex ℝ F)
    {a b c : EuclideanSpace ℝ (Fin d)} (haF : a ∈ F) (hbF : b ∈ F) (hcF : c ∈ F)
    (xc yc : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hxa : xc a = 0) (hya : yc a = 0) (hxb : xc b = 1) (hyb : yc b = 0)
    (hc_y : 0 < yc c)
    (hy_nn : ∀ z ∈ F, 0 ≤ yc z)
    (hleft : ∀ z ∈ F, xc c * yc z ≤ yc c * xc z)
    (hright : ∀ z ∈ F, (1 - xc c) * yc z ≤ yc c * (1 - xc z))
    (hL_inj : ∀ v ∈ vectorSpan ℝ F, xc.linear v = 0 → yc.linear v = 0 → v = 0)
    (hdoub : ∀ z ∈ F, ∃ p ∈ F, ∃ v ∈ Set.extremePoints ℝ F, (2 : ℝ) • z = p + v) :
    False := by
  have hlin_val : ∀ (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin d)),
      f.linear (w - a) = f w - f a := fun f w => by
    have h1 := f.map_vadd a (w - a); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
  let ymax : ℝ := yc c
  let lc (z : EuclideanSpace ℝ (Fin d)) : ℝ := yc z / ymax
  let lb (z : EuclideanSpace ℝ (Fin d)) : ℝ := xc z - xc c * (yc z / ymax)
  let la (z : EuclideanSpace ℝ (Fin d)) : ℝ := 1 - lb z - lc z
  have hl_nn : ∀ z ∈ F, 0 ≤ la z ∧ 0 ≤ lb z ∧ 0 ≤ lc z := by
    intro z hz
    have h1 : 0 ≤ yc z := hy_nn z hz
    have h2 : xc c * yc z ≤ ymax * xc z := hleft z hz
    have h3 : (1 - xc c) * yc z ≤ ymax * (1 - xc z) := hright z hz
    refine ⟨?_, ?_, div_nonneg h1 (le_of_lt hc_y)⟩
    · dsimp [la, lb, lc]
      have h4 : (1 - xc c) * (yc z / ymax) ≤ 1 - xc z := by
        rw [mul_div_assoc', div_le_iff₀ hc_y]; linarith
      linarith
    · dsimp [lb]
      have h4 : xc c * (yc z / ymax) ≤ xc z := by
        rw [mul_div_assoc', div_le_iff₀ hc_y]; linarith
      linarith
  have hrep_abc : ∀ z ∈ F, z = la z • a + lb z • b + lc z • c := by
    intro z hz
    have hdiff_span : z - (la z • a + lb z • b + lc z • c) ∈ vectorSpan ℝ F := by
      have h1 : z - (la z • a + lb z • b + lc z • c) =
          (z - a) - lb z • (b - a) - lc z • (c - a) := by
        dsimp [la]; module
      rw [h1]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (vsub_mem_vectorSpan ℝ hz haF)
          (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hbF haF)))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hcF haF))
    have h1 : z - (la z • a + lb z • b + lc z • c) =
        (z - a) - lb z • (b - a) - lc z • (c - a) := by dsimp [la]; module
    have hdx : xc.linear (z - (la z • a + lb z • b + lc z • c)) = 0 := by
      rw [h1, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hlin_val, hlin_val, hlin_val, hxa, hxb, sub_zero, sub_zero, sub_zero]
      dsimp [lb, lc]; ring
    have hdy : yc.linear (z - (la z • a + lb z • b + lc z • c)) = 0 := by
      rw [h1, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hlin_val, hlin_val, hlin_val, hya, hyb, sub_zero, sub_zero, sub_zero]
      dsimp [lc]; rw [mul_zero, sub_zero, div_mul_cancel₀ _ (ne_of_gt hc_y), sub_self]
    exact sub_eq_zero.mp (hL_inj _ hdiff_span hdx hdy)
  have hext_sub : ∀ v ∈ Set.extremePoints ℝ F, v = a ∨ v = b ∨ v = c := by
    intro v hv
    have hnn := hl_nn v hv.1
    have hv_eq := hrep_abc v hv.1
    have hsum1 : la v + lb v + lc v = 1 := by dsimp [la]; ring
    by_cases h1 : la v = 1
    · left; have hb0 : lb v = 0 := by linarith [hnn.2.1, hnn.2.2]
      have hc0 : lc v = 0 := by linarith [hnn.2.1, hnn.2.2]
      rw [h1, hb0, hc0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hv_eq; exact hv_eq
    · by_cases h2 : lb v = 1
      · right; left; have ha0 : la v = 0 := by linarith [hnn.1, hnn.2.2]
        have hc0 : lc v = 0 := by linarith [hnn.1, hnn.2.2]
        rw [ha0, h2, hc0, one_smul, zero_smul, zero_smul, zero_add, add_zero] at hv_eq; exact hv_eq
      · by_cases h3 : lc v = 1
        · right; right; have ha0 : la v = 0 := by linarith [hnn.1, hnn.2.1]
          have hb0 : lb v = 0 := by linarith [hnn.1, hnn.2.1]
          rw [ha0, hb0, h3, one_smul, zero_smul, zero_smul, zero_add, zero_add] at hv_eq; exact hv_eq
        · exfalso
          by_cases ha_pos : 0 < la v
          · set W := 1 - la v
            have hW_pos : 0 < W := lt_of_le_of_ne (by dsimp [W]; linarith [hnn.2.1, hnn.2.2])
              (fun h => h1 (by dsimp [W] at h; linarith))
            set y := (lb v / W) • b + (lc v / W) • c
            have hsumW : lb v / W + lc v / W = 1 := by
              rw [← add_div, show lb v + lc v = W by dsimp [W]; linarith, div_self (ne_of_gt hW_pos)]
            have hyF : y ∈ F := hFconv hbF hcF
              (div_nonneg hnn.2.1 (le_of_lt hW_pos)) (div_nonneg hnn.2.2 (le_of_lt hW_pos)) hsumW
            have hopen : v ∈ openSegment ℝ a y := by
              refine ⟨la v, W, ha_pos, hW_pos, by dsimp [W]; ring, ?_⟩
              dsimp [y]; rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ (ne_of_gt hW_pos), mul_div_cancel₀ _ (ne_of_gt hW_pos),
                ← add_assoc, ← hv_eq]
            have hva : a = v := hv.2 haF hyF hopen
            have : la a = 1 := by simp [la, lb, lc, hxa, hya]
            rw [hva] at this; exact h1 this
          · have ha0 : la v = 0 := by linarith [hnn.1]
            have hb_pos : 0 < lb v := lt_of_le_of_ne hnn.2.1 (fun h => h3 (by linarith))
            have hc_pos : 0 < lc v := lt_of_le_of_ne hnn.2.2 (fun h => h2 (by linarith))
            have hopen : v ∈ openSegment ℝ b c := by
              refine ⟨lb v, lc v, hb_pos, hc_pos, by linarith, ?_⟩
              rw [ha0, zero_smul, zero_add] at hv_eq; exact hv_eq.symm
            have hvb : b = v := hv.2 hbF hcF hopen
            have : lb b = 1 := by simp [lb, hxb, hyb]
            rw [hvb] at this; exact h2 this
  let zmid : EuclideanSpace ℝ (Fin d) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have hzmid_F : zmid ∈ F := by
    have h1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ F :=
      hFconv haF hbF (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c ∈ F :=
      hFconv h1 hcF (by norm_num) (by norm_num) (by norm_num)
    convert h2 using 1; module
  obtain ⟨p, hpF, v, hvExt, h2z⟩ := hdoub zmid hzmid_F
  have hx_mid : xc zmid = (1 / 3 : ℝ) + (1 / 3 : ℝ) * xc c := by
    have hsum : zmid = ∑ i : Fin 3, (![(1 / 3 : ℝ), 1 / 3, 1 / 3] i) • (![a, b, c] i) := by
      simp [zmid, Fin.sum_univ_three]
    rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_three]; norm_num)]
    simp [Fin.sum_univ_three, hxa, hxb]
  have hy_mid : yc zmid = (1 / 3 : ℝ) * yc c := by
    have hsum : zmid = ∑ i : Fin 3, (![(1 / 3 : ℝ), 1 / 3, 1 / 3] i) • (![a, b, c] i) := by
      simp [zmid, Fin.sum_univ_three]
    rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_three]; norm_num)]
    simp [Fin.sum_univ_three, hya, hyb]
  have hmid_eq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v = zmid := by
    have : (2 : ℝ) • ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v) = (2 : ℝ) • zmid := by
      rw [smul_add, smul_smul, smul_smul]; norm_num; exact h2z.symm
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) this
  have hx_pv : xc p + xc v = 2 * xc zmid := by
    have hsum : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v =
        ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] i) • (![p, v] i) := by simp [Fin.sum_univ_two]
    have h1 := congrArg xc hmid_eq
    rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_two]; norm_num)] at h1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  have hy_pv : yc p + yc v = 2 * yc zmid := by
    have hsum : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • v =
        ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] i) • (![p, v] i) := by simp [Fin.sum_univ_two]
    have h1 := congrArg yc hmid_eq
    rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_two]; norm_num)] at h1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  have hp_y := hy_nn p hpF
  have hp_l := hleft p hpF
  have hp_r := hright p hpF
  rcases hext_sub v hvExt with rfl | rfl | rfl
  · rw [hxa, hx_mid] at hx_pv; rw [hya, hy_mid] at hy_pv
    have hxp : xc p = 2 / 3 + 2 / 3 * xc c := by linarith
    have hyp : yc p = 2 / 3 * yc c := by linarith
    rw [hxp, hyp] at hp_r; linarith
  · rw [hxb, hx_mid] at hx_pv; rw [hyb, hy_mid] at hy_pv
    have hxp : xc p = -1 / 3 + 2 / 3 * xc c := by linarith
    have hyp : yc p = 2 / 3 * yc c := by linarith
    rw [hxp, hyp] at hp_l; linarith
  · rw [hy_mid] at hy_pv; linarith

private lemma polytope_2d_finish_parallelogram
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) = 2)
    (hedges : ∀ G : Set (EuclideanSpace ℝ (Fin d)),
      IsExposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) G →
      Module.finrank ℝ (vectorSpan ℝ G) = 1 →
      ∃ u v, u ≠ v ∧ G = segment ℝ u v ∧
        Antipodal (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) u v)
    {a b c dpt : EuclideanSpace ℝ (Fin d)}
    (haF : a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hbF : b ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hcF : c ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hdF : dpt ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (xc yc : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hxa : xc a = 0) (hya : yc a = 0) (hxb : xc b = 1) (hyb : yc b = 0)
    (hx_range : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ xc z ∧ xc z ≤ 1)
    (hy_nn : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ yc z)
    (hL_inj : ∀ v ∈ vectorSpan ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))),
      xc.linear v = 0 → yc.linear v = 0 → v = 0)
    (hdecomp : ∀ ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, ∃ α β : ℝ,
      ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), ℓ z - ℓ a = α * xc z + β * yc z)
    (hc_y : 0 < yc c)
    (hy_le_c : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), yc z ≤ yc c)
    (hy_eq_cd : yc c = yc dpt)
    (hxc_lt_xd : xc c < xc dpt)
    (hleft : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), xc c * yc z ≤ yc c * xc z)
    (hright : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (1 - xc dpt) * yc z ≤ yc dpt * (1 - xc z)) :
    ∃ c' ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      c' - a ∉ (ℝ ∙ (b - a) : Submodule ℝ _) ∧
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
        {z | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          z = a + s • (b - a) + t • (c' - a)} := by
  let F : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hlin_val : ∀ (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin d)),
      f.linear (w - a) = f w - f a := fun f w => by
    have h1 := f.map_vadd a (w - a); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
  set ymax : ℝ := yc c
  let φT : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun z => ymax - yc z
      linear := -yc.linear
      map_vadd' := fun z v => by
        simp only [vadd_eq_add, LinearMap.neg_apply]
        have := yc.map_vadd z v; simp only [vadd_eq_add] at this; linarith }
  have hφT_nn : ∀ z ∈ F, 0 ≤ φT z := fun z hz => by dsimp [φT]; linarith [hy_le_c z hz]
  let Gtop : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | φT z = 0}
  have hcT : c ∈ Gtop := ⟨hcF, by simp [φT, ymax]⟩
  have hdT : dpt ∈ Gtop := ⟨hdF, by simp [φT, ymax, hy_eq_cd]⟩
  have hcd_ne : c ≠ dpt := fun h => by rw [h] at hxc_lt_xd; exact lt_irrefl _ hxc_lt_xd
  have hGT_exp : IsExposedFace F Gtop := ⟨fun _ h => h.1, ⟨c, hcT⟩, φT, hφT_nn, rfl⟩
  have hGT_dim : Module.finrank ℝ (vectorSpan ℝ Gtop) = 1 := by
    have hge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ Gtop) := by
      have hle := Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hdT hcT)))
      rwa [vsub_eq_sub, finrank_span_singleton (sub_ne_zero.mpr hcd_ne.symm)] at hle
    have hlt2 : Module.finrank ℝ (vectorSpan ℝ Gtop) < 2 := by
      rw [← hdim]
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (vectorSpan_mono ℝ fun _ h => h.1) fun hEq => ?_
      have hca_in : a - c ∈ vectorSpan ℝ Gtop := by
        rw [hEq]; exact vsub_mem_vectorSpan ℝ haF hcF
      have hφT0 : ∀ v ∈ vectorSpan ℝ Gtop, φT.linear v = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        induction hv using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨p, hp, q, hq, rfl⟩
          have h1 := φT.map_vadd q (p - q)
          simp only [vadd_eq_add, sub_add_cancel] at h1
          have : φT.linear (p - q) = φT p - φT q := by linarith
          change φT.linear (p - q) = 0
          rw [this, hp.2, hq.2, sub_self]
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
      have h0 := hφT0 (a - c) hca_in
      have h1 := φT.map_vadd c (a - c)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      rw [h0, zero_add] at h1
      dsimp [φT] at h1; rw [hya] at h1; linarith
    omega
  have hGT_seg : Gtop = segment ℝ c dpt := by
    apply le_antisymm
    · intro z hz
      have hzy : yc z = ymax := by dsimp [Gtop, φT] at hz; linarith [hz.2]
      have hxz_ge : xc c ≤ xc z := by
        have := hleft z hz.1; rw [hzy] at this; nlinarith
      have hxz_le : xc z ≤ xc dpt := by
        have := hright z hz.1; rw [hzy, ← hy_eq_cd] at this; nlinarith
      set t : ℝ := (xc z - xc c) / (xc dpt - xc c)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      have hdiff_span : ((1 - t) • c + t • dpt) - z ∈ vectorSpan ℝ F := by
        have : ((1 - t) • c + t • dpt) - z = t • (dpt - c) - (z - c) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hdF hcF))
          (vsub_mem_vectorSpan ℝ hz.1 hcF)
      have hlin_c : ∀ (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin d)),
          f.linear (w - c) = f w - f c := fun f w => by
        have h1 := f.map_vadd c (w - c); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
      have hdiff_y : yc.linear (((1 - t) • c + t • dpt) - z) = 0 := by
        have : ((1 - t) • c + t • dpt) - z = t • (dpt - c) - (z - c) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, map_sub, map_smul, smul_eq_mul, hlin_c, hlin_c, ← hy_eq_cd, hzy]
        ring
      have hdiff_x : xc.linear (((1 - t) • c + t • dpt) - z) = 0 := by
        have : ((1 - t) • c + t • dpt) - z = t • (dpt - c) - (z - c) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, map_sub, map_smul, smul_eq_mul, hlin_c, hlin_c]
        dsimp [t]; rw [div_mul_cancel₀ _ (by linarith), sub_self]
      exact sub_eq_zero.mp (hL_inj _ hdiff_span hdiff_x hdiff_y)
    · have hGT_conv : Convex ℝ Gtop := by
        rw [isExposedFace_convexHull_filter (S := S) hGT_exp]; exact convex_convexHull ℝ _
      exact hGT_conv.segment_subset hcT hdT
  obtain ⟨u₃, v₃, _, hseg₃, _, _, ℓ₃₀, hℓ₃₀_bound, hℓ₃₀_lt⟩ := hedges Gtop hGT_exp hGT_dim
  have hℓ₃_ex : ∃ ℓ₃ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      (∀ z ∈ F, ℓ₃ c ≤ ℓ₃ z ∧ ℓ₃ z ≤ ℓ₃ dpt) ∧ ℓ₃ c < ℓ₃ dpt := by
    have hu₃_GT : u₃ ∈ segment ℝ c dpt := hGT_seg ▸ (hseg₃.symm ▸ left_mem_segment ℝ u₃ v₃)
    have hv₃_GT : v₃ ∈ segment ℝ c dpt := hGT_seg ▸ (hseg₃.symm ▸ right_mem_segment ℝ u₃ v₃)
    have hmin_cd : min (ℓ₃₀ c) (ℓ₃₀ dpt) ≤ ℓ₃₀ u₃ := by
      rcases hu₃_GT with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₃₀ u₃ = s * ℓ₃₀ c + t * ℓ₃₀ dpt := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (ℓ₃₀ c) (ℓ₃₀ dpt)) hs
      have h3 := mul_le_mul_of_nonneg_left (min_le_right (ℓ₃₀ c) (ℓ₃₀ dpt)) ht
      have h4 : s * min (ℓ₃₀ c) (ℓ₃₀ dpt) + t * min (ℓ₃₀ c) (ℓ₃₀ dpt) = min (ℓ₃₀ c) (ℓ₃₀ dpt) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hmax_cd : ℓ₃₀ v₃ ≤ max (ℓ₃₀ c) (ℓ₃₀ dpt) := by
      rcases hv₃_GT with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₃₀ v₃ = s * ℓ₃₀ c + t * ℓ₃₀ dpt := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (ℓ₃₀ c) (ℓ₃₀ dpt)) hs
      have h3 := mul_le_mul_of_nonneg_left (le_max_right (ℓ₃₀ c) (ℓ₃₀ dpt)) ht
      have h4 : s * max (ℓ₃₀ c) (ℓ₃₀ dpt) + t * max (ℓ₃₀ c) (ℓ₃₀ dpt) = max (ℓ₃₀ c) (ℓ₃₀ dpt) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hℓc := hℓ₃₀_bound c hcF
    have hℓd := hℓ₃₀_bound dpt hdF
    rcases le_total (ℓ₃₀ c) (ℓ₃₀ dpt) with hle | hle
    · have h1 : ℓ₃₀ c = ℓ₃₀ u₃ := le_antisymm (by rwa [min_eq_left hle] at hmin_cd) hℓc.1
      have h2 : ℓ₃₀ dpt = ℓ₃₀ v₃ := le_antisymm hℓd.2 (by rwa [max_eq_right hle] at hmax_cd)
      exact ⟨ℓ₃₀, fun z hz => by rw [h1, h2]; exact hℓ₃₀_bound z hz, by linarith⟩
    · have h1 : ℓ₃₀ dpt = ℓ₃₀ u₃ := le_antisymm (by rwa [min_eq_right hle] at hmin_cd) hℓd.1
      have h2 : ℓ₃₀ c = ℓ₃₀ v₃ := le_antisymm hℓc.2 (by rwa [max_eq_left hle] at hmax_cd)
      exact ⟨-ℓ₃₀, fun z hz => by
        have := hℓ₃₀_bound z hz; simp only [LinearMap.neg_apply]; constructor <;> linarith,
        by simp only [LinearMap.neg_apply]; linarith⟩
  obtain ⟨ℓ₃, hℓ₃_bound, hℓ₃_lt⟩ := hℓ₃_ex
  obtain ⟨γ, δ, hℓ₃_dec⟩ := hdecomp ℓ₃
  have hγ_pos : 0 < γ := by
    have h1 := hℓ₃_dec c hcF
    have h2 := hℓ₃_dec dpt hdF
    rw [← hy_eq_cd] at h2
    nlinarith
  have h1_c : γ * xc c + δ * ymax ≤ 0 := by
    have h1 := hℓ₃_dec c hcF
    linarith [(hℓ₃_bound a haF).1]
  have h2_d : γ ≤ γ * xc dpt + δ * ymax := by
    have h1 := hℓ₃_dec b hbF
    have h2 := hℓ₃_dec dpt hdF
    rw [hxb, hyb, mul_one, mul_zero, add_zero] at h1
    rw [← hy_eq_cd] at h2
    linarith [(hℓ₃_bound b hbF).2]
  have hxc0 : xc c = 0 := by
    have hcr := hx_range c hcF
    have hdr := hx_range dpt hdF
    nlinarith
  have hxd1 : xc dpt = 1 := by
    have hcr := hx_range c hcF
    have hdr := hx_range dpt hdF
    nlinarith
  have hd_eq : dpt = c + (b - a) := by
    have hspan : dpt - (c + (b - a)) ∈ vectorSpan ℝ F := by
      have : dpt - (c + (b - a)) = (dpt - a) - (c - a) - (b - a) := by abel
      rw [this]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (vsub_mem_vectorSpan ℝ hdF haF) (vsub_mem_vectorSpan ℝ hcF haF))
        (vsub_mem_vectorSpan ℝ hbF haF)
    have h1 : dpt - (c + (b - a)) = (dpt - a) - (c - a) - (b - a) := by abel
    have hdx : xc.linear (dpt - (c + (b - a))) = 0 := by
      rw [h1, map_sub, map_sub, hlin_val, hlin_val, hlin_val, hxd1, hxc0, hxb, hxa]; ring
    have hdy : yc.linear (dpt - (c + (b - a))) = 0 := by
      rw [h1, map_sub, map_sub, hlin_val, hlin_val, hlin_val, ← hy_eq_cd, hyb, hya]; ring
    exact sub_eq_zero.mp (hL_inj _ hspan hdx hdy)
  refine ⟨c, hcF, ?_, ?_⟩
  · intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    have := congrArg yc.linear hr
    rw [map_smul, smul_eq_mul, hlin_val, hlin_val, hyb, hya] at this
    linarith
  · ext z
    constructor
    · intro hz
      refine ⟨xc z, hx_range z hz, yc z / ymax,
        ⟨div_nonneg (hy_nn z hz) (le_of_lt hc_y), (div_le_one hc_y).mpr (hy_le_c z hz)⟩, ?_⟩
      have hspan : z - (a + xc z • (b - a) + (yc z / ymax) • (c - a)) ∈ vectorSpan ℝ F := by
        have h1 : z - (a + xc z • (b - a) + (yc z / ymax) • (c - a)) =
            (z - a) - xc z • (b - a) - (yc z / ymax) • (c - a) := by abel
        rw [h1]
        exact Submodule.sub_mem _
          (Submodule.sub_mem _ (vsub_mem_vectorSpan ℝ hz haF)
            (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hbF haF)))
          (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hcF haF))
      have h1 : z - (a + xc z • (b - a) + (yc z / ymax) • (c - a)) =
          (z - a) - xc z • (b - a) - (yc z / ymax) • (c - a) := by abel
      have hdx : xc.linear (z - (a + xc z • (b - a) + (yc z / ymax) • (c - a))) = 0 := by
        rw [h1, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hlin_val, hlin_val, hlin_val, hxa, hxb, hxc0]; ring
      have hdy : yc.linear (z - (a + xc z • (b - a) + (yc z / ymax) • (c - a))) = 0 := by
        rw [h1, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hlin_val, hlin_val, hlin_val, hya, hyb, sub_zero, sub_zero, sub_zero, mul_zero,
          sub_zero, div_mul_cancel₀ _ (ne_of_gt hc_y), sub_self]
      exact sub_eq_zero.mp (hL_inj _ hspan hdx hdy)
    · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
      have hbot : (1 - s) • a + s • b ∈ F :=
        (convex_convexHull ℝ _) haF hbF (by linarith) hs0 (by ring)
      have htop : (1 - s) • c + s • dpt ∈ F :=
        (convex_convexHull ℝ _) hcF hdF (by linarith) hs0 (by ring)
      have hconv := (convex_convexHull ℝ _) hbot htop (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      convert hconv using 1
      rw [hd_eq]; module

/-- **2D Parallelogram Lemma:** Any 2-dimensional `IsAntipodalEdgePolytope F` containing a
1-dimensional exposed face `segment ℝ a b` is a parallelogram with `segment ℝ a b` as one side. -/
private lemma polytope_2d_parallelogram
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsAntipodalEdgePolytope F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) = 2)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b)
    (he₀ : IsExposedFace F (segment ℝ a b)) :
    ∃ c ∈ F, c - a ∉ (ℝ ∙ (b - a) : Submodule ℝ _) ∧
      F = {z | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        z = a + s • (b - a) + t • (c - a)} := by
  rcases hF with ⟨⟨S, rfl⟩, hedges, hdoub⟩
  set F := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have haF : a ∈ F := he₀.1 (left_mem_segment ℝ a b)
  have hbF : b ∈ F := he₀.1 (right_mem_segment ℝ a b)
  -- Antipodal linear functional for the edge [a, b]
  have he₀_dim : Module.finrank ℝ (vectorSpan ℝ (segment ℝ a b)) = 1 := by
    have h1 : vectorSpan ℝ (segment ℝ a b) = ℝ ∙ (b - a) := by
      rw [vectorSpan_segment, vsub_eq_sub]
    rw [h1, finrank_span_singleton (sub_ne_zero.mpr hab.symm)]
  obtain ⟨u, v, huv_ne, hseg_uv, _, _, ℓ₀, hℓ₀_bound, hℓ₀_lt⟩ := hedges (segment ℝ a b) he₀ he₀_dim
  -- {u, v} = {a, b}, so get ℓ with ℓ a ≤ ℓ z ≤ ℓ b and ℓ a < ℓ b
  have huv_ab : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    have hu_seg : u ∈ segment ℝ a b := hseg_uv ▸ left_mem_segment ℝ u v
    have hv_seg : v ∈ segment ℝ a b := hseg_uv ▸ right_mem_segment ℝ u v
    have ha_seg : a ∈ segment ℝ u v := hseg_uv.symm ▸ left_mem_segment ℝ a b
    have hb_seg : b ∈ segment ℝ u v := hseg_uv.symm ▸ right_mem_segment ℝ a b
    -- Use ℓ₀: min on segment is ℓ₀ u, max is ℓ₀ v, and endpoints of segment attain them
    have hmin_ab : min (ℓ₀ a) (ℓ₀ b) ≤ ℓ₀ u := by
      rcases hu_seg with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₀ u = s * ℓ₀ a + t * ℓ₀ b := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 : s * min (ℓ₀ a) (ℓ₀ b) ≤ s * ℓ₀ a := mul_le_mul_of_nonneg_left (min_le_left _ _) hs
      have h3 : t * min (ℓ₀ a) (ℓ₀ b) ≤ t * ℓ₀ b := mul_le_mul_of_nonneg_left (min_le_right _ _) ht
      have h4 : s * min (ℓ₀ a) (ℓ₀ b) + t * min (ℓ₀ a) (ℓ₀ b) = min (ℓ₀ a) (ℓ₀ b) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hmax_ab : ℓ₀ v ≤ max (ℓ₀ a) (ℓ₀ b) := by
      rcases hv_seg with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₀ v = s * ℓ₀ a + t * ℓ₀ b := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 : s * ℓ₀ a ≤ s * max (ℓ₀ a) (ℓ₀ b) := mul_le_mul_of_nonneg_left (le_max_left _ _) hs
      have h3 : t * ℓ₀ b ≤ t * max (ℓ₀ a) (ℓ₀ b) := mul_le_mul_of_nonneg_left (le_max_right _ _) ht
      have h4 : s * max (ℓ₀ a) (ℓ₀ b) + t * max (ℓ₀ a) (ℓ₀ b) = max (ℓ₀ a) (ℓ₀ b) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hℓ_a := hℓ₀_bound a haF
    have hℓ_b := hℓ₀_bound b hbF
    rcases le_total (ℓ₀ a) (ℓ₀ b) with hle | hle
    · left
      have hℓa_u : ℓ₀ a = ℓ₀ u := le_antisymm (by rwa [min_eq_left hle] at hmin_ab) hℓ_a.1
      have hℓb_v : ℓ₀ b = ℓ₀ v := le_antisymm hℓ_b.2 (by rwa [max_eq_right hle] at hmax_ab)
      have ha_u : a = u := by
        rcases ha_seg with ⟨s, t, hs, ht, hst, hcomb⟩
        have h1 : ℓ₀ a = s * ℓ₀ u + t * ℓ₀ v := by
          rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ht0 : t = 0 := by
          by_contra htne
          have hpos : 0 < t * (ℓ₀ v - ℓ₀ u) := mul_pos (lt_of_le_of_ne ht (Ne.symm htne)) (sub_pos.mpr hℓ₀_lt)
          have hsum : s * ℓ₀ u + t * ℓ₀ u = ℓ₀ u := by rw [← add_mul, hst, one_mul]
          linarith
        have hs1 : s = 1 := by linarith
        rw [ht0, hs1, one_smul, zero_smul, add_zero] at hcomb; exact hcomb.symm
      have hb_v : b = v := by
        rcases hb_seg with ⟨s, t, hs, ht, hst, hcomb⟩
        have h1 : ℓ₀ b = s * ℓ₀ u + t * ℓ₀ v := by
          rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hs0 : s = 0 := by
          by_contra hsne
          have hpos : 0 < s * (ℓ₀ v - ℓ₀ u) := mul_pos (lt_of_le_of_ne hs (Ne.symm hsne)) (sub_pos.mpr hℓ₀_lt)
          have hsum : s * ℓ₀ v + t * ℓ₀ v = ℓ₀ v := by rw [← add_mul, hst, one_mul]
          linarith
        have ht1 : t = 1 := by linarith
        rw [hs0, ht1, one_smul, zero_smul, zero_add] at hcomb; exact hcomb.symm
      exact ⟨ha_u.symm, hb_v.symm⟩
    · right
      have hℓb_u : ℓ₀ b = ℓ₀ u := le_antisymm (by rwa [min_eq_right hle] at hmin_ab) hℓ_b.1
      have hℓa_v : ℓ₀ a = ℓ₀ v := le_antisymm hℓ_a.2 (by rwa [max_eq_left hle] at hmax_ab)
      have hb_u : b = u := by
        rcases hb_seg with ⟨s, t, hs, ht, hst, hcomb⟩
        have h1 : ℓ₀ b = s * ℓ₀ u + t * ℓ₀ v := by
          rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ht0 : t = 0 := by
          by_contra htne
          have hpos : 0 < t * (ℓ₀ v - ℓ₀ u) := mul_pos (lt_of_le_of_ne ht (Ne.symm htne)) (sub_pos.mpr hℓ₀_lt)
          have hsum : s * ℓ₀ u + t * ℓ₀ u = ℓ₀ u := by rw [← add_mul, hst, one_mul]
          linarith
        have hs1 : s = 1 := by linarith
        rw [ht0, hs1, one_smul, zero_smul, add_zero] at hcomb; exact hcomb.symm
      have ha_v : a = v := by
        rcases ha_seg with ⟨s, t, hs, ht, hst, hcomb⟩
        have h1 : ℓ₀ a = s * ℓ₀ u + t * ℓ₀ v := by
          rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hs0 : s = 0 := by
          by_contra hsne
          have hpos : 0 < s * (ℓ₀ v - ℓ₀ u) := mul_pos (lt_of_le_of_ne hs (Ne.symm hsne)) (sub_pos.mpr hℓ₀_lt)
          have hsum : s * ℓ₀ v + t * ℓ₀ v = ℓ₀ v := by rw [← add_mul, hst, one_mul]
          linarith
        have ht1 : t = 1 := by linarith
        rw [hs0, ht1, one_smul, zero_smul, zero_add] at hcomb; exact hcomb.symm
      exact ⟨hb_u.symm, ha_v.symm⟩
  obtain ⟨ℓ, hℓ_bound, hℓ_lt⟩ : ∃ ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      (∀ z ∈ F, ℓ a ≤ ℓ z ∧ ℓ z ≤ ℓ b) ∧ ℓ a < ℓ b := by
    rcases huv_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ℓ₀, hℓ₀_bound, hℓ₀_lt⟩
    · exact ⟨-ℓ₀, fun z hz => by
        have := hℓ₀_bound z hz; simp only [LinearMap.neg_apply]; constructor <;> linarith,
        by simp only [LinearMap.neg_apply]; linarith⟩
  -- Normalized x-coordinate: x(a) = 0, x(b) = 1, 0 ≤ x ≤ 1 on F
  let xc : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun z => (ℓ z - ℓ a) / (ℓ b - ℓ a)
      linear := ((ℓ b - ℓ a)⁻¹) • ℓ
      map_vadd' := fun z v => by
        simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul, map_add]
        have hne : ℓ b - ℓ a ≠ 0 := by linarith
        field_simp; ring }
  have hxa : xc a = 0 := by simp [xc]
  have hxb : xc b = 1 := by
    dsimp [xc]; exact div_self (by linarith)
  have hx_range : ∀ z ∈ F, 0 ≤ xc z ∧ xc z ≤ 1 := fun z hz => by
    have hb := hℓ_bound z hz
    dsimp [xc]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  -- Exposing y-coordinate: y ≥ 0 on F, {z ∈ F | y z = 0} = segment ℝ a b
  rcases he₀ with ⟨_, _, yc, hy_nn, hy_eq⟩
  have hya : yc a = 0 := (hy_eq ▸ left_mem_segment ℝ a b).2
  have hyb : yc b = 0 := (hy_eq ▸ right_mem_segment ℝ a b).2
  -- Show there exists s₀ ∈ S with yc s₀ > 0 (since dim F = 2 > 1 = dim (segment a b))
  let Spos : Finset (EuclideanSpace ℝ (Fin d)) := S.filter fun z => 0 < yc z
  have hSpos_ne : Spos.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsub : F ⊆ segment ℝ a b := by
      refine convexHull_min (fun z hz => ?_) (convex_segment a b)
      have hzF : z ∈ F := subset_convexHull ℝ _ hz
      have hy0 : yc z = 0 := by
        by_contra hne
        have hpos : 0 < yc z := lt_of_le_of_ne (hy_nn z hzF) (Ne.symm hne)
        have : z ∈ Spos := Finset.mem_filter.mpr ⟨hz, hpos⟩
        rw [h] at this; exact Finset.notMem_empty z this
      exact hy_eq.symm ▸ ⟨hzF, hy0⟩
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    omega
  have ⟨z₀, hz₀_mem⟩ := hSpos_ne
  have hz₀S : z₀ ∈ S := (Finset.mem_filter.mp hz₀_mem).1
  have hz₀F : z₀ ∈ F := subset_convexHull ℝ _ hz₀S
  have hz₀_y : 0 < yc z₀ := (Finset.mem_filter.mp hz₀_mem).2
  -- Coordinate map L(v) = (xc.linear v, yc.linear v) is injective on vectorSpan ℝ F!
  have hlin_val : ∀ (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (z : EuclideanSpace ℝ (Fin d)),
      f.linear (z - a) = f z - f a := fun f z => by
    have h1 := f.map_vadd a (z - a)
    simp only [vadd_eq_add, sub_add_cancel] at h1
    linarith
  have hL_inj : ∀ v ∈ vectorSpan ℝ F, xc.linear v = 0 → yc.linear v = 0 → v = 0 := by
    let L : vectorSpan ℝ F →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun v => (xc.linear v.1, yc.linear v.1)
        map_add' := fun u v => by ext <;> simp
        map_smul' := fun r v => by ext <;> simp }
    have hsurj : Function.Surjective L := by
      rintro ⟨rx, ry⟩
      have hba : b - a ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hbF haF
      have hz₀a : z₀ - a ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hz₀F haF
      let t := ry / yc z₀
      let s := rx - t * xc z₀
      refine ⟨s • ⟨b - a, hba⟩ + t • ⟨z₀ - a, hz₀a⟩, ?_⟩
      ext
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul,
          map_add, map_smul, smul_eq_mul, hlin_val, hxb, hxa, sub_zero]
        dsimp [s]; ring
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul,
          map_add, map_smul, smul_eq_mul, hlin_val, hyb, hya, sub_zero]
        dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hz₀_y)]
    have hker0 : LinearMap.ker L = ⊥ := by
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      have hran : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hran, finrank_top, Module.finrank_prod, Module.finrank_self, hdim] at hrk
      exact Submodule.finrank_eq_zero.mp (by omega)
    intro v hv hxv hyv
    have hmem : (⟨v, hv⟩ : vectorSpan ℝ F) ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; ext <;> simp [L, hxv, hyv]
    rw [hker0, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  -- Any linear functional m on E agrees with α * xc z + β * yc z + m a on F!
  have hdecomp : ∀ (m : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ),
      ∃ α β : ℝ, ∀ z ∈ F, m z - m a = α * xc z + β * yc z := by
    intro m
    let α := m (b - a)
    let β := (m (z₀ - a) - α * xc z₀) / yc z₀
    refine ⟨α, β, fun z hz => ?_⟩
    -- Compare z - a with (xc z) • (b - a) + (yc z / yc z₀) • (z₀ - a) - ...
    let u₀ : EuclideanSpace ℝ (Fin d) :=
      (xc z - (yc z / yc z₀) * xc z₀) • (b - a) + (yc z / yc z₀) • (z₀ - a)
    have hu₀_span : u₀ ∈ vectorSpan ℝ F :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hbF haF))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hz₀F haF))
    have hdiff_span : (z - a) - u₀ ∈ vectorSpan ℝ F :=
      Submodule.sub_mem _ (vsub_mem_vectorSpan ℝ hz haF) hu₀_span
    have hdiff_x : xc.linear ((z - a) - u₀) = 0 := by
      simp only [map_sub, u₀, map_add, map_smul, smul_eq_mul, hlin_val, hxa, hxb, sub_zero]
      ring
    have hdiff_y : yc.linear ((z - a) - u₀) = 0 := by
      simp only [map_sub, u₀, map_add, map_smul, smul_eq_mul, hlin_val, hya, hyb, sub_zero]
      rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hz₀_y), sub_self]
    have hza_eq : z - a = u₀ := sub_eq_zero.mp (hL_inj _ hdiff_span hdiff_x hdiff_y)
    have hmz : m z - m a = m (z - a) := (map_sub m z a).symm
    rw [hmz, hza_eq]
    simp only [u₀, map_add, map_smul, smul_eq_mul]
    dsimp [α, β]
    have hne : yc z₀ ≠ 0 := ne_of_gt hz₀_y
    field_simp; ring
  -- Left edge from a: minimize xc z / yc z on Spos, and among minimizers maximize yc z!
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := Spos.exists_min_image (fun z => xc z / yc z) hSpos_ne
  let rL : ℝ := xc c₀ / yc c₀
  let Sleft : Finset (EuclideanSpace ℝ (Fin d)) := Spos.filter fun z => xc z / yc z = rL
  have hSleft_ne : Sleft.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_mem, rfl⟩⟩
  obtain ⟨c, hc_mem, hc_max⟩ := Sleft.exists_max_image yc hSleft_ne
  have hc_pos_mem : c ∈ Spos := (Finset.mem_filter.mp hc_mem).1
  have hcS : c ∈ S := (Finset.mem_filter.mp hc_pos_mem).1
  have hcF : c ∈ F := subset_convexHull ℝ _ hcS
  have hc_y : 0 < yc c := (Finset.mem_filter.mp hc_pos_mem).2
  have hc_ratio : xc c / yc c = rL := (Finset.mem_filter.mp hc_mem).2
  have hleft_ineq_S : ∀ z ∈ S, xc c * yc z ≤ yc c * xc z := by
    intro z hz
    by_cases hyz : 0 < yc z
    · have hle : rL ≤ xc z / yc z := hc₀_min z (Finset.mem_filter.mpr ⟨hz, hyz⟩)
      rw [← hc_ratio, div_le_div_iff₀ hc_y hyz] at hle
      linarith
    · have hy0 : yc z = 0 := le_antisymm (not_lt.mp hyz) (hy_nn z (subset_convexHull ℝ _ hz))
      rw [hy0, mul_zero]
      exact mul_nonneg (le_of_lt hc_y) (hx_range z (subset_convexHull ℝ _ hz)).1
  -- Linear functional φL(z) = yc c * xc z - xc c * yc z exposes the left edge [a, c]!
  let φL : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun z => yc c * xc z - xc c * yc z
      linear := (yc c) • xc.linear - (xc c) • yc.linear
      map_vadd' := fun z v => by
        simp only [vadd_eq_add, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have h1 := xc.map_vadd z v
        have h2 := yc.map_vadd z v
        simp only [vadd_eq_add] at h1 h2
        rw [h1, h2]; ring }
  have hφL_nn : ∀ z ∈ F, 0 ≤ φL z := by
    intro z hz
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
    rw [affineMap_sum_eq t w pts hw1 φL]
    exact Finset.sum_nonneg fun i hi => by
      dsimp [φL]; linarith [hleft_ineq_S (pts i) (hpts i hi)] |> fun h => mul_nonneg (hw0 i hi) h
  let GLeft : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | φL z = 0}
  have haGL : a ∈ GLeft := ⟨haF, by simp [φL, hxa, hya]⟩
  have hcGL : c ∈ GLeft := ⟨hcF, by dsimp [φL]; ring⟩
  have hac_ne : a ≠ c := fun h => by rw [← h, hya] at hc_y; exact lt_irrefl 0 hc_y
  have hGL_exp : IsExposedFace F GLeft := ⟨fun _ h => h.1, ⟨a, haGL⟩, φL, hφL_nn, rfl⟩
  have hGL_eq : GLeft = convexHull ℝ ((S.filter fun z => z ∈ GLeft : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
    convert isExposedFace_convexHull_filter (S := S) hGL_exp
  have hGL_dim : Module.finrank ℝ (vectorSpan ℝ GLeft) = 1 := by
    have hge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ GLeft) := by
      have hle := Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hcGL haGL)))
      rwa [vsub_eq_sub, finrank_span_singleton (sub_ne_zero.mpr hac_ne.symm)] at hle
    have hlt2 : Module.finrank ℝ (vectorSpan ℝ GLeft) < 2 := by
      rw [← hdim]
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (vectorSpan_mono ℝ fun _ h => h.1) fun hEq => ?_
      have hba_in : b - a ∈ vectorSpan ℝ GLeft := by
        rw [hEq]; exact vsub_mem_vectorSpan ℝ hbF haF
      have hφL0 : ∀ v ∈ vectorSpan ℝ GLeft, φL.linear v = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        induction hv using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨p, hp, q, hq, rfl⟩
          have h1 := φL.map_vadd q (p - q)
          simp only [vadd_eq_add, sub_add_cancel] at h1
          have : φL.linear (p - q) = φL p - φL q := by linarith
          change φL.linear (p - q) = 0
          rw [this, hp.2, hq.2, sub_self]
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
      have h0 := hφL0 (b - a) hba_in
      have h1 := hlin_val φL b
      rw [h0] at h1
      dsimp [φL] at h1
      rw [hxb, hyb, hxa, hya] at h1
      linarith
    omega
  -- Show GLeft = segment ℝ a c
  have hGL_seg : GLeft = segment ℝ a c := by
    apply le_antisymm
    · intro z hz
      have hzy_le : yc z ≤ yc c := by
        rw [hGL_eq] at hz
        obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
        rw [affineMap_sum_eq t w pts hw1 yc]
        calc ∑ i ∈ t, w i * yc (pts i)
            ≤ ∑ i ∈ t, w i * yc c := Finset.sum_le_sum fun i hi => by
              apply mul_le_mul_of_nonneg_left _ (hw0 i hi)
              have hptGL : pts i ∈ GLeft := (Finset.mem_filter.mp (Finset.mem_coe.mp (hpts i hi))).2
              have hptS : pts i ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp (hpts i hi))).1
              by_cases hpos : 0 < yc (pts i)
              · have hφ0 : yc c * xc (pts i) - xc c * yc (pts i) = 0 := hptGL.2
                have hrat : xc (pts i) / yc (pts i) = rL := by
                  rw [← hc_ratio, div_eq_div_iff (ne_of_gt hpos) (ne_of_gt hc_y)]; linarith
                exact hc_max (pts i) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hptS, hpos⟩, hrat⟩)
              · linarith [hy_nn (pts i) hptGL.1]
          _ = yc c := by rw [← Finset.sum_mul, hw1, one_mul]
      set t : ℝ := yc z / yc c
      have ht0 : 0 ≤ t := div_nonneg (hy_nn z hz.1) (le_of_lt hc_y)
      have ht1 : t ≤ 1 := (div_le_one hc_y).mpr hzy_le
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      have hdiff_span : ((1 - t) • a + t • c) - z ∈ vectorSpan ℝ F := by
        have : ((1 - t) • a + t • c) - z = t • (c - a) - (z - a) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hcF haF))
          (vsub_mem_vectorSpan ℝ hz.1 haF)
      have hdiff_y : yc.linear (((1 - t) • a + t • c) - z) = 0 := by
        have : ((1 - t) • a + t • c) - z = t • (c - a) - (z - a) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, map_sub, map_smul, smul_eq_mul, hlin_val, hlin_val, hya, sub_zero, sub_zero]
        dsimp [t]; rw [div_mul_cancel₀ _ (ne_of_gt hc_y), sub_self]
      have hdiff_x : xc.linear (((1 - t) • a + t • c) - z) = 0 := by
        have : ((1 - t) • a + t • c) - z = t • (c - a) - (z - a) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, map_sub, map_smul, smul_eq_mul, hlin_val, hlin_val, hxa, sub_zero, sub_zero]
        have hφ0 : yc c * xc z - xc c * yc z = 0 := hz.2
        dsimp [t]
        have hne : yc c ≠ 0 := ne_of_gt hc_y
        field_simp; linarith
      exact sub_eq_zero.mp (hL_inj _ hdiff_span hdiff_x hdiff_y)
    · have hGL_conv : Convex ℝ GLeft := hGL_eq ▸ convex_convexHull ℝ _
      exact hGL_conv.segment_subset haGL hcGL
  -- Apply antipodality to left edge [a, c] ⇒ ∀ z ∈ F, yc z ≤ yc c!
  obtain ⟨u₁, v₁, _, hseg₁, _, _, ℓ₁₀, hℓ₁₀_bound, hℓ₁₀_lt⟩ := hedges GLeft hGL_exp hGL_dim
  have hℓ₁_ex : ∃ ℓ₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      (∀ z ∈ F, ℓ₁ a ≤ ℓ₁ z ∧ ℓ₁ z ≤ ℓ₁ c) ∧ ℓ₁ a < ℓ₁ c := by
    have hGL_a : a ∈ segment ℝ u₁ v₁ := hseg₁ ▸ haGL
    have hGL_c : c ∈ segment ℝ u₁ v₁ := hseg₁ ▸ hcGL
    have hu₁_GL : u₁ ∈ segment ℝ a c := hGL_seg ▸ (hseg₁.symm ▸ left_mem_segment ℝ u₁ v₁)
    have hv₁_GL : v₁ ∈ segment ℝ a c := hGL_seg ▸ (hseg₁.symm ▸ right_mem_segment ℝ u₁ v₁)
    have hmin_ac : min (ℓ₁₀ a) (ℓ₁₀ c) ≤ ℓ₁₀ u₁ := by
      rcases hu₁_GL with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₁₀ u₁ = s * ℓ₁₀ a + t * ℓ₁₀ c := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (ℓ₁₀ a) (ℓ₁₀ c)) hs
      have h3 := mul_le_mul_of_nonneg_left (min_le_right (ℓ₁₀ a) (ℓ₁₀ c)) ht
      have h4 : s * min (ℓ₁₀ a) (ℓ₁₀ c) + t * min (ℓ₁₀ a) (ℓ₁₀ c) = min (ℓ₁₀ a) (ℓ₁₀ c) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hmax_ac : ℓ₁₀ v₁ ≤ max (ℓ₁₀ a) (ℓ₁₀ c) := by
      rcases hv₁_GL with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₁₀ v₁ = s * ℓ₁₀ a + t * ℓ₁₀ c := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (ℓ₁₀ a) (ℓ₁₀ c)) hs
      have h3 := mul_le_mul_of_nonneg_left (le_max_right (ℓ₁₀ a) (ℓ₁₀ c)) ht
      have h4 : s * max (ℓ₁₀ a) (ℓ₁₀ c) + t * max (ℓ₁₀ a) (ℓ₁₀ c) = max (ℓ₁₀ a) (ℓ₁₀ c) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hℓa := hℓ₁₀_bound a haF
    have hℓc := hℓ₁₀_bound c hcF
    rcases le_total (ℓ₁₀ a) (ℓ₁₀ c) with hle | hle
    · have h1 : ℓ₁₀ a = ℓ₁₀ u₁ := le_antisymm (by rwa [min_eq_left hle] at hmin_ac) hℓa.1
      have h2 : ℓ₁₀ c = ℓ₁₀ v₁ := le_antisymm hℓc.2 (by rwa [max_eq_right hle] at hmax_ac)
      exact ⟨ℓ₁₀, fun z hz => by rw [h1, h2]; exact hℓ₁₀_bound z hz, by linarith⟩
    · have h1 : ℓ₁₀ c = ℓ₁₀ u₁ := le_antisymm (by rwa [min_eq_right hle] at hmin_ac) hℓc.1
      have h2 : ℓ₁₀ a = ℓ₁₀ v₁ := le_antisymm hℓa.2 (by rwa [max_eq_left hle] at hmax_ac)
      exact ⟨-ℓ₁₀, fun z hz => by
        have := hℓ₁₀_bound z hz; simp only [LinearMap.neg_apply]; constructor <;> linarith,
        by simp only [LinearMap.neg_apply]; linarith⟩
  obtain ⟨ℓ₁, hℓ₁_bound, hℓ₁_lt⟩ := hℓ₁_ex
  obtain ⟨α₁, β₁, hℓ₁_dec⟩ := hdecomp ℓ₁
  have hα₁_nn : 0 ≤ α₁ := by
    have h1 := hℓ₁_dec b hbF
    rw [hxb, hyb, mul_one, mul_zero, add_zero] at h1
    linarith [(hℓ₁_bound b hbF).1]
  have hpos₁ : 0 < α₁ * xc c + β₁ * yc c := by
    have h1 := hℓ₁_dec c hcF; linarith
  have hy_le_c : ∀ z ∈ F, yc z ≤ yc c := by
    intro z hz
    have hφL_z : xc c * yc z ≤ yc c * xc z := by
      have := hφL_nn z hz; dsimp [φL] at this; linarith
    have hℓz : α₁ * xc z + β₁ * yc z ≤ α₁ * xc c + β₁ * yc c := by
      rw [← hℓ₁_dec z hz, ← hℓ₁_dec c hcF]; linarith [(hℓ₁_bound z hz).2]
    nlinarith
  -- Right edge from b: minimize (1 - xc z) / yc z on Spos, maximize yc z among ties!
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := Spos.exists_min_image (fun z => (1 - xc z) / yc z) hSpos_ne
  let rR : ℝ := (1 - xc d₀) / yc d₀
  let Sright : Finset (EuclideanSpace ℝ (Fin d)) := Spos.filter fun z => (1 - xc z) / yc z = rR
  have hSright_ne : Sright.Nonempty := ⟨d₀, Finset.mem_filter.mpr ⟨hd₀_mem, rfl⟩⟩
  obtain ⟨dpt, hd_mem, hd_max⟩ := Sright.exists_max_image yc hSright_ne
  have hd_pos_mem : dpt ∈ Spos := (Finset.mem_filter.mp hd_mem).1
  have hdS : dpt ∈ S := (Finset.mem_filter.mp hd_pos_mem).1
  have hdF : dpt ∈ F := subset_convexHull ℝ _ hdS
  have hd_y : 0 < yc dpt := (Finset.mem_filter.mp hd_pos_mem).2
  have hd_ratio : (1 - xc dpt) / yc dpt = rR := (Finset.mem_filter.mp hd_mem).2
  have hright_ineq_S : ∀ z ∈ S, (1 - xc dpt) * yc z ≤ yc dpt * (1 - xc z) := by
    intro z hz
    by_cases hyz : 0 < yc z
    · have hle : rR ≤ (1 - xc z) / yc z := hd₀_min z (Finset.mem_filter.mpr ⟨hz, hyz⟩)
      rw [← hd_ratio, div_le_div_iff₀ hd_y hyz] at hle
      linarith
    · have hy0 : yc z = 0 := le_antisymm (not_lt.mp hyz) (hy_nn z (subset_convexHull ℝ _ hz))
      rw [hy0, mul_zero]
      exact mul_nonneg (le_of_lt hd_y) (by linarith [(hx_range z (subset_convexHull ℝ _ hz)).2])
  let φR : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun z => yc dpt * (1 - xc z) - (1 - xc dpt) * yc z
      linear := (-yc dpt) • xc.linear - (1 - xc dpt) • yc.linear
      map_vadd' := fun z v => by
        simp only [vadd_eq_add, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have h1 := xc.map_vadd z v
        have h2 := yc.map_vadd z v
        simp only [vadd_eq_add] at h1 h2
        rw [h1, h2]; ring }
  have hφR_nn : ∀ z ∈ F, 0 ≤ φR z := by
    intro z hz
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
    rw [affineMap_sum_eq t w pts hw1 φR]
    exact Finset.sum_nonneg fun i hi => by
      dsimp [φR]; linarith [hright_ineq_S (pts i) (hpts i hi)] |> fun h => mul_nonneg (hw0 i hi) h
  let GR : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | φR z = 0}
  have hbGR : b ∈ GR := ⟨hbF, by simp [φR, hxb, hyb]⟩
  have hdGR : dpt ∈ GR := ⟨hdF, by dsimp [φR]; ring⟩
  have hbd_ne : b ≠ dpt := fun h => by rw [← h, hyb] at hd_y; exact lt_irrefl 0 hd_y
  have hGR_exp : IsExposedFace F GR := ⟨fun _ h => h.1, ⟨b, hbGR⟩, φR, hφR_nn, rfl⟩
  have hGR_eq : GR = convexHull ℝ ((S.filter fun z => z ∈ GR : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
    convert isExposedFace_convexHull_filter (S := S) hGR_exp
  have hGR_dim : Module.finrank ℝ (vectorSpan ℝ GR) = 1 := by
    have hge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ GR) := by
      have hle := Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hdGR hbGR)))
      rwa [vsub_eq_sub, finrank_span_singleton (sub_ne_zero.mpr hbd_ne.symm)] at hle
    have hlt2 : Module.finrank ℝ (vectorSpan ℝ GR) < 2 := by
      rw [← hdim]
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (vectorSpan_mono ℝ fun _ h => h.1) fun hEq => ?_
      have hba_in : a - b ∈ vectorSpan ℝ GR := by
        rw [hEq]; exact vsub_mem_vectorSpan ℝ haF hbF
      have hφR0 : ∀ v ∈ vectorSpan ℝ GR, φR.linear v = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        induction hv using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨p, hp, q, hq, rfl⟩
          have h1 := φR.map_vadd q (p - q)
          simp only [vadd_eq_add, sub_add_cancel] at h1
          have : φR.linear (p - q) = φR p - φR q := by linarith
          change φR.linear (p - q) = 0
          rw [this, hp.2, hq.2, sub_self]
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
      have h0 := hφR0 (a - b) hba_in
      have h1 := φR.map_vadd b (a - b)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      rw [h0, zero_add] at h1
      dsimp [φR] at h1
      rw [hxa, hya, hxb, hyb] at h1
      linarith
    omega
  have hGR_seg : GR = segment ℝ b dpt := by
    apply le_antisymm
    · intro z hz
      have hzy_le : yc z ≤ yc dpt := by
        rw [hGR_eq] at hz
        obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := mem_convexHull_sum hz
        rw [affineMap_sum_eq t w pts hw1 yc]
        calc ∑ i ∈ t, w i * yc (pts i)
            ≤ ∑ i ∈ t, w i * yc dpt := Finset.sum_le_sum fun i hi => by
              apply mul_le_mul_of_nonneg_left _ (hw0 i hi)
              have hptGR : pts i ∈ GR := (Finset.mem_filter.mp (Finset.mem_coe.mp (hpts i hi))).2
              have hptS : pts i ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp (hpts i hi))).1
              by_cases hpos : 0 < yc (pts i)
              · have hφ0 : yc dpt * (1 - xc (pts i)) - (1 - xc dpt) * yc (pts i) = 0 := hptGR.2
                have hrat : (1 - xc (pts i)) / yc (pts i) = rR := by
                  rw [← hd_ratio, div_eq_div_iff (ne_of_gt hpos) (ne_of_gt hd_y)]; linarith
                exact hd_max (pts i) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hptS, hpos⟩, hrat⟩)
              · linarith [hy_nn (pts i) hptGR.1]
          _ = yc dpt := by rw [← Finset.sum_mul, hw1, one_mul]
      set t : ℝ := yc z / yc dpt
      have ht0 : 0 ≤ t := div_nonneg (hy_nn z hz.1) (le_of_lt hd_y)
      have ht1 : t ≤ 1 := (div_le_one hd_y).mpr hzy_le
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      have hdiff_span : ((1 - t) • b + t • dpt) - z ∈ vectorSpan ℝ F := by
        have : ((1 - t) • b + t • dpt) - z = t • (dpt - b) - (z - b) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hdF hbF))
          (vsub_mem_vectorSpan ℝ hz.1 hbF)
      have hlin_b : ∀ (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin d)),
          f.linear (w - b) = f w - f b := fun f w => by
        have h1 := f.map_vadd b (w - b); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
      have hdiff_y : yc.linear (((1 - t) • b + t • dpt) - z) = 0 := by
        have : ((1 - t) • b + t • dpt) - z = t • (dpt - b) - (z - b) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, map_sub, map_smul, smul_eq_mul, hlin_b, hlin_b, hyb, sub_zero, sub_zero]
        dsimp [t]; rw [div_mul_cancel₀ _ (ne_of_gt hd_y), sub_self]
      have hdiff_x : xc.linear (((1 - t) • b + t • dpt) - z) = 0 := by
        have : ((1 - t) • b + t • dpt) - z = t • (dpt - b) - (z - b) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, map_sub, map_smul, smul_eq_mul, hlin_b, hlin_b, hxb]
        have hφ0 : yc dpt * (1 - xc z) - (1 - xc dpt) * yc z = 0 := hz.2
        dsimp [t]
        have hne : yc dpt ≠ 0 := ne_of_gt hd_y
        field_simp; linarith
      exact sub_eq_zero.mp (hL_inj _ hdiff_span hdiff_x hdiff_y)
    · have hGR_conv : Convex ℝ GR := hGR_eq ▸ convex_convexHull ℝ _
      exact hGR_conv.segment_subset hbGR hdGR
  -- Apply antipodality to right edge [b, dpt] ⇒ ∀ z ∈ F, yc z ≤ yc dpt!
  obtain ⟨u₂, v₂, _, hseg₂, _, _, ℓ₂₀, hℓ₂₀_bound, hℓ₂₀_lt⟩ := hedges GR hGR_exp hGR_dim
  have hℓ₂_ex : ∃ ℓ₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      (∀ z ∈ F, ℓ₂ b ≤ ℓ₂ z ∧ ℓ₂ z ≤ ℓ₂ dpt) ∧ ℓ₂ b < ℓ₂ dpt := by
    have hu₂_GR : u₂ ∈ segment ℝ b dpt := hGR_seg ▸ (hseg₂.symm ▸ left_mem_segment ℝ u₂ v₂)
    have hv₂_GR : v₂ ∈ segment ℝ b dpt := hGR_seg ▸ (hseg₂.symm ▸ right_mem_segment ℝ u₂ v₂)
    have hmin_bd : min (ℓ₂₀ b) (ℓ₂₀ dpt) ≤ ℓ₂₀ u₂ := by
      rcases hu₂_GR with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₂₀ u₂ = s * ℓ₂₀ b + t * ℓ₂₀ dpt := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (ℓ₂₀ b) (ℓ₂₀ dpt)) hs
      have h3 := mul_le_mul_of_nonneg_left (min_le_right (ℓ₂₀ b) (ℓ₂₀ dpt)) ht
      have h4 : s * min (ℓ₂₀ b) (ℓ₂₀ dpt) + t * min (ℓ₂₀ b) (ℓ₂₀ dpt) = min (ℓ₂₀ b) (ℓ₂₀ dpt) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hmax_bd : ℓ₂₀ v₂ ≤ max (ℓ₂₀ b) (ℓ₂₀ dpt) := by
      rcases hv₂_GR with ⟨s, t, hs, ht, hst, hcomb⟩
      have h1 : ℓ₂₀ v₂ = s * ℓ₂₀ b + t * ℓ₂₀ dpt := by
        rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (ℓ₂₀ b) (ℓ₂₀ dpt)) hs
      have h3 := mul_le_mul_of_nonneg_left (le_max_right (ℓ₂₀ b) (ℓ₂₀ dpt)) ht
      have h4 : s * max (ℓ₂₀ b) (ℓ₂₀ dpt) + t * max (ℓ₂₀ b) (ℓ₂₀ dpt) = max (ℓ₂₀ b) (ℓ₂₀ dpt) := by
        rw [← add_mul, hst, one_mul]
      linarith
    have hℓb := hℓ₂₀_bound b hbF
    have hℓd := hℓ₂₀_bound dpt hdF
    rcases le_total (ℓ₂₀ b) (ℓ₂₀ dpt) with hle | hle
    · have h1 : ℓ₂₀ b = ℓ₂₀ u₂ := le_antisymm (by rwa [min_eq_left hle] at hmin_bd) hℓb.1
      have h2 : ℓ₂₀ dpt = ℓ₂₀ v₂ := le_antisymm hℓd.2 (by rwa [max_eq_right hle] at hmax_bd)
      exact ⟨ℓ₂₀, fun z hz => by rw [h1, h2]; exact hℓ₂₀_bound z hz, by linarith⟩
    · have h1 : ℓ₂₀ dpt = ℓ₂₀ u₂ := le_antisymm (by rwa [min_eq_right hle] at hmin_bd) hℓd.1
      have h2 : ℓ₂₀ b = ℓ₂₀ v₂ := le_antisymm hℓb.2 (by rwa [max_eq_left hle] at hmax_bd)
      exact ⟨-ℓ₂₀, fun z hz => by
        have := hℓ₂₀_bound z hz; simp only [LinearMap.neg_apply]; constructor <;> linarith,
        by simp only [LinearMap.neg_apply]; linarith⟩
  obtain ⟨ℓ₂, hℓ₂_bound, hℓ₂_lt⟩ := hℓ₂_ex
  obtain ⟨α₂, β₂, hℓ₂_dec⟩ := hdecomp ℓ₂
  have hα₂_np : α₂ ≤ 0 := by
    have h1 := hℓ₂_dec b hbF
    rw [hxb, hyb, mul_one, mul_zero, add_zero] at h1
    linarith [(hℓ₂_bound a haF).1]
  have hpos₂ : 0 < -α₂ * (1 - xc dpt) + β₂ * yc dpt := by
    have h1 := hℓ₂_dec b hbF
    have h2 := hℓ₂_dec dpt hdF
    rw [hxb, hyb, mul_one, mul_zero, add_zero] at h1
    linarith
  have hy_le_d : ∀ z ∈ F, yc z ≤ yc dpt := by
    intro z hz
    have hφR_z : (1 - xc dpt) * yc z ≤ yc dpt * (1 - xc z) := by
      have := hφR_nn z hz; dsimp [φR] at this; linarith
    have hℓz : -α₂ * (1 - xc z) + β₂ * yc z ≤ -α₂ * (1 - xc dpt) + β₂ * yc dpt := by
      have h1 := hℓ₂_dec z hz
      have h2 := hℓ₂_dec dpt hdF
      linarith [(hℓ₂_bound z hz).2]
    nlinarith
  -- Hence yc c = yc dpt = ymax!
  have hy_eq_cd : yc c = yc dpt := le_antisymm (hy_le_d c hcF) (hy_le_c dpt hdF)
  set ymax : ℝ := yc c
  have hxc_le_xd : xc c ≤ xc dpt := by
    have := hφL_nn dpt hdF; dsimp [φL] at this; rw [← hy_eq_cd] at this; nlinarith
  -- Rule out triangle (xc c = xc dpt) using doubling at barycenter (a + b + c)/3!
  have hxc_lt_xd : xc c < xc dpt := by
    apply lt_of_le_of_ne hxc_le_xd
    intro hxeq
    exact no_triangle_of_doubling (convex_convexHull ℝ _) haF hbF hcF xc yc hxa hya hxb hyb hc_y
      hy_nn
      (fun z hz => by have := hφL_nn z hz; dsimp [φL] at this; linarith)
      (fun z hz => by have := hφR_nn z hz; dsimp [φR] at this; rw [← hy_eq_cd, ← hxeq] at this; linarith)
      hL_inj hdoub
  exact polytope_2d_finish_parallelogram hdim hedges haF hbF hcF hdF xc yc hxa hya hxb hyb
    hx_range hy_nn hL_inj hdecomp hc_y hy_le_c hy_eq_cd hxc_lt_xd
    (fun z hz => by have := hφL_nn z hz; dsimp [φL] at this; linarith)
    (fun z hz => by have := hφR_nn z hz; dsimp [φR] at this; linarith)

/-- **Main Prism Induction (Section 4):** Every `k`-dimensional `IsAntipodalEdgePolytope F`
(`k ≥ 1`) is a `k`-dimensional parallelotope `{p₀ + ∑ i, c i • b i | c i ∈ [0, 1]}`. -/
private lemma parallelotope_of_antipodal_edges :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (F : Set (EuclideanSpace ℝ (Fin d))),
        IsAntipodalEdgePolytope F →
        Module.finrank ℝ (vectorSpan ℝ F) = k →
        ∃ (p₀ : EuclideanSpace ℝ (Fin d)) (b : Fin k → EuclideanSpace ℝ (Fin d)),
          LinearIndependent ℝ b ∧
          F = {x | ∃ c : Fin k → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧
            x = p₀ + ∑ i : Fin k, c i • b i} := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk F hF hdim
    rcases hF.1 with ⟨S, rfl⟩
    set F := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨u, v, huv, _, _, hseg⟩ := polytope_dim1_eq_segment hdim
      refine ⟨u, fun _ => v - u, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg i
        simp only [Fin.sum_univ_one] at hg
        have h0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr huv.symm)
        have : i = 0 := Subsingleton.elim i 0
        rw [this]; exact h0
      · dsimp only [F]; rw [hseg]
        ext x
        constructor
        · rintro ⟨s, t, hs, ht, hst, rfl⟩
          refine ⟨fun _ => t, fun _ => ⟨ht, by linarith⟩, ?_⟩
          simp only [Fin.sum_univ_one]
          have : s = 1 - t := by linarith
          rw [this]; module
        · rintro ⟨c, hc, rfl⟩
          refine ⟨1 - c 0, c 0, by linarith [(hc 0).2], (hc 0).1, by ring, ?_⟩
          simp only [Fin.sum_univ_one]; module
    · have hk2 : 2 ≤ k := by omega
      -- Pick any extreme point u₀ of F and a 1D exposed face e₀ = segment ℝ u₀ v₀ containing u₀
      have hFne : F.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        rw [h, vectorSpan_empty, finrank_bot] at hdim; omega
      have hExt_ne : (Set.extremePoints ℝ F).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have := convexHull_eq_convexHull_extremePoints S
        rw [h, convexHull_empty] at this
        exact hFne.ne_empty this
      obtain ⟨u₀, hu₀⟩ := hExt_ne
      obtain ⟨e₀, he₀_exp, he₀_dim, hu₀_e₀⟩ := exists_edge_at_vertex k hk S hdim u₀ hu₀
      obtain ⟨u, v, huv, he₀_seg, huF, hvF, ℓ, hℓ_bound, hℓ_lt⟩ := hF.2.1 e₀ he₀_exp he₀_dim
      let w : EuclideanSpace ℝ (Fin d) := v - u
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv.symm
      -- Normalize ℓ to f : E →ᵃ[ℝ] ℝ with f u = 0, f v = 1, 0 ≤ f ≤ 1 on F, f.linear w = 1
      let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        { toFun := fun z => (ℓ z - ℓ u) / (ℓ v - ℓ u)
          linear := ((ℓ v - ℓ u)⁻¹) • ℓ
          map_vadd' := fun z x => by
            simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul, map_add]
            have hne : ℓ v - ℓ u ≠ 0 := by linarith
            field_simp; ring }
      have hfu : f u = 0 := by simp [f]
      have hfv : f v = 1 := by dsimp [f]; exact div_self (by linarith)
      have hfw : f.linear w = 1 := by
        dsimp [f, w]
        rw [map_sub, inv_mul_cancel₀ (by linarith)]
      have hf_range : ∀ z ∈ F, 0 ≤ f z ∧ f z ≤ 1 := fun z hz => by
        have hb := hℓ_bound z hz; dsimp [f]
        exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      -- Linear projection π z = z - (f.linear z) • w onto ker f.linear (kernel = ℝ ∙ w)
      let π : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        LinearMap.id - (f.linear).smulRight w
      have hπ_apply : ∀ z, π z = z - (f.linear z) • w := fun _ => rfl
      have hπ_w : π w = 0 := by simp [π, hfw]
      have hπ_ker : ∀ z, π z = 0 ↔ z ∈ (ℝ ∙ w : Submodule ℝ _) := by
        intro z
        rw [Submodule.mem_span_singleton]
        constructor
        · intro h0; exact ⟨f.linear z, (sub_eq_zero.mp h0).symm⟩
        · rintro ⟨r, rfl⟩; rw [map_smul, hπ_w, smul_zero]
      have hf_π : ∀ z, f.linear (π z) = 0 := fun z => by
        rw [hπ_apply, map_sub, map_smul, smul_eq_mul, hfw, mul_one, sub_self]
      -- Projected polytope P = π '' F = convexHull ℝ (S.image π)
      let SP : Finset (EuclideanSpace ℝ (Fin d)) := S.image π
      let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (SP : Set _)
      have hP_eq : P = π '' F := by
        dsimp [P, SP]
        rw [Finset.coe_image]
        exact (LinearMap.image_convexHull π (S : Set _)).symm
      -- Show p₀ = π u is an exposed vertex of P with fiber F ∩ π⁻¹({p₀}) = segment ℝ u (u + w)
      let p₀ : EuclideanSpace ℝ (Fin d) := π u
      have hπu_eq_πv : π u = π v := by
        have : π (v - u) = 0 := hπ_w
        rw [map_sub] at this; exact (sub_eq_zero.mp this).symm
      rcases he₀_exp with ⟨_, _, φ₀, hφ₀_nn, hφ₀_eq⟩
      have hφ₀_w : φ₀.linear w = 0 := by
        have h1 := φ₀.map_vadd u (v - u)
        simp only [vadd_eq_add, sub_add_cancel] at h1
        have hu0 : φ₀ u = 0 := (hφ₀_eq ▸ (he₀_seg ▸ left_mem_segment ℝ u v)).2
        have hv0 : φ₀ v = 0 := (hφ₀_eq ▸ (he₀_seg ▸ right_mem_segment ℝ u v)).2
        change φ₀.linear (v - u) = 0
        linarith
      have hφ₀_π : ∀ z, φ₀ (π z) = φ₀ z := fun z => by
        have h1 := φ₀.map_vadd z (-(f.linear z • w))
        simp only [vadd_eq_add, map_neg, map_smul, smul_eq_mul, hφ₀_w, mul_zero,
          neg_zero, zero_add] at h1
        have h2 : π z = -(f.linear z • w) + z := by rw [hπ_apply]; abel
        rw [h2, h1]
      have hp₀_ext : p₀ ∈ Set.extremePoints ℝ P := by
        have hp₀P : p₀ ∈ P := hP_eq.symm ▸ ⟨u, huF, rfl⟩
        refine ⟨hp₀P, fun a ha b hb hopen => ?_⟩
        rcases hP_eq ▸ ha with ⟨a', ha'F, rfl⟩
        rcases hP_eq ▸ hb with ⟨b', hb'F, rfl⟩
        rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
        have hφ_comb : φ₀ (s • a' + t • b') = 0 := by
          rw [← hφ₀_π, map_add, map_smul, map_smul, hcomb, hφ₀_π]
          exact (hφ₀_eq ▸ (he₀_seg ▸ left_mem_segment ℝ u v)).2
        have hsum : s • a' + t • b' = ∑ i : Fin 2, (![s, t] i) • (![a', b'] i) := by
          simp [Fin.sum_univ_two]
        rw [hsum, affineMap_sum_eq _ _ _ (by simp [Fin.sum_univ_two, hst])] at hφ_comb
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hφ_comb
        have hφa' : φ₀ a' = 0 := by nlinarith [hφ₀_nn a' ha'F, hφ₀_nn b' hb'F]
        have ha'_e₀ : a' ∈ segment ℝ u v := he₀_seg ▸ (hφ₀_eq.symm ▸ ⟨ha'F, hφa'⟩)
        rcases ha'_e₀ with ⟨sa, ta, _, _, hsta, rfl⟩
        rw [map_add, map_smul, map_smul, ← hπu_eq_πv, ← add_smul, hsta, one_smul]
      -- Fiber property at a vertex p of P: ∃ a ∈ F, π a = p ∧ f a = 0 ∧ {z ∈ F | π z = p} = segment a (a + w)
      let HasFiber (p : EuclideanSpace ℝ (Fin d)) : Prop :=
        ∃ a ∈ F, π a = p ∧ f a = 0 ∧ {z ∈ F | π z = p} = segment ℝ a (a + w)
      have hfib_p₀ : HasFiber p₀ := by
        refine ⟨u, huF, rfl, hfu, ?_⟩
        have huv_w : u + w = v := by dsimp [w]; abel
        rw [huv_w, ← he₀_seg, hφ₀_eq]
        ext z
        constructor
        · rintro ⟨hzF, hπz⟩
          refine ⟨hzF, ?_⟩
          rw [← hφ₀_π z, hπz, hφ₀_π u]
          exact (hφ₀_eq ▸ (he₀_seg ▸ left_mem_segment ℝ u v)).2
        · rintro ⟨hzF, hφz⟩
          have hz_seg : z ∈ segment ℝ u v := he₀_seg ▸ (hφ₀_eq.symm ▸ ⟨hzF, hφz⟩)
          rcases hz_seg with ⟨s, t, _, _, hst, rfl⟩
          refine ⟨hzF, ?_⟩
          rw [map_add, map_smul, map_smul, ← hπu_eq_πv, ← add_smul, hst, one_smul]
      -- Propagation along any edge [p, q] of P using our 2D parallelogram lemma!
      have hfib_step : ∀ p q, HasFiber p →
          p ≠ q → p ∈ Set.extremePoints ℝ P → q ∈ Set.extremePoints ℝ P →
          IsExposedFace P (segment ℝ p q) → HasFiber q := by
        intro p q ⟨a, haF, hπa, hfa, hfib_p⟩ hpq hpExt hqExt hpq_exp
        rcases hpq_exp with ⟨_, _, ψ, hψ_nn, hψ_eq⟩
        let ψ' : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := ψ.comp π.toAffineMap
        let G : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | ψ' z = 0}
        have hψ'_nn : ∀ z ∈ F, 0 ≤ ψ' z := fun z hz => hψ_nn (π z) (hP_eq.symm ▸ ⟨z, hz, rfl⟩)
        have haG : a ∈ G := ⟨haF, by
          dsimp [ψ']; rw [hπa]; exact (hψ_eq ▸ left_mem_segment ℝ p q).2⟩
        have hawF : a + w ∈ F := (hfib_p.symm ▸ right_mem_segment ℝ a (a + w)).1
        have hawG : a + w ∈ G := ⟨hawF, by
          dsimp [ψ']; rw [map_add, hπa, hπ_w, add_zero]
          exact (hψ_eq ▸ left_mem_segment ℝ p q).2⟩
        have hqP : q ∈ π '' F := hP_eq ▸ hqExt.1
        obtain ⟨b₀, hb₀F, hπb₀⟩ := hqP
        have hb₀G : b₀ ∈ G := ⟨hb₀F, by
          dsimp [ψ']; rw [hπb₀]; exact (hψ_eq ▸ right_mem_segment ℝ p q).2⟩
        have hG_exp : IsExposedFace F G := ⟨fun _ h => h.1, ⟨a, haG⟩, ψ', hψ'_nn, rfl⟩
        have hG_anti : IsAntipodalEdgePolytope G := isAntipodalEdgePolytope_exposedFace hF hG_exp
        -- Show finrank (vectorSpan ℝ G) = 2
        have hG_dim : Module.finrank ℝ (vectorSpan ℝ G) = 2 := by
          have hw_in : w ∈ vectorSpan ℝ G := by
            have := vsub_mem_vectorSpan ℝ hawG haG
            simpa using this
          have hb₀a_in : b₀ - a ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hb₀G haG
          have hind : LinearIndependent ℝ ![w, b₀ - a] := by
            rw [Fintype.linearIndependent_iff]
            intro c hc i
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
            have hπc := congrArg π hc
            rw [map_add, map_smul, map_smul, hπ_w, smul_zero, zero_add, map_sub, hπb₀, hπa, map_zero] at hπc
            have hc1 : c 1 = 0 := (smul_eq_zero.mp hπc).resolve_right (sub_ne_zero.mpr hpq.symm)
            rw [hc1, zero_smul, add_zero] at hc
            have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hw_ne
            fin_cases i <;> assumption
          have hspan_eq : vectorSpan ℝ G = Submodule.span ℝ {w, b₀ - a} := by
            apply le_antisymm
            · rw [vectorSpan_def, Submodule.span_le]
              rintro x ⟨z₁, hz₁, z₂, hz₂, rfl⟩
              have hmem_z : ∀ z ∈ G, z - a ∈ Submodule.span ℝ ({w, b₀ - a} : Set _) := by
                intro z hz
                have hπz_seg : π z ∈ segment ℝ p q :=
                  hψ_eq.symm ▸ ⟨hP_eq.symm ▸ ⟨z, hz.1, rfl⟩, hz.2⟩
                rcases hπz_seg with ⟨s, t, _, _, hst, hcomb⟩
                have hπdiff : π ((z - a) - t • (b₀ - a)) = 0 := by
                  rw [map_sub, map_sub, map_smul, map_sub, hπa, hπb₀, ← hcomb]
                  have : s = 1 - t := by linarith
                  rw [this]; module
                obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((hπ_ker _).mp hπdiff)
                have hza : z - a = r • w + t • (b₀ - a) := by
                  have : (z - a) - t • (b₀ - a) = r • w := hr.symm
                  calc z - a = ((z - a) - t • (b₀ - a)) + t • (b₀ - a) := by abel
                    _ = r • w + t • (b₀ - a) := by rw [this]
                rw [hza]
                exact Submodule.add_mem _
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert w _)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem w rfl)))
              have h1 := hmem_z z₁ hz₁
              have h2 := hmem_z z₂ hz₂
              change z₁ - z₂ ∈ Submodule.span ℝ ({w, b₀ - a} : Set _)
              have : z₁ - z₂ = (z₁ - a) - (z₂ - a) := by abel
              rw [this]; exact Submodule.sub_mem _ h1 h2
            · rw [Submodule.span_le]
              intro x hx
              rcases Set.mem_insert_iff.mp hx with rfl | hx2
              · exact hw_in
              · rw [Set.mem_singleton_iff.mp hx2]; exact hb₀a_in
          rw [hspan_eq]
          have hrange : ({w, b₀ - a} : Set _) = Set.range ![w, b₀ - a] := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
              Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm),
              fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩
          rw [hrange, finrank_span_eq_card hind, Fintype.card_fin]
        -- Show segment ℝ a (a + w) is an exposed face of G
        obtain ⟨χp, hχp_nn, hχp_p, hχp_uniq⟩ := exists_exposing_point_functional hpExt
        let χp' : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := χp.comp π.toAffineMap
        have hfib_expG : IsExposedFace G (segment ℝ a (a + w)) := by
          refine ⟨fun z hz => ?_, ⟨a, left_mem_segment ℝ a (a + w)⟩, χp',
            fun z hz => hχp_nn (π z) (by change π z ∈ P; rw [hP_eq]; exact ⟨z, hz.1, rfl⟩), ?_⟩
          · have hzF : z ∈ F := (hfib_p.symm ▸ hz).1
            have hπz : π z = p := (hfib_p.symm ▸ hz).2
            exact ⟨hzF, by dsimp [ψ']; rw [hπz]; exact (hψ_eq ▸ left_mem_segment ℝ p q).2⟩
          · ext z
            constructor
            · intro hz
              have hzF : z ∈ F := (hfib_p.symm ▸ hz).1
              have hπz : π z = p := (hfib_p.symm ▸ hz).2
              exact ⟨⟨hzF, by dsimp [ψ']; rw [hπz]; exact (hψ_eq ▸ left_mem_segment ℝ p q).2⟩,
                by dsimp [χp']; rw [hπz, hχp_p]⟩
            · rintro ⟨hzG, hχ0⟩
              have hπz : π z = p :=
                hχp_uniq (π z) (by change π z ∈ P; rw [hP_eq]; exact ⟨z, hzG.1, rfl⟩) hχ0
              exact hfib_p ▸ ⟨hzG.1, hπz⟩
        -- Apply 2D parallelogram lemma to (G, segment a (a + w))!
        have ha_ne_aw : a ≠ a + w := fun h => hw_ne (by
          have : a + w - a = 0 := by rw [← h, sub_self]
          simpa using this)
        obtain ⟨c, hcG, hc_ind, hG_para⟩ :=
          polytope_2d_parallelogram hG_anti hG_dim ha_ne_aw hfib_expG
        have ha_sub : (a + w) - a = w := by abel
        rw [ha_sub] at hG_para hc_ind
        -- Show π c = q!
        have hπc_eq_q : π c = q := by
          have hπc_seg : π c ∈ segment ℝ p q :=
            hψ_eq.symm ▸ ⟨by rw [hP_eq]; exact ⟨c, hcG.1, rfl⟩, hcG.2⟩
          have hb₀_para : b₀ ∈ {z | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
              z = a + s • w + t • (c - a)} := by rw [← hG_para]; exact hb₀G
          rcases hb₀_para with ⟨s, _, t, ⟨ht0, ht1⟩, hb₀_eq⟩
          have hq_eq : q = p + t • (π c - p) := by
            have := congrArg π hb₀_eq
            rw [hπb₀, map_add, map_add, map_smul, map_smul, hπ_w, map_sub, hπa, smul_zero, add_zero] at this
            exact this
          rcases hπc_seg with ⟨sc, tc, hsc0, htc0, hstc, hcomb⟩
          have hπc_sub : π c - p = tc • (q - p) := by
            have : sc = 1 - tc := by linarith
            rw [← hcomb, this]; module
          have hqp : q - p = (t * tc) • (q - p) := by
            calc q - p = t • (π c - p) := by rw [hq_eq]; abel
              _ = (t * tc) • (q - p) := by rw [hπc_sub, smul_smul]
          have httc : t * tc = 1 := by
            have : (1 - t * tc) • (q - p) = 0 := by
              rw [sub_smul, one_smul, ← hqp, sub_self]
            have h1 := (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hpq.symm)
            linarith
          have htc1 : tc = 1 := by nlinarith
          have hsc0' : sc = 0 := by linarith
          rw [← hcomb, hsc0', htc1, zero_smul, one_smul, zero_add]
        -- Show f c = 0 (since c, c + w ∈ G ⊆ F and f (c + w) = f c + 1)
        have hcwG : c + w ∈ G := by
          rw [hG_para]
          refine ⟨1, ⟨by norm_num, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
          simp only [one_smul]; abel
        have hfc0 : f c = 0 := by
          have hfc_r := hf_range c hcG.1
          have hfcw_r := hf_range (c + w) hcwG.1
          have hfcw : f (c + w) = f c + 1 := by
            have := f.map_vadd c w
            simp only [vadd_eq_add, hfw] at this
            rw [add_comm] at this; linarith
          linarith
        refine ⟨c, hcG.1, hπc_eq_q, hfc0, ?_⟩
        ext z
        constructor
        · rintro ⟨hzF, hπz⟩
          have hzG : z ∈ G := ⟨hzF, by
            dsimp [ψ']; rw [hπz]; exact (hψ_eq ▸ right_mem_segment ℝ p q).2⟩
          rw [hG_para] at hzG
          rcases hzG with ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
          have ht1' : t = 1 := by
            have h1 : q = p + t • (q - p) := by
              have hπz' : π (a + s • w + t • (c - a)) = q := hπz
              rw [map_add, map_add, map_smul, map_smul, hπ_w, map_sub, hπa, hπc_eq_q,
                smul_zero, add_zero] at hπz'
              exact hπz'.symm
            have h2 : (1 - t) • (q - p) = 0 := by
              rw [sub_smul, one_smul]; calc q - p - t • (q - p) = q - (p + t • (q - p)) := by abel
                _ = 0 := by rw [← h1, sub_self]
            have := (smul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hpq.symm)
            linarith
          rw [ht1', one_smul]
          refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
          module
        · rintro ⟨s, t, hs, ht, hst, rfl⟩
          have hzF : s • c + t • (c + w) ∈ F :=
            (convex_convexHull ℝ _) hcG.1 hcwG.1 hs ht hst
          refine ⟨hzF, ?_⟩
          rw [map_add, map_smul, map_smul, map_add, hπc_eq_q, hπ_w, add_zero, ← add_smul,
            hst, one_smul]
      -- By edge-graph connectivity of P, EVERY vertex q ∈ extremePoints ℝ P has HasFiber q!
      have hfib_all : ∀ q ∈ Set.extremePoints ℝ P, HasFiber q := by
        intro q hq
        have hconn := edge_graph_connected p₀ q hp₀_ext hq
        clear hq
        induction hconn with
        | refl => exact hfib_p₀
        | tail _ hstep ihp => exact hfib_step _ _ ihp hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2
      -- Base face F₀ = {z ∈ F | f z = 0}
      let F₀ : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ F | f z = 0}
      have hF₀_exp : IsExposedFace F F₀ :=
        ⟨fun _ h => h.1, ⟨u, huF, hfu⟩, f, fun z hz => (hf_range z hz).1, rfl⟩
      have hF₀_anti : IsAntipodalEdgePolytope F₀ := isAntipodalEdgePolytope_exposedFace hF hF₀_exp
      -- Show F = {z₀ + t • w | z₀ ∈ F₀ ∧ t ∈ [0, 1]}!
      have hF_prism : F = {z | ∃ z₀ ∈ F₀, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = z₀ + t • w} := by
        -- First show: for every p ∈ P, ∃ z₀ ∈ F₀, π z₀ = p ∧ z₀ + w ∈ F
        have hlift : ∀ p ∈ P, ∃ z₀ ∈ F₀, π z₀ = p ∧ z₀ + w ∈ F := by
          intro p hp
          have hp' : p ∈ convexHull ℝ (Set.extremePoints ℝ P) := by
            rw [← convexHull_eq_convexHull_extremePoints SP]; exact hp
          obtain ⟨ι, t, wt, pts, hwt0, hwt1, hpts, rfl⟩ := mem_convexHull_sum hp'
          choose a haF hπa hfa hfib using fun i (hi : i ∈ t) => hfib_all (pts i) (hpts i hi)
          let z₀ : EuclideanSpace ℝ (Fin d) :=
            ∑ i ∈ t, wt i • (if h : i ∈ t then a i h else 0)
          have hz₀F : z₀ ∈ F :=
            (convex_convexHull ℝ _).sum_mem hwt0 hwt1 fun i hi => by simp only [hi, ↓reduceDIte]; exact haF i hi
          have hfz₀ : f z₀ = 0 := by
            rw [affineMap_sum_eq t wt _ hwt1 f]
            exact Finset.sum_eq_zero fun i hi => by simp only [hi, ↓reduceDIte, hfa i hi, mul_zero]
          have hπz₀ : π z₀ = ∑ i ∈ t, wt i • pts i := by
            simp only [z₀, map_sum, map_smul]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceDIte, hπa i hi]
          have hz₀wF : z₀ + w ∈ F := by
            have heq : z₀ + w = ∑ i ∈ t, wt i • ((if h : i ∈ t then a i h else 0) + w) := by
              simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hwt1, one_smul]; rfl
            rw [heq]
            refine (convex_convexHull ℝ _).sum_mem hwt0 hwt1 fun i hi => ?_
            simp only [hi, ↓reduceDIte]
            have hmem_fib : a i hi + w ∈ {z ∈ F | π z = pts i} := by
              rw [hfib i hi]; exact right_mem_segment ℝ (a i hi) (a i hi + w)
            exact hmem_fib.1
          exact ⟨z₀, ⟨hz₀F, hfz₀⟩, hπz₀, hz₀wF⟩
        ext z
        constructor
        · intro hz
          obtain ⟨z₀, hz₀F₀, hπz₀, _⟩ := hlift (π z) (hP_eq.symm ▸ ⟨z, hz, rfl⟩)
          have hker : π (z - z₀) = 0 := by rw [map_sub, hπz₀, sub_self]
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((hπ_ker _).mp hker)
          have hz_eq : z = z₀ + t • w := by
            calc z = z₀ + (z - z₀) := by abel
              _ = z₀ + t • w := by rw [← ht]
          have hft : f z = t := by
            rw [hz_eq]
            have := f.map_vadd z₀ (t • w)
            simp only [vadd_eq_add, map_smul, smul_eq_mul, hfw, mul_one, hz₀F₀.2, add_zero] at this
            rw [add_comm]; exact this
          exact ⟨z₀, hz₀F₀, t, hft ▸ hf_range z hz, hz_eq⟩
        · rintro ⟨z₀, hz₀F₀, t, ⟨ht0, ht1⟩, rfl⟩
          obtain ⟨z₁, hz₁F₀, hπz₁, hz₁wF⟩ := hlift (π z₀) (hP_eq.symm ▸ ⟨z₀, hz₀F₀.1, rfl⟩)
          have hz_eq : z₀ = z₁ := by
            have hker : π (z₀ - z₁) = 0 := by rw [map_sub, hπz₁, sub_self]
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((hπ_ker _).mp hker)
            have h1 := f.map_vadd z₁ (z₀ - z₁)
            simp only [vadd_eq_add, sub_add_cancel, hz₀F₀.2, hz₁F₀.2] at h1
            have hr0 : r = 0 := by
              rw [← hr, map_smul, smul_eq_mul, hfw, mul_one] at h1; linarith
            rw [hr0, zero_smul] at hr; exact sub_eq_zero.mp hr.symm
          rw [hz_eq]
          have hconv := (convex_convexHull ℝ _) hz₁F₀.1 hz₁wF (by linarith : 0 ≤ 1 - t) ht0 (by ring)
          convert hconv using 1; module
      -- Show w ∉ vectorSpan ℝ F₀ and finrank (vectorSpan ℝ F₀) = k - 1
      have hw_not_F₀ : w ∉ vectorSpan ℝ F₀ := by
        have hzero : ∀ x ∈ vectorSpan ℝ F₀, f.linear x = 0 := by
          intro x hx
          rw [vectorSpan_def] at hx
          induction hx using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨a, ha, b, hb, rfl⟩
            have h1 := f.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h1
            change f.linear (a - b) = 0; linarith [ha.2, hb.2]
          | zero => simp
          | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
          | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
        intro hw_in
        have := hzero w hw_in; linarith
      have hspan_F : vectorSpan ℝ F = vectorSpan ℝ F₀ ⊔ (ℝ ∙ w) := by
        apply le_antisymm
        · rw [vectorSpan_def, Submodule.span_le]
          rintro x ⟨z₁, hz₁, z₂, hz₂, rfl⟩
          rcases hF_prism ▸ hz₁ with ⟨a₁, ha₁, t₁, _, rfl⟩
          rcases hF_prism ▸ hz₂ with ⟨a₂, ha₂, t₂, _, rfl⟩
          change (a₁ + t₁ • w) - (a₂ + t₂ • w) ∈ vectorSpan ℝ F₀ ⊔ (ℝ ∙ w)
          have : (a₁ + t₁ • w) - (a₂ + t₂ • w) = (a₁ - a₂) + (t₁ - t₂) • w := by
            rw [sub_smul]; abel
          rw [this]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha₁ ha₂))
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
        · refine sup_le (vectorSpan_mono ℝ hF₀_exp.1) ?_
          exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hvF huF))
      have hdisj_F₀ : Disjoint (vectorSpan ℝ F₀) (ℝ ∙ w) := by
        rw [Submodule.disjoint_def]
        intro x hx1 hx2
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx2
        by_cases hr : r = 0
        · simp [hr]
        · exfalso
          exact hw_not_F₀ (by
            have := Submodule.smul_mem (vectorSpan ℝ F₀) r⁻¹ hx1
            rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this)
      have hF₀_dim : Module.finrank ℝ (vectorSpan ℝ F₀) = k - 1 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F₀) (ℝ ∙ w)
        rw [← hspan_F, hdim, hdisj_F₀.eq_bot, finrank_bot, add_zero,
          finrank_span_singleton hw_ne] at hadd
        omega
      -- Apply induction hypothesis to F₀ (dimension k - 1 ≥ 1)!
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm_eq] at hF₀_dim
      obtain ⟨q₀, b', hb'_ind, hF₀_eq⟩ := ih m (by omega) (by omega) F₀ hF₀_anti hF₀_dim
      let b : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc b' w
      have hb'_mem : ∀ j : Fin m, b' j ∈ vectorSpan ℝ F₀ := by
        intro j
        have h0 : q₀ ∈ F₀ := by
          rw [hF₀_eq]; refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩; simp
        have h1 : q₀ + b' j ∈ F₀ := by
          rw [hF₀_eq]
          refine ⟨Pi.single j 1, fun i => ?_, ?_⟩
          · by_cases hi : i = j <;> simp [Pi.single_apply, hi]
          · simp [Pi.single_apply]
        have := vsub_mem_vectorSpan ℝ h1 h0
        simpa using this
      have hb_ind : LinearIndependent ℝ b := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        rw [Fin.sum_univ_castSucc] at hc
        simp only [b, Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hmem_F₀ : ∑ j : Fin m, c j.castSucc • b' j ∈ vectorSpan ℝ F₀ :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb'_mem j)
        have hmem_w : c (Fin.last m) • w ∈ vectorSpan ℝ F₀ := by
          have : c (Fin.last m) • w = -(∑ j : Fin m, c j.castSucc • b' j) :=
            eq_neg_of_add_eq_zero_right hc
          rw [this]; exact Submodule.neg_mem _ hmem_F₀
        have hclast : c (Fin.last m) = 0 := by
          by_contra hne
          have := Submodule.smul_mem (vectorSpan ℝ F₀) (c (Fin.last m))⁻¹ hmem_w
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
          exact hw_not_F₀ this
        rw [hclast, zero_smul, add_zero] at hc
        have hrest := Fintype.linearIndependent_iff.mp hb'_ind (fun j : Fin m => c j.castSucc) hc
        refine Fin.lastCases ?_ ?_ i
        · exact hclast
        · exact hrest
      refine ⟨q₀, b, hb_ind, ?_⟩
      rw [hF_prism]
      ext z
      constructor
      · rintro ⟨z₀, hz₀, t, ht, rfl⟩
        rw [hF₀_eq] at hz₀
        rcases hz₀ with ⟨c', hc', rfl⟩
        refine ⟨Fin.snoc c' t, fun i => Fin.lastCases (by simpa using ht) (fun j => by simpa using hc' j) i, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [b, Fin.snoc_castSucc, Fin.snoc_last, add_assoc]
      · rintro ⟨c, hc, rfl⟩
        refine ⟨q₀ + ∑ j : Fin m, c j.castSucc • b' j, ?_,
          c (Fin.last m), hc (Fin.last m), ?_⟩
        · rw [hF₀_eq]
          exact ⟨fun j => c j.castSucc, fun j => hc j.castSucc, rfl⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [b, Fin.snoc_castSucc, Fin.snoc_last, add_assoc]

/-- General rigidity engine (Section 4): shared by Theorem 1.1 and Theorem 1.5. -/
theorem rigidity_of_exclusivity_bound
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hbound : (minLights K (hullVertices X) : ℝ) ≤ volumeRatio K (hullVertices X))
    (hgain : ∀ u ∈ hullVertices X, ∀ v ∈ hullVertices X, Compatible K u v →
      (minLights K (hullVertices X) : ℝ) +
        (volume (exclusivitySet K (hullVertices X) u v)).toReal / (2 * (volume K).toReal) ≤
        volumeRatio K (hullVertices X)) :
    minLights K X ≤ 2 ^ d ∧
      (minLights K X = 2 ^ d ↔
        IsParallelotope K ∧ Set.extremePoints ℝ K ⊆ (X : Set _)) := by
  have hXK : (X : Set _) ⊆ K := fun x hx => hK.frontier_subset (hX hx)
  set P : Finset (EuclideanSpace ℝ (Fin d)) := hullVertices X
  have hPsub : P ⊆ X := Finset.filter_subset _ _
  have hPK : (P : Set _) ⊆ K := fun x hx => hXK (hPsub hx)
  have hm_eq : minLights K X = minLights K P := minLights_eq_hullVertices hK hXK
  have hle_R : (minLights K X : ℝ) ≤ (2 : ℝ) ^ d := by
    rw [hm_eq]
    exact hbound.trans (volumeRatio_le_two_pow hK hPK)
  have hle_N : minLights K X ≤ 2 ^ d := by exact_mod_cast hle_R
  refine ⟨hle_N, ?_⟩
  constructor
  · -- (→) minLights K X = 2^d implies IsParallelotope K ∧ extremePoints ℝ K ⊆ X
    intro hEq
    have hmP : minLights K P = 2 ^ d := hm_eq ▸ hEq
    have hVP_eq : volumeRatio K P = (2 : ℝ) ^ d := by
      apply le_antisymm (volumeRatio_le_two_pow hK hPK)
      have hcast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
      rw [← hcast, ← hmP]; exact hbound
    -- Step 1: translateUnion K P = (2 : ℝ) • K
    have hsub2 : translateUnion K P ⊆ (2 : ℝ) • K := by
      rintro y ⟨_, ⟨x, rfl⟩, ⟨_, ⟨hxP, rfl⟩, ⟨p, hpK, rfl⟩⟩⟩
      have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x ∈ K :=
        hK.1 hpK (hPK hxP) (by norm_num) (by norm_num) (by norm_num)
      exact ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • x, hmid, by module⟩
    have hvol2 : volume ((2 : ℝ) • K) = ENNReal.ofReal ((2 : ℝ) ^ d) * volume K := by
      rw [Measure.addHaar_smul volume 2 K]
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
      rw [hdim, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
    have hvol_eq : volume (translateUnion K P) = volume ((2 : ℝ) • K) := by
      have hfin2 : volume ((2 : ℝ) • K) ≠ ⊤ := by
        rw [hvol2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.volume_ne_top
      have hfinP : volume (translateUnion K P) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hsub2) (lt_top_iff_ne_top.mpr hfin2))
      rw [← ENNReal.toReal_eq_toReal_iff' hfinP hfin2, hvol2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      unfold volumeRatio at hVP_eq
      exact (div_eq_iff (ne_of_gt hK.volume_toReal_pos)).mp hVP_eq
    have hKP_eq : translateUnion K P = (2 : ℝ) • K := by
      apply le_antisymm hsub2
      intro y hy2
      by_contra hnotP
      have hclP : IsClosed (translateUnion K P) :=
        P.finite_toSet.isClosed_biUnion fun x _ => (Homeomorph.addRight x).isClosedMap _ hK.isClosed
      have hopen_c : IsOpen (translateUnion K P)ᶜ := hclP.isOpen_compl
      have hcl_int2 : closure (interior ((2 : ℝ) • K)) = (2 : ℝ) • K := by
        let hsmul : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
          Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num : (2 : ℝ) ≠ 0)
        have hhom : hsmul '' interior K = interior ((2 : ℝ) • K) := by
          rw [Homeomorph.image_interior hsmul]; rfl
        have hcl_img : hsmul '' closure (interior K) = closure (hsmul '' interior K) :=
          Homeomorph.image_closure hsmul _
        rw [← hhom, ← hcl_img, hK.closure_interior_eq]; rfl
      have hne_open : ((translateUnion K P)ᶜ ∩ interior ((2 : ℝ) • K)).Nonempty := by
        have hy_cl : y ∈ closure (interior ((2 : ℝ) • K)) := hcl_int2.symm ▸ hy2
        exact mem_closure_iff.mp hy_cl _ hopen_c hnotP
      have hpos : 0 < volume ((translateUnion K P)ᶜ ∩ interior ((2 : ℝ) • K)) :=
        (hopen_c.inter isOpen_interior).measure_pos volume hne_open
      have hsub_diff : (translateUnion K P)ᶜ ∩ interior ((2 : ℝ) • K) ⊆
          (2 : ℝ) • K \ translateUnion K P := fun z hz => ⟨interior_subset hz.2, hz.1⟩
      have hfinP : volume (translateUnion K P) ≠ ⊤ := by
        rw [hvol_eq, hvol2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.volume_ne_top
      have hzero : volume ((2 : ℝ) • K \ translateUnion K P) = 0 := by
        rw [measure_sdiff hsub2 hclP.measurableSet.nullMeasurableSet hfinP, hvol_eq, tsub_self]
      have : 0 < volume ((2 : ℝ) • K \ translateUnion K P) := lt_of_lt_of_le hpos (measure_mono hsub_diff)
      rw [hzero] at this; exact lt_irrefl 0 this
    -- Every extreme point of K lies in P, so K = conv P and extremePoints K = P!
    have hext_sub_P : Set.extremePoints ℝ K ⊆ (P : Set _) := by
      intro x hx
      have h2x : (2 : ℝ) • x ∈ translateUnion K P := hKP_eq.symm ▸ ⟨x, hx.1, rfl⟩
      rcases Set.mem_iUnion₂.mp h2x with ⟨p, hpP, k, hkK, hkp⟩
      have hopen : x ∈ openSegment ℝ k p := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        have h1 : (2 : ℝ) • ((1 / 2 : ℝ) • k + (1 / 2 : ℝ) • p) = (2 : ℝ) • x := by
          rw [smul_add, smul_smul, smul_smul]; norm_num; exact hkp
        exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h1
      have hpx : p = x := hx.2 (hPK hpP) hkK (openSegment_symm ℝ k p ▸ hopen)
      exact hpx ▸ hpP
    have hK_eq_convP : K = convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) := by
      have h1 : closure (convexHull ℝ (Set.extremePoints ℝ K)) = K :=
        closure_convexHull_extremePoints hK.2.1 hK.1
      apply le_antisymm
      · rw [← h1]
        have hcl : IsClosed (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) :=
          (P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
        exact hcl.closure_subset_iff.mpr (convexHull_mono hext_sub_P)
      · exact convexHull_min hPK hK.1
    have hP_eq_ext : (P : Set _) = Set.extremePoints ℝ K := by
      apply le_antisymm _ hext_sub_P
      intro p hpP
      have hp_extX : p ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set _)) := coe_hullVertices X ▸ hpP
      have hconvX_eq : convexHull ℝ (X : Set _) = K :=
        le_antisymm (convexHull_min hXK hK.1) (hK_eq_convP ▸ convexHull_mono (by exact_mod_cast hPsub))
      exact hconvX_eq ▸ hp_extX
    -- Step 2: Every 1-dimensional exposed face of K has antipodal endpoints!
    have hanti_edges : ∀ G, IsExposedFace K G → Module.finrank ℝ (vectorSpan ℝ G) = 1 →
        ∃ u v, u ≠ v ∧ G = segment ℝ u v ∧ Antipodal K u v := by
      intro G hG hGdim
      have hG_eq : G = convexHull ℝ ((P.filter fun z => z ∈ G : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
        have hG' : IsExposedFace (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) G := hK_eq_convP ▸ hG
        exact isExposedFace_convexHull_filter hG'
      obtain ⟨u, v, huv, huG_ext, hvG_ext, hG_seg⟩ :=
        polytope_dim1_eq_segment (S := P.filter fun z => z ∈ G) (by rw [← hG_eq]; exact hGdim)
      rw [← hG_eq] at huG_ext hvG_ext hG_seg
      have huExt : u ∈ Set.extremePoints ℝ K := by
        have h := isExposedFace_extremePoints hG; rw [h] at huG_ext; exact huG_ext.2
      have hvExt : v ∈ Set.extremePoints ℝ K := by
        have h := isExposedFace_extremePoints hG; rw [h] at hvG_ext; exact hvG_ext.2
      have huP : u ∈ P := Finset.mem_coe.mp (hP_eq_ext.symm ▸ huExt)
      have hvP : v ∈ P := Finset.mem_coe.mp (hP_eq_ext.symm ▸ hvExt)
      refine ⟨u, v, huv, hG_seg, ?_⟩
      rw [← not_compatible_iff_antipodal hK huExt.1 hvExt.1 huv]
      intro hcomp
      -- Construct a nonempty open ball inside exclusivitySet K P u v, contradicting hgain!
      rcases hG with ⟨_, _, φ, hφ_nn, hφ_eq⟩
      obtain ⟨ψ, hψ_nn, hψ_v, hψ_uniq⟩ :=
        exists_exposing_point_functional (S := P) (hK_eq_convP ▸ hvExt)
      rw [← hK_eq_convP] at hψ_nn hψ_uniq
      have hψ_u_pos : 0 < ψ u :=
        lt_of_le_of_ne (hψ_nn u huExt.1) (Ne.symm fun h0 => huv (hψ_uniq u huExt.1 h0))
      -- Pick w ∈ interior K close to v with ψ w < ψ u
      have hw_ex : ∃ w ∈ interior K, ψ w < ψ u := by
        have hv_cl : v ∈ closure (interior K) := hK.closure_interior_eq.symm ▸ hvExt.1
        have hopen : IsOpen {z | ψ z < ψ u} :=
          isOpen_lt (by
            have hcont : Continuous ψ := by
              have : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = fun z => ψ.linear z + ψ 0 := by
                ext z; have := ψ.map_vadd 0 z; simpa [vadd_eq_add] using this
              rw [this]; exact ψ.linear.continuous_of_finiteDimensional.add continuous_const
            exact hcont) continuous_const
        obtain ⟨w, hw_lt, hw_int⟩ :=
          mem_closure_iff.mp hv_cl _ hopen (show ψ v < ψ u by rw [hψ_v]; exact hψ_u_pos)
        exact ⟨w, hw_int, hw_lt⟩
      obtain ⟨w, hw_int, hw_lt⟩ := hw_ex
      -- Check: u + u - j ∉ K for all j ∈ P \ {u}, and u + v - j ∉ K for all j ∈ P \ {u, v}
      have huu_out : ∀ j ∈ P.erase u, u + u - j ∉ K := by
        intro j hj hmem
        have hjP : j ∈ P := Finset.mem_of_mem_erase hj
        have hj_ne : j ≠ u := Finset.ne_of_mem_erase hj
        have hopen : u ∈ openSegment ℝ (u + u - j) j :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
        exact hj_ne (huExt.2 (hPK hjP) hmem (openSegment_symm ℝ (u + u - j) j ▸ hopen))
      have huv_out : ∀ j ∈ (P.erase u).erase v, u + v - j ∉ K := by
        intro j hj hmem
        have hjP : j ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hj_nev : j ≠ v := Finset.ne_of_mem_erase hj
        have hj_neu : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hj_notG : j ∉ G := by
          intro hjG
          have hj_seg : j ∈ segment ℝ u v := hG_seg ▸ hjG
          rcases hj_seg with ⟨s, t, hs, ht, hst, hcomb⟩
          by_cases hs0 : s = 0
          · have ht1 : t = 1 := by linarith
            rw [hs0, ht1, zero_smul, one_smul, zero_add] at hcomb; exact hj_nev hcomb.symm
          · by_cases ht0 : t = 0
            · have hs1 : s = 1 := by linarith
              rw [hs1, ht0, one_smul, zero_smul, add_zero] at hcomb; exact hj_neu hcomb.symm
            · have hopen : j ∈ openSegment ℝ u v :=
                ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht (Ne.symm ht0), hst, hcomb⟩
              have hjExt : j ∈ Set.extremePoints ℝ K := hP_eq_ext ▸ hjP
              exact hj_neu (hjExt.2 huExt.1 hvExt.1 hopen).symm
        have hφj_pos : 0 < φ j :=
          lt_of_le_of_ne (hφ_nn j (hPK hjP)) (Ne.symm fun h0 => hj_notG (hφ_eq.symm ▸ ⟨hPK hjP, h0⟩))
        have hφu : φ u = 0 := (hφ_eq ▸ huG_ext.1).2
        have hφv : φ v = 0 := (hφ_eq ▸ hvG_ext.1).2
        have hφ_comb : φ (u + v - j) = -φ j := by
          have h1 := φ.map_vadd u (v - j)
          have h2 := φ.map_vadd j (v - j)
          simp only [vadd_eq_add, sub_add_cancel] at h1 h2
          have : u + v - j = (v - j) + u := by abel
          rw [this, h1, hφu]; linarith
        linarith [hφ_nn _ hmem]
      -- Open set O of t ∈ interior K avoiding all j ≠ u at t + u and all j ≠ v at t + v
      let O : Set (EuclideanSpace ℝ (Fin d)) :=
        interior K ∩
          (⋂ j ∈ P.erase u, {t | t + u - j ∉ K}) ∩
          (⋂ j ∈ (P.erase u).erase v, {t | t + v - j ∉ K}) ∩
          {t | ψ (t + v - u) < 0}
      have hψ_cont : Continuous ψ := by
        have : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = fun z => ψ.linear z + ψ 0 := by
          ext z; have := ψ.map_vadd 0 z; simpa [vadd_eq_add] using this
        rw [this]; exact ψ.linear.continuous_of_finiteDimensional.add continuous_const
      have hO_open : IsOpen O := by
        refine ((isOpen_interior.inter
          (isOpen_biInter_finset fun j _ =>
            hK.isClosed.isOpen_compl.preimage ((continuous_id.add continuous_const).sub continuous_const))).inter
          (isOpen_biInter_finset fun j _ =>
            hK.isClosed.isOpen_compl.preimage ((continuous_id.add continuous_const).sub continuous_const))).inter
          (isOpen_lt (hψ_cont.comp ((continuous_id.add continuous_const).sub continuous_const)) continuous_const)
      -- Show O is nonempty by taking t = u + ε • (w - u) for sufficiently small ε ∈ (0, 1)
      have hO_ne : O.Nonempty := by
        let O_nbhd : Set (EuclideanSpace ℝ (Fin d)) :=
          (⋂ j ∈ P.erase u, {t | t + u - j ∉ K}) ∩
          (⋂ j ∈ (P.erase u).erase v, {t | t + v - j ∉ K})
        have hO_nbhd_open : IsOpen O_nbhd :=
          (isOpen_biInter_finset fun j _ =>
            hK.isClosed.isOpen_compl.preimage ((continuous_id.add continuous_const).sub continuous_const)).inter
          (isOpen_biInter_finset fun j _ =>
            hK.isClosed.isOpen_compl.preimage ((continuous_id.add continuous_const).sub continuous_const))
        have hu_in_nbhd : u ∈ O_nbhd :=
          ⟨Set.mem_iInter₂.mpr fun j hj => huu_out j hj,
           Set.mem_iInter₂.mpr fun j hj => huv_out j hj⟩
        have hcont_line : Continuous (fun ε : ℝ => u + ε • (w - u)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0_in : (0 : ℝ) ∈ (fun ε : ℝ => u + ε • (w - u)) ⁻¹' O_nbhd := by
          simpa using hu_in_nbhd
        obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp (hO_nbhd_open.preimage hcont_line) 0 h0_in
        set ε : ℝ := min (δ / 2) (1 / 2)
        have hεpos : 0 < ε := lt_min (by positivity) (by norm_num)
        have hεlt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hε_in : u + ε • (w - u) ∈ O_nbhd := hδball (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (le_of_lt hεpos)]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
        have ht_int : u + ε • (w - u) ∈ interior K := by
          have hopen : u + ε • (w - u) ∈ openSegment ℝ w u :=
            ⟨ε, 1 - ε, hεpos, by linarith, by ring, by module⟩
          exact hK.1.openSegment_interior_closure_subset_interior hw_int (subset_closure huExt.1) hopen
        have hψ_neg : ψ (u + ε • (w - u) + v - u) < 0 := by
          have h1 : u + ε • (w - u) + v - u = ε • (w - u) + v := by abel
          rw [h1]
          have h2 := ψ.map_vadd v (ε • (w - u))
          have h3 := ψ.map_vadd u (w - u)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, hψ_v] at h2 h3
          rw [h2]; nlinarith
        exact ⟨u + ε • (w - u), ⟨⟨ht_int, hε_in.1⟩, hε_in.2⟩, hψ_neg⟩
      -- Every t ∈ O lies in exclusivitySet K P u v!
      have hO_sub : O ⊆ exclusivitySet K P u v := by
        rintro t ⟨⟨⟨ht_int, h1⟩, h2⟩, h3⟩
        refine ⟨ht_int, ?_, ?_⟩
        · unfold IsExclusiveAt
          have hfilt : (P.filter fun x => t + u ∈ (fun p => p + x) '' interior K) = {u} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hjP, p, hpInt, hpj⟩
              by_contra hne
              have hnotK : t + u - j ∉ K := Set.mem_iInter₂.mp h1 j (Finset.mem_erase.mpr ⟨hne, hjP⟩)
              dsimp only at hpj
              have : t + u - j = p := by rw [← hpj]; abel
              exact hnotK (this ▸ interior_subset hpInt)
            · rintro rfl; exact ⟨huP, t, ht_int, rfl⟩
          rw [hfilt, Finset.card_singleton]
        · unfold IsExclusiveAt
          have hfilt : (P.filter fun x => t + v ∈ (fun p => p + x) '' interior K) = {v} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hjP, p, hpInt, hpj⟩
              by_contra hnev
              dsimp only at hpj
              by_cases hneu : j = u
              · rw [hneu] at hpj
                have : t + v - u = p := by rw [← hpj]; abel
                have hpK : t + v - u ∈ K := this ▸ interior_subset hpInt
                have hlt3 : ψ (t + v - u) < 0 := h3
                linarith [hψ_nn _ hpK]
              · have hnotK : t + v - j ∉ K :=
                  Set.mem_iInter₂.mp h2 j (Finset.mem_erase.mpr ⟨hnev, Finset.mem_erase.mpr ⟨hneu, hjP⟩⟩)
                have : t + v - j = p := by rw [← hpj]; abel
                exact hnotK (this ▸ interior_subset hpInt)
            · rintro rfl; exact ⟨hvP, t, ht_int, rfl⟩
          rw [hfilt, Finset.card_singleton]
      have hvolE_pos : 0 < (volume (exclusivitySet K P u v)).toReal := by
        have hpos : 0 < volume (exclusivitySet K P u v) :=
          lt_of_lt_of_le (hO_open.measure_pos volume hO_ne) (measure_mono hO_sub)
        have hfin : volume (exclusivitySet K P u v) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono fun t ht => interior_subset ht.1) hK.volume_lt_top)
        exact ENNReal.toReal_pos (ne_of_gt hpos) hfin
      have hg := hgain u huP v hvP hcomp
      rw [hmP, hVP_eq] at hg
      push_cast at hg
      have hdiv_pos : 0 < (volume (exclusivitySet K P u v)).toReal / (2 * (volume K).toReal) :=
        div_pos hvolE_pos (by linarith [hK.volume_toReal_pos])
      linarith
    -- Step 3: Apply parallelotope_of_antipodal_edges with k = d!
    have hK_anti : IsAntipodalEdgePolytope K := by
      refine ⟨⟨P, hK_eq_convP⟩, hanti_edges, fun z hz => ?_⟩
      have h2z : (2 : ℝ) • z ∈ translateUnion K P := hKP_eq.symm ▸ ⟨z, hz, rfl⟩
      rcases Set.mem_iUnion₂.mp h2z with ⟨p, hpP, k, hkK, hkp⟩
      exact ⟨k, hkK, p, hP_eq_ext ▸ hpP, hkp.symm⟩
    have hK_dim : Module.finrank ℝ (vectorSpan ℝ K) = d := by
      obtain ⟨p₀, hp₀⟩ := hK.2.2
      obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
      have htop : vectorSpan ℝ K = ⊤ := by
        rw [eq_top_iff]
        intro v _
        by_cases hv : v = 0
        · rw [hv]; exact Submodule.zero_mem _
        · have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
          set s : ℝ := r / (2 * ‖v‖)
          have hspos : 0 < s := by positivity
          have hmem : p₀ + s • v ∈ K := interior_subset (hball (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hspos)]
            dsimp [s]; have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
            rw [this]; linarith))
          have hsv : s • v ∈ vectorSpan ℝ K := by
            have := vsub_mem_vectorSpan ℝ hmem (interior_subset hp₀)
            simpa using this
          have := Submodule.smul_mem (vectorSpan ℝ K) s⁻¹ hsv
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hspos), one_smul] at this
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    obtain ⟨q₀, b, hb_ind, hK_para⟩ := parallelotope_of_antipodal_edges d hd K hK_anti hK_dim
    -- Construct the AffineEquiv e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun x => ∑ i : Fin d, x i • b i
        map_add' := fun x y => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [add_smul]
        map_smul' := fun c x => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [smul_smul] }
    have hL_inj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hall := Fintype.linearIndependent_iff.mp hb_ind (fun i => x i) hx
      ext i; exact hall i
    have hL_bij : Function.Bijective L :=
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
    let eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearEquiv.ofBijective L hL_bij
    let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      eL.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ q₀)
    refine ⟨⟨e, ?_⟩, hext_sub_P.trans (by exact_mod_cast hPsub)⟩
    rw [hK_para]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i => x i, hx, ?_⟩
      simp only [e, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
        AffineEquiv.vaddConst_apply, vadd_eq_add, eL, LinearEquiv.ofBijective_apply, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      abel
    · rintro ⟨c, hc, rfl⟩
      refine ⟨WithLp.toLp 2 c, hc, ?_⟩
      simp only [e, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
        AffineEquiv.vaddConst_apply, vadd_eq_add, eL, LinearEquiv.ofBijective_apply, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      abel
  · -- (←) IsParallelotope K ∧ extremePoints ℝ K ⊆ X implies minLights K X = 2^d
    rintro ⟨⟨e, he⟩, hextX⟩
    apply le_antisymm hle_N
    let corner (f : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i => if f i then (1 : ℝ) else 0
    have hcorner_inj : Function.Injective corner := by
      intro f₁ f₂ hEq
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hEq) i
      dsimp [corner] at hi
      cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp [h1, h2] at hi ⊢
    have hcorner_ext : ∀ f : Fin d → Bool, corner f ∈ Set.extremePoints ℝ (unitCube d) := by
      intro f
      refine ⟨fun i => by dsimp [corner]; split_ifs <;> simp, fun a ha b hb hopen => ?_⟩
      rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hcomb) i
      have hai := ha i
      have hbi := hb i
      dsimp [corner] at hi ⊢
      cases hf : f i <;> simp only [hf, ↓reduceIte, Bool.false_eq_true] at hi ⊢
      · have : s * a i + t * b i = 0 := hi
        nlinarith [hai.1, hbi.1]
      · have : s * a i + t * b i = 1 := hi
        nlinarith [hai.2, hbi.2]
    have hcorner_ant : ∀ f₁ f₂ : Fin d → Bool, f₁ ≠ f₂ →
        Antipodal (unitCube d) (corner f₁) (corner f₂) := by
      intro f₁ f₂ hne
      have hex : ∃ i, f₁ i ≠ f₂ i := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      refine ⟨(hcorner_ext f₁).1, (hcorner_ext f₂).1, ?_⟩
      let proj : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
        { toFun := fun z => z i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hproj_apply : ∀ z : EuclideanSpace ℝ (Fin d), proj z = z i := fun _ => rfl
      have hproj_c : ∀ f : Fin d → Bool, proj (corner f) = if f i then (1 : ℝ) else 0 := fun _ => rfl
      cases h1 : f₁ i <;> cases h2 : f₂ i
      · exact absurd (h1.trans h2.symm) hi
      · refine ⟨proj, fun z hz => ?_, by rw [hproj_c, hproj_c, h1, h2]; norm_num⟩
        rw [hproj_c, hproj_c, hproj_apply, h1, h2]
        simpa using hz i
      · refine ⟨-proj, fun z hz => ?_, by
          simp only [LinearMap.neg_apply, hproj_c, h1, h2, ↓reduceIte, Bool.false_eq_true]; norm_num⟩
        simp only [LinearMap.neg_apply, hproj_c, hproj_apply, h1, h2, ↓reduceIte, Bool.false_eq_true]
        have := hz i; simp only [Set.mem_Icc] at this; constructor <;> linarith
      · exact absurd (h1.trans h2.symm) hi
    let C : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image fun f : Fin d → Bool => e (corner f)
    have hC_card : C.card = 2 ^ d := by
      have hinj : Function.Injective (fun f : Fin d → Bool => e (corner f)) :=
        fun f₁ f₂ h => hcorner_inj (e.injective h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hC_sub_X : C ⊆ X := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨f, _, rfl⟩
      apply hextX
      refine ⟨he ▸ ⟨corner f, (hcorner_ext f).1, rfl⟩, fun a ha b hb hopen => ?_⟩
      rw [← he] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      have hopen' : corner f ∈ openSegment ℝ a' b' := by
        rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
        refine ⟨s, t, hs, ht, hst, e.injective ?_⟩
        rw [← hcomb]
        have hmap := e.toAffineMap.apply_lineMap a' b' t
        -- Use affine combination directly
        have h1 : s • e a' + t • e b' = e (s • a' + t • b') := by
          have hs' : s = 1 - t := by linarith
          rw [hs']
          have := e.toAffineMap.apply_lineMap a' b' t
          simpa [AffineMap.lineMap_apply_module] using this.symm
        exact h1.symm
      exact congrArg e ((hcorner_ext f).2 ha' hb' hopen')
    have hC_ant : PairwiseAntipodal K C := by
      intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨f₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨f₂, _, rfl⟩
      have hne_f : f₁ ≠ f₂ := fun h => hne (by rw [h])
      rcases hcorner_ant f₁ f₂ hne_f with ⟨h1, h2, ℓ, hbound, hlt⟩
      have hsub : ∀ p q : EuclideanSpace ℝ (Fin d),
          e.symm.linear (e p - e q) = p - q := fun p q => by
        have h1 := e.map_vadd q (p - q)
        simp only [vadd_eq_add, sub_add_cancel] at h1
        have h2 : e p - e q = e.linear (p - q) := by
          have : e.linear (p - q) + e q = e p := h1.symm
          exact (eq_sub_of_add_eq this).symm
        rw [h2]
        exact e.linear.symm_apply_apply (p - q)
      refine ⟨he ▸ ⟨corner f₁, h1, rfl⟩, he ▸ ⟨corner f₂, h2, rfl⟩,
        ℓ.comp e.symm.linear.toLinearMap, fun z hz => ?_, ?_⟩
      · rcases he ▸ hz with ⟨z', hz', rfl⟩
        have h1' := hbound z' hz'
        have hd1 : ℓ (e.symm.linear (e z')) - ℓ (e.symm.linear (e (corner f₁))) = ℓ z' - ℓ (corner f₁) := by
          rw [← map_sub, ← map_sub, hsub, map_sub]
        have hd2 : ℓ (e.symm.linear (e (corner f₂))) - ℓ (e.symm.linear (e z')) = ℓ (corner f₂) - ℓ z' := by
          rw [← map_sub, ← map_sub, hsub, map_sub]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        constructor <;> linarith
      · have hd : ℓ (e.symm.linear (e (corner f₂))) - ℓ (e.symm.linear (e (corner f₁))) =
            ℓ (corner f₂) - ℓ (corner f₁) := by
          rw [← map_sub, ← map_sub, hsub, map_sub]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        linarith
    calc
      2 ^ d = C.card := hC_card.symm
      _ ≤ minLights K C := antipodal_card_le_minLights hK (fun x hx => hXK (hC_sub_X hx)) hC_ant
      _ ≤ minLights K X := minLights_mono hK hC_sub_X

end HadwigerThreeClasses
