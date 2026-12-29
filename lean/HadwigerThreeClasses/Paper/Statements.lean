-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Defs
public import HadwigerThreeClasses.BipartiteCollisions
public import HadwigerThreeClasses.Rigidity
public import HadwigerThreeClasses.FourthClass
public import HadwigerThreeClasses.OrderThreeLevel
public import HadwigerThreeClasses.DeficitEquality
public import HadwigerThreeClasses.ThreeLevels
public import HadwigerThreeClasses.TwoUnits

/-!
# Top-Level Paper Theorem Statements

Formal statements and links to the proofs of all 9 theorems and 2 corollaries of the paper
*Polytopes Whose Vertices Split into Three Antipodal Sets Satisfy Hadwiger's (1957)
Illumination Conjecture* (version 1):
- Theorem 1.1 (`theorem_1_1`), Corollary 1.2 (`corollary_1_2`),
- Theorem 1.3 (`theorem_1_3`), Theorem 1.4 (`theorem_1_4`),
- Theorem 1.5 (`theorem_1_5_measure`, `theorem_1_5_rigidity`),
- Theorem 1.6 (`theorem_1_6`), Theorem 1.7 (`theorem_1_7`),
- Corollary 1.8 (`corollary_1_8_comparable`, `corollary_1_8_cliques`),
- Theorem 1.9 (`theorem_1_9_balanced`, `theorem_1_9_fourlevel`),
- Theorem 6.1 (`theorem_6_1`), Theorem 9.1 (`theorem_9_1`).
-/

@[expose] public section

namespace HadwigerThreeClasses.Paper

/-- **Theorem 1.1 (`body`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and a finite set
`X ⊆ ∂K` whose compatibility graph is three-colorable, `m(X) ≤ 2^d`, with equality iff
`K` is a parallelotope and `X` contains all extreme points (vertices) of `K`. -/
theorem theorem_1_1
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hcol : IsColorable K X 3) :
    minLights K X ≤ 2 ^ d ∧
      (minLights K X = 2 ^ d ↔
        IsParallelotope K ∧ Set.extremePoints ℝ K ⊆ (X : Set _)) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (normalizedVolume K) :=
    isProbabilityMeasure_normalizedVolume hK
  have hPsub : hullVertices X ⊆ X := Finset.filter_subset _ _
  have hPX : (hullVertices X : Set _) ⊆ frontier K := fun x hx => hX (hPsub hx)
  have hPcol : IsColorable K (hullVertices X) 3 := by
    rcases hcol with ⟨c, hc⟩
    exact ⟨fun x => c ⟨x.1, hPsub x.2⟩, fun x y hxy => hc ⟨x.1, hPsub x.2⟩ ⟨y.1, hPsub y.2⟩ hxy⟩
  have h13 := theorem_1_3_proof (hd := hd) K hK (hullVertices X) hPX hPcol
    (normalizedVolume K) (normalizedVolume_interior_eq_one hK)
  rw [measureUnionMass_normalizedVolume hK] at h13
  refine rigidity_of_exclusivity_bound hd K hK X hX h13.1 fun u hu v hv huv => ?_
  have hgain := h13.2 u hu v hv huv
  have hmeas : (normalizedVolume K (exclusivitySet K (hullVertices X) u v)).toReal =
      (MeasureTheory.volume (exclusivitySet K (hullVertices X) u v)).toReal /
        (MeasureTheory.volume K).toReal := by
    have hEsub : exclusivitySet K (hullVertices X) u v ⊆ K := fun t ht => interior_subset ht.1
    simp only [normalizedVolume, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply' hK.isClosed.measurableSet,
      Set.inter_eq_left.mpr hEsub, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_inv_mul]
  rw [hmeas] at hgain
  linarith [show (MeasureTheory.volume (exclusivitySet K (hullVertices X) u v)).toReal /
      (MeasureTheory.volume K).toReal / 2 =
      (MeasureTheory.volume (exclusivitySet K (hullVertices X) u v)).toReal /
        (2 * (MeasureTheory.volume K).toReal) by ring]

/-- **Corollary 1.2 (`cor:polytopes`):** For a `d`-dimensional convex polytope `K ⊆ ℝ^d`
(`d ≥ 1`) whose vertex set `V = extremePoints ℝ K` splits into three pairwise antipodal classes
(equivalently, has a three-colorable compatibility graph), `I(K) ≤ 2^d`, with equality iff
`K` is a parallelotope. -/
theorem corollary_1_2
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hPoly : IsPolytope K) (hInt : (interior K).Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : (V : Set _) = Set.extremePoints ℝ K)
    (hcol : IsColorable K V 3) :
    illuminationNumber K ≤ 2 ^ d ∧
      (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) := by
  have hK : IsConvexBody K := isConvexBody_of_isPolytope hPoly hInt
  have hVf : (V : Set _) ⊆ frontier K := by
    rw [hV]; exact hK.extremePoints_subset_frontier hd
  have h11 := theorem_1_1 hd K hK V hVf hcol
  rw [illuminationNumber_eq_minLights_vertices hd hPoly hInt hV]
  exact ⟨h11.1, by rw [h11.2, hV]; simp⟩

/-- **Theorem 1.3 (`measure`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite `X ⊆ ∂K`
with three-colorable compatibility graph, and any Borel probability measure `μ` with
`μ(interior K) = 1`: `V_μ(X) ≥ m(X)`, and for any compatible pair `u, v ∈ X` with
simultaneous exclusivity set `E`, `V_μ(X) ≥ m(X) + μ(E) / 2`. -/
theorem theorem_1_3
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hcol : IsColorable K X 3)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    (minLights K X : ℝ) ≤ measureUnionMass μ X ∧
      ∀ u ∈ X, ∀ v ∈ X, Compatible K u v →
        (minLights K X : ℝ) + (μ (exclusivitySet K X u v)).toReal / 2 ≤
          measureUnionMass μ X :=
  theorem_1_3_proof (hd := hd) K hK X hX hcol μ hμU

/-- **Abstract volume chain (from Theorem 1.3 and `K + X ⊆ 2K`):** For a convex body `K ⊆ ℝ^d`
(`d ≥ 1`) and finite `X ⊆ ∂K` with three-colorable compatibility graph, `m(X) ≤ V(X) ≤ 2^d`. -/
theorem theorem_1_3_volume
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hcol : IsColorable K X 3) :
    (minLights K X : ℝ) ≤ volumeRatio K X ∧ volumeRatio K X ≤ (2 : ℝ) ^ d := by
  have : MeasureTheory.IsProbabilityMeasure (normalizedVolume K) :=
    isProbabilityMeasure_normalizedVolume hK
  have h13 := (theorem_1_3_proof (hd := hd) K hK X hX hcol
    (normalizedVolume K) (normalizedVolume_interior_eq_one hK)).1
  rw [measureUnionMass_normalizedVolume hK] at h13
  exact ⟨h13, volumeRatio_le_two_pow hK (fun x hx => hK.frontier_subset (hX hx))⟩

/-- **Theorem 1.4 (`list`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite `X ⊆ ∂K`,
fixed list `Q ⊆ X` such that `W(t)` has bipartite compatibility graph for every `t ∈ interior K`,
and any Borel probability measure `μ` with `μ(interior K) = 1`: `t ↦ m(W(t))` is integrable and
`m(X) - #Q ≤ ∫ m(W(t)) dμ(t) ≤ V_μ(X) - V_μ(Q)`. -/
theorem theorem_1_4
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X)
    (hbip : ∀ t ∈ interior K, IsColorable K (missedSet K X Q t) 2)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    MeasureTheory.Integrable (fun t => (minLights K (missedSet K X Q t) : ℝ)) μ ∧
      (minLights K X : ℝ) - (Q.card : ℝ) ≤
        ∫ t, (minLights K (missedSet K X Q t) : ℝ) ∂μ ∧
      ∫ t, (minLights K (missedSet K X Q t) : ℝ) ∂μ ≤
        measureUnionMass μ X - measureUnionMass μ Q :=
  theorem_1_4_proof (hd := hd) K hK X Q hX hQ hbip μ hμU

/-- **Theorem 1.5 (`four`, measure and exclusivity parts):** For a convex body `K ⊆ ℝ^d`
(`d ≥ 1`), finite `X ⊆ ∂K`, valid chosen max-one supporting slacks `F`, partition
`X = Q ⊔ T ⊔ R` with `T` pairwise antipodal and `R` bipartite satisfying the margin condition
`SlackMarginCond`, and any Borel probability `μ` with `μ(interior K) = 1`:
`V_μ(X) - V_μ(Q) ≥ m(X) - #Q`; and if `Q` is pairwise antipodal as well, then `V_μ(X) ≥ m(X)`
and for every compatible pair `u, v ∈ R`, `V_μ(X) ≥ m(X) + μ(E) / 2`. -/
theorem theorem_1_5_measure
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q T R : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K)
    (hQT : Disjoint Q T) (hQR : Disjoint Q R) (hTR : Disjoint T R)
    (hpart : X = Q ∪ T ∪ R)
    (hT : PairwiseAntipodal K T) (hR : IsColorable K R 2)
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (hF : ValidChosenSlacks K X F)
    (hmargin : SlackMarginCond K Q T R F)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    ((minLights K X : ℝ) - (Q.card : ℝ) ≤ measureUnionMass μ X - measureUnionMass μ Q) ∧
      (PairwiseAntipodal K Q →
        (minLights K X : ℝ) ≤ measureUnionMass μ X ∧
          ∀ u ∈ R, ∀ v ∈ R, Compatible K u v →
            (minLights K X : ℝ) + (μ (exclusivitySet K X u v)).toReal / 2 ≤
              measureUnionMass μ X) :=
  theorem_1_5_measure_proof hd K hK X Q T R hX hQT hQR hTR hpart hT hR F hF hmargin μ hμU

/-- **Theorem 1.5 (`four`, rigidity part):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite
`X ⊆ ∂K`, and valid chosen max-one supporting slacks `F` (`ValidChosenSlacks K X F`): if for
every compatible pair `u, v ∈ X` there exists a disjoint partition `X = Q ⊔ T ⊔ R` with `Q, T`
pairwise antipodal, `R` bipartite containing `u, v`, and `SlackMarginCond K Q T R F` (vacuously
satisfied when `X` has no compatible pair), then the conclusion of Theorem 1.1 holds for `X`. -/
theorem theorem_1_5_rigidity
    {d : ℕ} (hd : 1 ≤ d)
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
        IsParallelotope K ∧ Set.extremePoints ℝ K ⊆ (X : Set _)) :=
  theorem_1_5_rigidity_proof hd K hK X hX F hF hpair

/-- **Theorem 1.6 (`binary`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and finite `X ⊆ ∂K`,
if a family `ℱ` of supporting slacks taking at most two values each on `X` is sufficient
for `X`, then `m(X) ≤ V(X)`, with equality iff `X` is pairwise antipodal in `K`. -/
theorem theorem_1_6
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (hℱ : IsSufficientFamily K X ℱ)
    (h2 : ∀ f ∈ ℱ, (f '' (X : Set _)).ncard ≤ 2) :
    (minLights K X : ℝ) ≤ volumeRatio K X ∧
      ((minLights K X : ℝ) = volumeRatio K X ↔ PairwiseAntipodal K X) :=
  theorem_1_6_proof hd K hK X hX ℱ hℱ h2

/-- **Theorem 1.7 (`order`) and Equation (1.4) (`equal`):** For a convex body `K ⊆ ℝ^d`
(`d ≥ 1`), finite `X ⊆ ∂K`, `Q ⊆ X`, and a sufficient family `ℱ` for `R = X \ Q`, if either
`OrderCond1` or `OrderCond2` holds on `R`, then `V(X) ≥ V(Q) + max(0, m(X) - #Q)`; and when
`Q = ∅` and `X` is nonempty, `m(X) = V(X)` iff `P = hullVertices X` is pairwise antipodal in `K`
and `K + P = K + X`. -/
theorem theorem_1_7
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (hℱ : IsSufficientFamily K (X \ Q) ℱ)
    (hord : OrderCond1 K (X \ Q) ℱ ∨ OrderCond2 K (X \ Q) ℱ) :
    volumeRatio K Q + max 0 ((minLights K X : ℝ) - (Q.card : ℝ)) ≤ volumeRatio K X ∧
      (Q = ∅ → X.Nonempty →
        ((minLights K X : ℝ) = volumeRatio K X ↔
          PairwiseAntipodal K (hullVertices X) ∧
            translateUnion K (hullVertices X) = translateUnion K X)) := by
  rcases hord with h1 | h2
  · exact theorem_1_7_cond1_proof hd K hK X Q hX hQ ℱ hℱ h1
  · exact theorem_1_7_cond2_proof hd K hK X Q hX hQ ℱ hℱ h2

/-- **Corollary 1.8 (`threelevel`, first part):** For a three-level polytope `K ⊆ ℝ^d` (`d ≥ 1`),
vertex subset `X ⊆ extremePoints ℝ K`, and `Q ⊆ X`, if the closed neighborhoods of the two ends
of every compatibility edge on `R = X \ Q` are comparable by inclusion, then
`V(X) ≥ V(Q) + max(0, m(X) - #Q)`. -/
theorem corollary_1_8_comparable
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsRLevelPolytope 3 K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ Set.extremePoints ℝ K) (hQ : Q ⊆ X)
    (hcomp : ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, Compatible K x y →
      closedCompatNbhd K (X \ Q) x ⊆ closedCompatNbhd K (X \ Q) y ∨
        closedCompatNbhd K (X \ Q) y ⊆ closedCompatNbhd K (X \ Q) x) :
    volumeRatio K Q + max 0 ((minLights K X : ℝ) - (Q.card : ℝ)) ≤ volumeRatio K X :=
  corollary_1_8_comparable_proof hd K hK X Q hX hQ hcomp

/-- **Corollary 1.8 (`threelevel`, second part):** For a three-level polytope `K ⊆ ℝ^d`
(`d ≥ 1`) and vertex subset `X ⊆ extremePoints ℝ K`, if deleting a pairwise antipodal subset
`Q ⊆ X` leaves a compatibility graph that is a disjoint union of cliques, then `m(X) ≤ V(X)`. -/
theorem corollary_1_8_cliques
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsRLevelPolytope 3 K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ Set.extremePoints ℝ K) (hQ : Q ⊆ X)
    (hQant : PairwiseAntipodal K Q)
    (hcliques : IsDisjointUnionOfCliques K (X \ Q)) :
    (minLights K X : ℝ) ≤ volumeRatio K X :=
  corollary_1_8_cliques_proof hd K hK X Q hX hQ hQant hcliques

/-- **Theorem 1.9 (`levels`, first assertion):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and
finite `X ⊆ ∂K` with `m(X) ≥ 3`, if there is a balanced collection `U` of unit outward normals
at targets in `X` each taking at most three values on `X`, then `V(X) ≥ 3`. -/
theorem theorem_1_9_balanced
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hm : 3 ≤ minLights K X)
    (U : Set (EuclideanSpace ℝ (Fin d))) (hbal : IsBalanced U)
    (hU : ∀ u ∈ U, (∃ x ∈ X, IsUnitOutwardNormal K x u) ∧
      ((fun x => inner ℝ u x) '' (X : Set _)).ncard ≤ 3) :
    (3 : ℝ) ≤ volumeRatio K X :=
  theorem_1_9_balanced_proof hd K hK X hX hm U hbal hU

/-- **Theorem 1.9 (`levels`, second assertion):** For a four-level polytope `K ⊆ ℝ^d` (`d ≥ 1`)
and every vertex subset `X ⊆ extremePoints ℝ K` with `m(X) ≥ 3`, `V(X) ≥ 3`. -/
theorem theorem_1_9_fourlevel
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsRLevelPolytope 4 K)
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ Set.extremePoints ℝ K)
    (hm : 3 ≤ minLights K X) :
    (3 : ℝ) ≤ volumeRatio K X :=
  theorem_1_9_fourlevel_proof hd K hK X hX hm

/-- **Theorem 6.1 (`deficit`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite `X ⊆ ∂K`,
`Q ⊆ X` with `R = X \ Q` nonempty, valid compact supporting-slack normal families `D` on `R`,
and a set `𝒩` of ordered pairs of distinct incompatible labels in `R`, if no two opposite
preferences hold at the same common light, then `V(X) ≥ V(Q) + max(0, m(X) - #Q)`, and for
`Q = ∅`, `m(X) = V(X)` iff `P = hullVertices X` is pairwise antipodal and `K + P = K + X`. -/
theorem theorem_6_1
    {d : ℕ} (hd : 1 ≤ d)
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
            translateUnion K (hullVertices X) = translateUnion K X)) :=
  theorem_6_1_proof hd K hK X Q hX hQ hRne D hD 𝒩 h𝒩 hpref

/-- **Theorem 9.1 (`multi`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite `X ⊆ ∂K`,
nonempty `Q ⊆ X` with `m(X) ≥ #Q + 2`, if the witness graph on `W(t)` joining `i, j` with at
most two distinct minimal combined tuples `(D_i(k), D_j(k))` (`k ∈ X \ Q`) is connected for
every `t ∈ interior K`, then `V(X) ≥ V(Q) + 2`. -/
theorem theorem_9_1
    {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X) (hQne : Q.Nonempty)
    (hm : Q.card + 2 ≤ minLights K X)
    (hconn : ∀ t ∈ interior K, WitnessGraphConnected K X Q t) :
    volumeRatio K Q + 2 ≤ volumeRatio K X :=
  theorem_9_1_proof hd K hK X Q hX hQ hQne hm hconn

end HadwigerThreeClasses.Paper
