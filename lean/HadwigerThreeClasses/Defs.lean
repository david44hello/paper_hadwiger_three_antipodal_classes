-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Hadwiger Illumination with Three Antipodal Classes

All definitions referenced in the top-level theorem statements of the paper
*Polytopes Whose Vertices Split into Three Antipodal Sets Satisfy Hadwiger's (1957)
Illumination Conjecture* live in this single file:
- Convex bodies, illumination (`Illuminates`, `minLights`, `illuminationNumber`),
  polytopes, vertices (`hullVertices`), facets, parallelotopes (`unitCube`, `IsParallelotope`),
- Volume ratio `volumeRatio` and measure domination mass `measureUnionMass`,
- Compatibility, antipodality, proper `k`-colorings, simultaneous exclusivity `exclusivitySet`,
  and missed target sets `missedSet`,
- Supporting slacks, chosen max-one slacks, passing, and the fourth-class margin condition
  `SlackMarginCond`,
- Sufficient slack families, order conditions (`OrderCond1`, `OrderCond2`), `r`-level polytopes
  (`IsRLevelPolytope`), closed compatibility neighborhoods, and cliques,
- Unit outward normals, balanced normal collections, minimal-vector preference deficit framework
  (`DeficitViolation`, `DeficitPreferred`), and fixed-list witness graph (`WitnessGraphConnected`).
-/

@[expose] public section

namespace HadwigerThreeClasses

open scoped ENNReal

section BasicGeometry

variable {d : ℕ}

/-- A convex body in `ℝ^d` (`d ≥ 1` in theorems): compact, convex, with nonempty interior. -/
def IsConvexBody (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A vector `v` illuminates a boundary point `x` of `K` when `x + s • v ∈ interior K`
for some `s > 0`. -/
def Illuminates (K : Set (EuclideanSpace ℝ (Fin d)))
    (v x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ s : ℝ, 0 < s ∧ x + s • v ∈ interior K

/-- A finite set of directions `V` serves all points of `S`. -/
def IlluminatesSet (K : Set (EuclideanSpace ℝ (Fin d)))
    (V : Finset (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ S, ∃ v ∈ V, Illuminates K v x

/-- The minimum number `m(X)` of lights serving all points of a finite set `X ⊆ ∂K`
(vanishes for `X = ∅`). -/
noncomputable def minLights (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sInf {n : ℕ | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
    V.card = n ∧ IlluminatesSet K V (X : Set (EuclideanSpace ℝ (Fin d)))}

/-- The illumination number `I(K)` of a convex body `K`: the minimum number of lights
serving `frontier K`. -/
noncomputable def illuminationNumber (K : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sInf {n : ℕ | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
    V.card = n ∧ IlluminatesSet K V (frontier K)}

/-- The standard unit cube `[0, 1]^d` in `ℝ^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A parallelotope in `ℝ^d` is an invertible affine image of `[0, 1]^d`. -/
def IsParallelotope (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
    e '' unitCube d = K

/-- A convex polytope in `ℝ^d` is the convex hull of a finite set of points. -/
def IsPolytope (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    K = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))

/-- The finite set of vertices (extreme points) of `conv X` for a finite set `X`. -/
noncomputable def hullVertices (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  open scoped Classical in
  X.filter (fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))))

/-- The union of translates `K + X = ⋃_{x ∈ X} (K + x)`. -/
def translateUnion (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x ∈ X, (fun p => p + x) '' K

/-- The normalized volume ratio `V(X) = vol(K + X) / vol(K)` (vanishes for `X = ∅`). -/
noncomputable def volumeRatio (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (MeasureTheory.volume (translateUnion K X)).toReal / (MeasureTheory.volume K).toReal

end BasicGeometry

section CompatibilityAndMeasures

variable {d : ℕ}

/-- Two distinct targets `x, y` are compatible if one light serves both. -/
def Compatible (K : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ≠ y ∧ ∃ v, Illuminates K v x ∧ Illuminates K v y

/-- Two points `x, y ∈ K` are antipodal in `K` if they lie on opposite parallel supporting
hyperplanes of `K`. -/
def Antipodal (K : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ K ∧ y ∈ K ∧
    ∃ ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      (∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y) ∧ ℓ x < ℓ y

/-- A finite set `S` is pairwise antipodal in `K` if every pair of distinct points is antipodal. -/
def PairwiseAntipodal (K : Set (EuclideanSpace ℝ (Fin d)))
    (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Antipodal K x y

/-- The compatibility graph of `X` is `k`-colorable (`k = 3` for three antipodal classes,
`k = 2` for bipartite). -/
def IsColorable (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) : Prop :=
  ∃ c : ↥X → Fin k,
    ∀ x y : ↥X, Compatible K x.1 y.1 → c x ≠ c y

/-- Translate `μ_x` of a Borel measure `μ` by `x`: the pushforward under `t ↦ t + x`. -/
noncomputable def translateMeasure
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.map (fun t => t + x)

/-- The domination mass `V_μ(X) = ∫ max_{x ∈ X} (dμ_x / dν) dν` where `ν = ∑_{x ∈ X} μ_x`
(vanishes for `X = ∅`). -/
noncomputable def measureUnionMass
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    ∑ x ∈ X, translateMeasure μ x
  (∫⁻ y, (X.sup fun x => (translateMeasure μ x).rnDeriv ν y) ∂ν).toReal

/-- `t + u` lies in exactly one of the open translates `interior K + x` (`x ∈ X`). -/
def IsExclusiveAt (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (t u : EuclideanSpace ℝ (Fin d)) : Prop :=
  open scoped Classical in
  (X.filter (fun x => t + u ∈ (fun p => p + x) '' interior K)).card = 1

/-- Simultaneous exclusivity set `E` for a compatible pair `u, v ∈ X`: those `t ∈ interior K`
for which each of `t + u` and `t + v` lies in just one open translate `interior K + x` (`x ∈ X`). -/
def exclusivitySet (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t ∈ interior K | IsExclusiveAt K X t u ∧ IsExclusiveAt K X t v}

/-- Missed targets `W(t)`: labels in `X \ Q` served by none of the vectors `t - q` (`q ∈ Q`).
For `t ∈ interior K`, every `q ∈ Q` is served by `t - q`, so this agrees with filtering all of `X`. -/
noncomputable def missedSet (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  open scoped Classical in
  (X \ Q).filter (fun x => ∀ q ∈ Q, ¬ Illuminates K (t - q) x)

end CompatibilityAndMeasures

section SlacksAndPolytopes

variable {d : ℕ}

/-- A supporting slack of `K`: a nonconstant affine function `f ≥ 0` on `K` attaining `0` on `K`. -/
def IsSupportingSlack (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : Prop :=
  f.linear ≠ 0 ∧ (∀ x ∈ K, 0 ≤ f x) ∧ ∃ x ∈ K, f x = 0

/-- An affine function `f` has maximum `1` on `K`. -/
def IsMaxOneOn (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : Prop :=
  (∀ x ∈ K, f x ≤ 1) ∧ ∃ x ∈ K, f x = 1

/-- A vector `v` passes at target `x` under chosen slack collections `F` if `L_f(v) > 0` for
every `f ∈ F x`. -/
def PassesAt
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (v x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f ∈ F x, 0 < f.linear v

/-- Valid chosen supporting-slack collections for Theorem 1.5: at each target `x ∈ X`, every
chosen slack vanishes at `x` and has maximum `1` on `K`; and for every vector `v`, the targets
in `X` at which `v` passes can be served by a single light. -/
def ValidChosenSlacks (K : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) : Prop :=
  (∀ x ∈ X, ∀ f ∈ F x, IsSupportingSlack K f ∧ f x = 0 ∧ IsMaxOneOn K f) ∧
  (∀ v : EuclideanSpace ℝ (Fin d),
    ∃ w : EuclideanSpace ℝ (Fin d), ∀ x ∈ X, PassesAt F v x → Illuminates K w x)

/-- The supporting-slack margin condition (1.2) of Theorem 1.5 for a partition `X = Q ⊔ T ⊔ R`. -/
def SlackMarginCond (K : Set (EuclideanSpace ℝ (Fin d)))
    (Q T R : Finset (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) : Prop :=
  ∀ a ∈ T, ∀ j ∈ R, Compatible K a j →
    ∀ f ∈ F a, (∃ q ∈ Q, Compatible K a q ∧ f j < f q) →
      ∀ (n : ℕ) (seq : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ k, seq k ∈ R ∧ Compatible K j (seq k)) →
        (∑ k, (f (seq k) - f j)) < 1 →
        (∑ k, (f (seq k) - f j)) ≤ f j

/-- A family `ℱ` of supporting slacks is sufficient for `Z` if each `f ∈ ℱ` vanishes at some
point of `Z` and whenever `L_f(v) > 0` for every `f ∈ ℱ` with `f(i) = 0`, `v` serves `i`. -/
def IsSufficientFamily (K : Set (EuclideanSpace ℝ (Fin d)))
    (Z : Finset (EuclideanSpace ℝ (Fin d)))
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) : Prop :=
  (∀ f ∈ ℱ, IsSupportingSlack K f ∧ ∃ z ∈ Z, f z = 0) ∧
  (∀ v : EuclideanSpace ℝ (Fin d), ∀ i ∈ Z,
    (∀ f ∈ ℱ, f i = 0 → 0 < f.linear v) → Illuminates K v i)

/-- Condition (1) of Theorem 1.7: no two slacks in `ℱ` positive at compatible `i, j ∈ R` and
negative on a common light `v` give strictly opposite comparisons between `f(i)` and `f(j)`. -/
def OrderCond1 (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : Finset (EuclideanSpace ℝ (Fin d)))
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) : Prop :=
  ∀ i ∈ R, ∀ j ∈ R, Compatible K i j →
    ∀ v, Illuminates K v i → Illuminates K v j →
      ∀ f₁ ∈ ℱ, ∀ f₂ ∈ ℱ,
        0 < f₁ i → 0 < f₁ j → f₁.linear v < 0 →
        0 < f₂ i → 0 < f₂ j → f₂.linear v < 0 →
        ¬ (f₁ i < f₁ j ∧ f₂ j < f₂ i)

/-- Condition (2) of Theorem 1.7: there is a strict total order on `R` with no triple of distinct
targets `i, j, k ∈ R` (`i` earlier than `j`, `ij` and `jk` compatible) and `f ∈ ℱ` satisfying
`0 = f(k) < f(j) < f(i)`. -/
def OrderCond2 (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : Finset (EuclideanSpace ℝ (Fin d)))
    (ℱ : Set (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) : Prop :=
  ∃ prec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Prop,
    (∀ x ∈ R, ¬ prec x x) ∧
    (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, prec x y → prec y z → prec x z) ∧
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → prec x y ∨ prec y x) ∧
    ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R,
      i ≠ j → j ≠ k → i ≠ k → prec i j →
      Compatible K i j → Compatible K j k →
      ∀ f ∈ ℱ, ¬ (f k = 0 ∧ 0 < f j ∧ f j < f i)

/-- A facet of a `d`-dimensional convex body `K ⊆ ℝ^d`: a proper nonempty exposed face of
affine dimension `d - 1`. -/
def IsFacet (K F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧ F ≠ K ∧
    (∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      IsSupportingSlack K f ∧ F = {x ∈ K | f x = 0}) ∧
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = d

/-- A facet slack of `K`: a supporting slack whose zero set on `K` is a facet of `K`. -/
def IsFacetSlack (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : Prop :=
  IsSupportingSlack K f ∧ IsFacet K {x ∈ K | f x = 0}

/-- A `d`-dimensional polytope `K` is `r`-level if every facet slack takes at most `r` values
on the vertices (`extremePoints`) of `K`. -/
def IsRLevelPolytope (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsPolytope K ∧ (interior K).Nonempty ∧
  ∀ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, IsFacetSlack K f →
    (f '' Set.extremePoints ℝ K).ncard ≤ r

/-- Closed neighborhood of `x` in the compatibility graph of `R`. -/
noncomputable def closedCompatNbhd (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  open scoped Classical in
  R.filter (fun y => y = x ∨ Compatible K x y)

/-- The compatibility graph of `R` is a disjoint union of cliques. -/
def IsDisjointUnionOfCliques (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ cls : EuclideanSpace ℝ (Fin d) → ℕ,
    ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (Compatible K x y ↔ cls x = cls y)

/-- A unit outward normal `u` of `K` at a target `x ∈ K`: `x ∈ K`, `‖u‖ = 1`, and
`⟨u, z⟩ ≤ ⟨u, x⟩` on `K`. -/
def IsUnitOutwardNormal (K : Set (EuclideanSpace ℝ (Fin d)))
    (x u : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ K ∧ ‖u‖ = 1 ∧ ∀ z ∈ K, inner ℝ u z ≤ inner ℝ u x

/-- A collection of vectors `U` is balanced if `0 ∈ conv U`. -/
def IsBalanced (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ U

end SlacksAndPolytopes

section DeficitAndWitnessGraph

variable {d : ℕ}

/-- Affine candidate slack `x ↦ ⟨u, x - k⟩` vanishing at `k`; supporting status is required
separately. -/
noncomputable def slackOfInwardNormal (k u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun x := inner ℝ u (x - k)
  linear := innerSL ℝ u
  map_vadd' x v :=
    ((congrArg (fun z => inner ℝ u (z - k)) (vadd_eq_add v x)).trans
      ((congrArg (inner ℝ u) (add_sub_assoc v x k)).trans
        (inner_add_right u v (x - k)))).trans
      (vadd_eq_add (inner ℝ u v) (inner ℝ u (x - k))).symm

/-- Valid compact families `D k` of inward normals of supporting slacks vanishing at `k ∈ R`
for Theorem 6.1: each `D k` is nonempty and compact, every `u ∈ D k` defines a supporting slack
vanishing at `k`, and for every `Y ⊆ R`, existence of a vector strictly positive on all `u ∈ D k`
(`k ∈ Y`) implies existence of a common light for `Y`. -/
def ValidDeficitFamilies (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : Finset (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ k ∈ R, (D k).Nonempty ∧ IsCompact (D k) ∧
    ∀ u ∈ D k, IsSupportingSlack K (slackOfInwardNormal k u)) ∧
  (∀ Y : Finset (EuclideanSpace ℝ (Fin d)), Y ⊆ R →
    (∃ v : EuclideanSpace ℝ (Fin d), ∀ k ∈ Y, ∀ u ∈ D k, 0 < inner ℝ u v) →
    ∃ w : EuclideanSpace ℝ (Fin d), ∀ k ∈ Y, Illuminates K w k)

/-- Violation function `d_k(v) = max {0, max_{u ∈ D k} (-⟨u, v⟩)}` of Section 6.2. -/
noncomputable def deficitViolation
    (D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (k v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (sSup ((fun u => -inner ℝ u v) '' D k))

/-- Preference relation of Section 6.2: at a common light `v` of distinct `i, j ∈ R`,
`i` is preferred to `j` with respect to families `D` and forbidden incompatible pairs `𝒩`. -/
def DeficitPreferred
    (R : Finset (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒩 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (v i j : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ k ∈ R,
    ((j, k) ∈ 𝒩 ∧ (i, k) ∉ 𝒩) ∨
    ((j, k) ∉ 𝒩 ∧ (i, k) ∉ 𝒩 ∧ 0 < deficitViolation D k v ∧
      ∀ u ∈ D k, -inner ℝ u v = deficitViolation D k v →
        0 < inner ℝ u (i - k) ∧ inner ℝ u (i - k) < inner ℝ u (j - k))

/-- A witness map at target `i` for reference list `Q` and point `t`: for each `q ∈ Q`,
a unit outward normal `u q` of `K` at `i` with `⟨u q, t - q⟩ ≥ 0`. -/
def IsWitnessMap (K : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (t i : EuclideanSpace ℝ (Fin d))
    (u : ↥Q → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ q : ↥Q, IsUnitOutwardNormal K i (u q) ∧ 0 ≤ inner ℝ (u q) (t - q.1)

/-- Combined margin tuple `(D_i(k), D_j(k))` indexed by `q ∈ Q` for Theorem 9.1. -/
noncomputable def combinedWitnessTuple
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (i j : EuclideanSpace ℝ (Fin d))
    (u_i u_j : ↥Q → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) : ↥Q → ℝ × ℝ :=
  fun q => (inner ℝ (u_i q) (i - k), inner ℝ (u_j q) (j - k))

/-- Set of minimal combined tuples among `{(D_i(k), D_j(k)) | k ∈ R}` (identical tuples counted
once as elements of `Set (↥Q → ℝ × ℝ)`). -/
noncomputable def minimalWitnessTuples
    (Q R : Finset (EuclideanSpace ℝ (Fin d)))
    (i j : EuclideanSpace ℝ (Fin d))
    (u_i u_j : ↥Q → EuclideanSpace ℝ (Fin d)) : Set (↥Q → ℝ × ℝ) :=
  let S : Set (↥Q → ℝ × ℝ) := combinedWitnessTuple Q i j u_i u_j '' (R : Set _)
  {τ ∈ S | ∀ τ' ∈ S,
    (∀ q : ↥Q, (τ' q).1 ≤ (τ q).1 ∧ (τ' q).2 ≤ (τ q).2) → τ' = τ}

/-- Adjacency on `W(t)` in Theorem 9.1: distinct `i, j ∈ W(t)` joined when some choices of
witnesses at `i` and `j` give at most two distinct minimal combined tuples over `k ∈ X \ Q`. -/
def WitnessAdj (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (t i j : EuclideanSpace ℝ (Fin d)) : Prop :=
  i ∈ missedSet K X Q t ∧ j ∈ missedSet K X Q t ∧ i ≠ j ∧
    ∃ (u_i u_j : ↥Q → EuclideanSpace ℝ (Fin d)),
      IsWitnessMap K Q t i u_i ∧ IsWitnessMap K Q t j u_j ∧
      (minimalWitnessTuples Q (X \ Q) i j u_i u_j).ncard ≤ 2

/-- Connectivity of the witness graph on `W(t)` in Theorem 9.1. -/
def WitnessGraphConnected (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i ∈ missedSet K X Q t, ∀ j ∈ missedSet K X Q t,
    Relation.ReflTransGen (WitnessAdj K X Q t) i j

end DeficitAndWitnessGraph

end HadwigerThreeClasses
