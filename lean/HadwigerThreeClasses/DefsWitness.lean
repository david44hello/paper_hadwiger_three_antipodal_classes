-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Non-Vacuity Witnesses for Core Definitions

Verifies on concrete examples (the unit square `[0, 1]^2` and its corners) that core predicates
in `HadwigerThreeClasses.Defs` (`IsConvexBody`, `IsParallelotope`, `Illuminates`, `Antipodal`,
`IsSupportingSlack`, `IsMaxOneOn`, `IsUnitOutwardNormal`, `IsBalanced`) are non-vacuous.
-/

@[expose] public section

namespace HadwigerThreeClasses.Witness

open scoped RealInnerProductSpace

/-- The unit square `[0, 1]^2` is a convex body in `ℝ^2`. -/
theorem unitCube_two_isConvexBody : IsConvexBody (unitCube 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
    constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  · have heq : unitCube 2 = (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [unitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Icc]
      rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  · refine ⟨WithLp.toLp 2 (fun _ : Fin 2 => (1 / 2 : ℝ)), ?_⟩
    rw [mem_interior]
    refine ⟨{x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}, ?_, ?_, ?_⟩
    · intro x hx i; exact ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    · have : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} =
          ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
        ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
    · intro i; simp; norm_num

/-- The unit square `[0, 1]^2` is a parallelotope. -/
theorem unitCube_two_isParallelotope : IsParallelotope (unitCube 2) :=
  ⟨AffineEquiv.refl ℝ _, by simp⟩

/-- The opposite vertices `(0, 0)` and `(1, 1)` of `[0, 1]^2` are antipodal. -/
theorem unitCube_two_antipodal_corners :
    Antipodal (unitCube 2)
      (WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℝ)))
      (WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))) := by
  refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
  refine ⟨(EuclideanSpace.proj (0 : Fin 2)).toLinearMap, fun z hz => ?_, ?_⟩
  · simpa using (hz 0)
  · simp

/-- The coordinate projection `x ↦ x 0` is a supporting slack of `[0, 1]^2` with maximum `1`. -/
theorem unitCube_two_coord_slack :
    let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2)).toAffineMap
    IsSupportingSlack (unitCube 2) f ∧ IsMaxOneOn (unitCube 2) f := by
  intro f
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h0
    have h1 := congrFun (congrArg DFunLike.coe h0) (WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)))
    simp [f] at h1
  · intro x hx; exact (hx 0).1
  · exact ⟨WithLp.toLp 2 (fun _ => 0), fun _ => ⟨le_rfl, zero_le_one⟩, by simp [f]⟩
  · intro x hx; exact (hx 0).2
  · exact ⟨WithLp.toLp 2 (fun _ => 1), fun _ => ⟨zero_le_one, le_rfl⟩, by simp [f]⟩

/-- The vector `(1, 1)` illuminates the corner `(0, 0)` of `[0, 1]^2`. -/
theorem unitCube_two_illuminates_origin :
    Illuminates (unitCube 2)
      (WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)))
      (WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℝ))) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  rw [mem_interior]
  refine ⟨{x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}, ?_, ?_, ?_⟩
  · intro x hx i; exact ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
  · have : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  · intro i; simp; norm_num

/-- The set `{e₀, -e₀}` is balanced and consists of unit outward normals of `[0, 1]^2`. -/
theorem unitCube_two_balanced_normals :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsBalanced ({e0, -e0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsUnitOutwardNormal (unitCube 2) (WithLp.toLp 2 (fun _ => (1 : ℝ))) e0 ∧
    IsUnitOutwardNormal (unitCube 2) (WithLp.toLp 2 (fun _ => (0 : ℝ))) (-e0) := by
  intro e0
  refine ⟨?_, ?_, ?_⟩
  · unfold IsBalanced
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ e0 (-e0) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp [smul_neg]
    exact (segment_subset_convexHull (by simp) (by simp)) hmem
  · refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by simp [e0], fun z hz => ?_⟩
    simp [e0, EuclideanSpace.inner_single_left]
    exact (hz 0).2
  · refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, by simp [e0], fun z hz => ?_⟩
    simp [e0, inner_neg_left, EuclideanSpace.inner_single_left]
    exact (hz 0).1

end HadwigerThreeClasses.Witness
