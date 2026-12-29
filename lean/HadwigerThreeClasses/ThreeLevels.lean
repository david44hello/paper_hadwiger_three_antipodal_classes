-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.GridLemmas
public import HadwigerThreeClasses.OrderThreeLevel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Three Units from Supporting Normals and Four-Level Polytopes (Section 8)

Proves Theorem 1.9 (`levels`):
- `theorem_1_9_balanced_proof`: balanced collection of unit outward normals taking at most
  three values on `X` with `m(X) ≥ 3` implies `V(X) ≥ 3`,
- `theorem_1_9_fourlevel_proof`: four-level polytope vertex subset with `m(X) ≥ 3` implies
  `V(X) ≥ 3`.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped Classical Pointwise

variable {d : ℕ}

section GridAndAlgebraHelpers

private lemma gridUnit_self {N : ℕ} (k : Fin N) : gridUnit k k = 1 := by
  simp [gridUnit]

private lemma gridUnit_ne {N : ℕ} {k l : Fin N} (h : l ≠ k) : gridUnit k l = 0 := by
  simp [gridUnit, h]

private lemma gridPoint_add_unit {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N → ℤ) (k : Fin N) :
    gridPoint w x (n + gridUnit k) = gridPoint w x n + x k := by
  simp only [gridPoint, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single k]
  · simp [gridUnit]
  · intro l _ hlk
    simp [gridUnit, hlk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma gridPoint_sub_unit {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N → ℤ) (k : Fin N) :
    gridPoint w x (n - gridUnit k) = gridPoint w x n - x k := by
  have h := gridPoint_add_unit w x (n - gridUnit k) k
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private lemma gridPoint_add {N : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (n m : Fin N → ℤ) :
    gridPoint w x (n + m) = gridPoint w x n + ∑ k : Fin N, (m k : ℝ) • x k := by
  simp [gridPoint, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib, add_assoc]

private def cross3 {R : Type*} [CommRing R] (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) +
    a 1 * (b 2 * c 0 - b 0 * c 2) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

private lemma cross3_sub_mul {R : Type*} [CommRing R] (F H : Fin 3 → R) (P : R) :
    cross3 F (fun j => H j - P * F j) = cross3 F H := by
  ext a
  fin_cases a <;> simp [cross3] <;> ring

private lemma dot_cross3_self {R : Type*} [CommRing R] (F H : Fin 3 → R) :
    F 0 * cross3 F H 0 + F 1 * cross3 F H 1 + F 2 * cross3 F H 2 = 0 := by
  simp [cross3]
  ring

private lemma cross3_add_right {R : Type*} [CommRing R] (F H₁ H₂ : Fin 3 → R) :
    cross3 F (fun j => H₁ j + H₂ j) = fun j => cross3 F H₁ j + cross3 F H₂ j := by
  ext a
  fin_cases a <;> simp [cross3] <;> ring

private def vanderCol {N : ℕ} (k : Fin N) : Fin 3 → ℝ :=
  ![1, (k.1 : ℝ), ((k.1 : ℝ)) ^ 2]

private lemma det3_vanderCol {N : ℕ} (a b c : Fin N) :
    det3 (vanderCol a) (vanderCol b) (vanderCol c) =
      ((b.1 : ℝ) - (a.1 : ℝ)) * ((c.1 : ℝ) - (a.1 : ℝ)) * ((c.1 : ℝ) - (b.1 : ℝ)) := by
  simp [det3, vanderCol]
  ring

private lemma sub_val_ne_zero {N : ℕ} {a b : Fin N} (h : a ≠ b) :
    (b.1 : ℝ) - (a.1 : ℝ) ≠ 0 := by
  intro heq
  have h1 : (b.1 : ℝ) = (a.1 : ℝ) := sub_eq_zero.mp heq
  exact h (Fin.ext (Nat.cast_injective h1).symm)

private lemma det3_vanderCol_ne_zero {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det3 (vanderCol a) (vanderCol b) (vanderCol c) ≠ 0 := by
  rw [det3_vanderCol]
  exact mul_ne_zero (mul_ne_zero (sub_val_ne_zero hab) (sub_val_ne_zero hac)) (sub_val_ne_zero hbc)

private lemma linearIndependent_vanderCol {N : ℕ} (S : Finset (Fin N)) (hS : S.card = 3) :
    LinearIndependent ℝ (fun k : ↥S => vanderCol k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  let g' : Fin N → ℝ := fun k => if hk : k ∈ ({a, b, c} : Finset (Fin N)) then g ⟨k, hk⟩ else 0
  have hsum : g' a • vanderCol a + g' b • vanderCol b + g' c • vanderCol c = 0 := by
    have h1 : ∑ k ∈ ({a, b, c} : Finset (Fin N)), g' k • vanderCol k = 0 := by
      rw [← Finset.sum_coe_sort ({a, b, c} : Finset (Fin N)) (fun k => g' k • vanderCol k)]
      refine (Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_).trans hg
      dsimp only [g']; rw [dif_pos hk]
    have habc : a ∉ ({b, c} : Finset (Fin N)) := by simp [hab, hac]
    rw [Finset.sum_insert habc, Finset.sum_pair hbc, ← add_assoc] at h1
    exact h1
  have h0 : g' a + g' b + g' c = 0 := by
    simpa [vanderCol] using congr_fun hsum 0
  have h1 : g' a * (a.1 : ℝ) + g' b * (b.1 : ℝ) + g' c * (c.1 : ℝ) = 0 := by
    simpa [vanderCol] using congr_fun hsum 1
  have h2 : g' a * (a.1 : ℝ) ^ 2 + g' b * (b.1 : ℝ) ^ 2 + g' c * (c.1 : ℝ) ^ 2 = 0 := by
    simpa [vanderCol] using congr_fun hsum 2
  have hdet_a : det3 (vanderCol a) (vanderCol b) (vanderCol c) ≠ 0 :=
    det3_vanderCol_ne_zero hab hac hbc
  have hdet_b : det3 (vanderCol b) (vanderCol c) (vanderCol a) ≠ 0 :=
    det3_vanderCol_ne_zero hbc hab.symm hac.symm
  have hdet_c : det3 (vanderCol c) (vanderCol a) (vanderCol b) ≠ 0 :=
    det3_vanderCol_ne_zero hac.symm hbc.symm hab
  have hga : g' a = 0 := by
    have hid : g' a * det3 (vanderCol a) (vanderCol b) (vanderCol c) =
        (g' a + g' b + g' c) * ((b.1 : ℝ) * (c.1 : ℝ) ^ 2 - (b.1 : ℝ) ^ 2 * (c.1 : ℝ)) +
        (g' a * (a.1 : ℝ) + g' b * (b.1 : ℝ) + g' c * (c.1 : ℝ)) *
          ((b.1 : ℝ) ^ 2 - (c.1 : ℝ) ^ 2) +
        (g' a * (a.1 : ℝ) ^ 2 + g' b * (b.1 : ℝ) ^ 2 + g' c * (c.1 : ℝ) ^ 2) *
          ((c.1 : ℝ) - (b.1 : ℝ)) := by
      simp [det3, vanderCol]; ring
    rw [h0, h1, h2] at hid
    simp only [zero_mul, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right hdet_a
  have hgb : g' b = 0 := by
    have hid : g' b * det3 (vanderCol b) (vanderCol c) (vanderCol a) =
        (g' a + g' b + g' c) * ((c.1 : ℝ) * (a.1 : ℝ) ^ 2 - (c.1 : ℝ) ^ 2 * (a.1 : ℝ)) +
        (g' a * (a.1 : ℝ) + g' b * (b.1 : ℝ) + g' c * (c.1 : ℝ)) *
          ((c.1 : ℝ) ^ 2 - (a.1 : ℝ) ^ 2) +
        (g' a * (a.1 : ℝ) ^ 2 + g' b * (b.1 : ℝ) ^ 2 + g' c * (c.1 : ℝ) ^ 2) *
          ((a.1 : ℝ) - (c.1 : ℝ)) := by
      simp [det3, vanderCol]; ring
    rw [h0, h1, h2] at hid
    simp only [zero_mul, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right hdet_b
  have hgc : g' c = 0 := by
    have hid : g' c * det3 (vanderCol c) (vanderCol a) (vanderCol b) =
        (g' a + g' b + g' c) * ((a.1 : ℝ) * (b.1 : ℝ) ^ 2 - (a.1 : ℝ) ^ 2 * (b.1 : ℝ)) +
        (g' a * (a.1 : ℝ) + g' b * (b.1 : ℝ) + g' c * (c.1 : ℝ)) *
          ((a.1 : ℝ) ^ 2 - (b.1 : ℝ) ^ 2) +
        (g' a * (a.1 : ℝ) ^ 2 + g' b * (b.1 : ℝ) ^ 2 + g' c * (c.1 : ℝ) ^ 2) *
          ((b.1 : ℝ) - (a.1 : ℝ)) := by
      simp [det3, vanderCol]; ring
    rw [h0, h1, h2] at hid
    simp only [zero_mul, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right hdet_c
  rintro ⟨k, hk⟩
  have hgk : g' k = g ⟨k, hk⟩ := dif_pos hk
  rw [← hgk]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact hga
  · exact hgb
  · exact hgc

private noncomputable def invMat3 (m₀ m₁ m₂ : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  let D := det3 m₀ m₁ m₂
  ![fun j => D⁻¹ * cross3 m₁ m₂ j,
    fun j => D⁻¹ * cross3 m₂ m₀ j,
    fun j => D⁻¹ * cross3 m₀ m₁ j]

private lemma invMat3_mul_cols {m₀ m₁ m₂ : Fin 3 → ℝ} (hD : det3 m₀ m₁ m₂ ≠ 0)
    (a b : Fin 3) :
    ∑ j : Fin 3, invMat3 m₀ m₁ m₂ a j * (![m₀, m₁, m₂] b) j = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp only [invMat3, cross3, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
  · trans ((det3 m₀ m₁ m₂)⁻¹ * det3 m₀ m₁ m₂)
    · simp only [det3]; ring
    · exact inv_mul_cancel₀ hD
  · ring
  · ring
  · ring
  · trans ((det3 m₀ m₁ m₂)⁻¹ * det3 m₀ m₁ m₂)
    · simp only [det3]; ring
    · exact inv_mul_cancel₀ hD
  · ring
  · ring
  · ring
  · trans ((det3 m₀ m₁ m₂)⁻¹ * det3 m₀ m₁ m₂)
    · simp only [det3]; ring
    · exact inv_mul_cancel₀ hD

private lemma cols_mul_invMat3 {m₀ m₁ m₂ : Fin 3 → ℝ} (hD : det3 m₀ m₁ m₂ ≠ 0)
    (i j : Fin 3) :
    ∑ a : Fin 3, (![m₀, m₁, m₂] a) i * invMat3 m₀ m₁ m₂ a j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [invMat3, cross3, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
  · trans ((det3 m₀ m₁ m₂)⁻¹ * det3 m₀ m₁ m₂)
    · simp only [det3]; ring
    · exact inv_mul_cancel₀ hD
  · ring
  · ring
  · ring
  · trans ((det3 m₀ m₁ m₂)⁻¹ * det3 m₀ m₁ m₂)
    · simp only [det3]; ring
    · exact inv_mul_cancel₀ hD
  · ring
  · ring
  · ring
  · trans ((det3 m₀ m₁ m₂)⁻¹ * det3 m₀ m₁ m₂)
    · simp only [det3]; ring
    · exact inv_mul_cancel₀ hD

end GridAndAlgebraHelpers

section LaurentPolynomialHelpers

private abbrev Laurent (N : ℕ) := AddMonoidAlgebra ℝ (Fin N → ℤ)

private noncomputable def cL {N : ℕ} (r : ℝ) : Laurent N :=
  AddMonoidAlgebra.single 0 r

private noncomputable def lVar {N : ℕ} (k : Fin N) : Laurent N :=
  AddMonoidAlgebra.single (gridUnit k) 1

private noncomputable def lInvVar {N : ℕ} (k : Fin N) : Laurent N :=
  AddMonoidAlgebra.single (-gridUnit k) 1

private lemma cL_zero {N : ℕ} : (cL 0 : Laurent N) = 0 := by
  ext n; simp [cL]

private lemma cL_one {N : ℕ} : (cL 1 : Laurent N) = 1 := rfl

private lemma cL_add {N : ℕ} (a b : ℝ) : (cL (a + b) : Laurent N) = cL a + cL b := by
  simp [cL, AddMonoidAlgebra.single_add]

private lemma cL_sub {N : ℕ} (a b : ℝ) : (cL (a - b) : Laurent N) = cL a - cL b := by
  simp [cL]

private lemma cL_neg {N : ℕ} (a : ℝ) : (cL (-a) : Laurent N) = -cL a := by
  simp [cL]

private lemma cL_mul {N : ℕ} (a b : ℝ) : (cL (a * b) : Laurent N) = cL a * cL b := by
  simp [cL]

private lemma cL_mul_single {N : ℕ} (a b : ℝ) (n : Fin N → ℤ) :
    (cL a : Laurent N) * AddMonoidAlgebra.single n b = AddMonoidAlgebra.single n (a * b) := by
  simp [cL]

private lemma coeff_cL_mul {N : ℕ} (r : ℝ) (P : Laurent N) (n : Fin N → ℤ) :
    (cL r * P).coeff n = r * P.coeff n := by
  simp [cL]

private lemma lVar_mul_lInvVar {N : ℕ} (k : Fin N) :
    lVar k * lInvVar k = (1 : Laurent N) := by
  change lVar k * lInvVar k = AddMonoidAlgebra.single 0 1
  simp [lVar, lInvVar]

private lemma lInvVar_mul_lVar {N : ℕ} (k : Fin N) :
    lInvVar k * lVar k = (1 : Laurent N) := by
  rw [mul_comm, lVar_mul_lInvVar]

private lemma lVar_ne_zero {N : ℕ} (k : Fin N) : (lVar k : Laurent N) ≠ 0 := by
  intro h
  have hc := congr_arg (fun p : Laurent N => p.coeff (gridUnit k)) h
  simp [lVar] at hc

private lemma coeff_lVar_mul {N : ℕ} (k : Fin N) (P : Laurent N) (n : Fin N → ℤ) :
    (lVar k * P).coeff n = P.coeff (n - gridUnit k) := by
  simp [lVar, neg_add_eq_sub]

private lemma coeff_mul_lVar {N : ℕ} (P : Laurent N) (k : Fin N) (n : Fin N → ℤ) :
    (P * lVar k).coeff n = P.coeff (n - gridUnit k) := by
  simp [lVar, sub_eq_add_neg]

private lemma coeff_lInvVar_mul {N : ℕ} (k : Fin N) (P : Laurent N) (n : Fin N → ℤ) :
    (lInvVar k * P).coeff n = P.coeff (n + gridUnit k) := by
  simp [lInvVar, add_comm]

private lemma coeff_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Laurent N)
    (n : Fin N → ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mem_support_add {N : ℕ} {A B : Laurent N} {n : Fin N → ℤ}
    (hn : n ∈ (A + B).coeff.support) :
    n ∈ A.coeff.support ∨ n ∈ B.coeff.support := by
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hn ⊢
  by_contra! h
  rw [h.1, h.2, add_zero] at hn
  exact hn rfl

private lemma mem_support_sub {N : ℕ} {A B : Laurent N} {n : Fin N → ℤ}
    (hn : n ∈ (A - B).coeff.support) :
    n ∈ A.coeff.support ∨ n ∈ B.coeff.support := by
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hn ⊢
  by_contra! h
  rw [h.1, h.2, sub_zero] at hn
  exact hn rfl

private lemma mem_support_neg {N : ℕ} {A : Laurent N} {n : Fin N → ℤ} :
    n ∈ (-A).coeff.support ↔ n ∈ A.coeff.support := by
  simp [Finsupp.mem_support_iff]

private lemma mem_support_mul {N : ℕ} {A B : Laurent N} {n : Fin N → ℤ}
    (hn : n ∈ (A * B).coeff.support) :
    ∃ a ∈ A.coeff.support, ∃ b ∈ B.coeff.support, a + b = n := by
  exact Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset A B hn)

private lemma mem_support_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Laurent N)
    {n : Fin N → ℤ} (hn : n ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, n ∈ (f i).coeff.support := by
  rw [Finsupp.mem_support_iff, coeff_sum_apply] at hn
  by_contra! h
  apply hn
  exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (h i hi)

private noncomputable def lFilter {N : ℕ} (P : Laurent N) (p : (Fin N → ℤ) → Prop) : Laurent N :=
  ∑ n ∈ P.coeff.support.filter p, AddMonoidAlgebra.single n (P.coeff n)

private lemma coeff_lFilter_of_pos {N : ℕ} (P : Laurent N) (p : (Fin N → ℤ) → Prop)
    {n : Fin N → ℤ} (hn : p n) :
    (lFilter P p).coeff n = P.coeff n := by
  rw [lFilter, coeff_sum_apply]
  by_cases hmem : n ∈ P.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [Finsupp.single_apply, hbn.symm]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hmem, hn⟩) hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b ≠ n := fun h => hmem (h ▸ (Finset.mem_filter.mp hb).1)
    simp [Finsupp.single_apply, hbn]

private lemma coeff_lFilter_of_neg {N : ℕ} (P : Laurent N) (p : (Fin N → ℤ) → Prop)
    {n : Fin N → ℤ} (hn : ¬ p n) :
    (lFilter P p).coeff n = 0 := by
  rw [lFilter, coeff_sum_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hbn : b ≠ n := fun h => hn (h ▸ (Finset.mem_filter.mp hb).2)
  simp [Finsupp.single_apply, hbn]

private lemma mem_support_lFilter {N : ℕ} (P : Laurent N) (p : (Fin N → ℤ) → Prop)
    {n : Fin N → ℤ} :
    n ∈ (lFilter P p).coeff.support ↔ n ∈ P.coeff.support ∧ p n := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases hp : p n
  · simp [coeff_lFilter_of_pos P p hp, hp]
  · simp [coeff_lFilter_of_neg P p hp, hp]

private lemma lFilter_add_not {N : ℕ} (P : Laurent N) (p : (Fin N → ℤ) → Prop) :
    lFilter P p + lFilter P (fun n => ¬ p n) = P := by
  ext n
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  by_cases hp : p n
  · rw [coeff_lFilter_of_pos P p hp, coeff_lFilter_of_neg P (fun m => ¬ p m) (not_not.mpr hp),
      add_zero]
  · rw [coeff_lFilter_of_neg P p hp, coeff_lFilter_of_pos P (fun m => ¬ p m) hp, zero_add]

private noncomputable def mulMat {N : ℕ} (M : Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Laurent N) :
    Fin 3 → Laurent N :=
  fun j => ∑ b : Fin 3, cL (M j b) * A b

private noncomputable def mulMatT {N : ℕ} (M : Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Laurent N) :
    Fin 3 → Laurent N :=
  fun a => ∑ j : Fin 3, cL (M j a) * A j

private lemma mulMatT_cross3_mulMat {N : ℕ} (M : Fin 3 → Fin 3 → ℝ)
    (A B : Fin 3 → Laurent N) (a : Fin 3) :
    mulMatT M (cross3 (mulMat M A) (mulMat M B)) a =
      cL (det3 (fun j => M j 0) (fun j => M j 1) (fun j => M j 2)) * cross3 A B a := by
  fin_cases a <;>
    simp only [mulMatT, mulMat, cross3, det3, Fin.sum_univ_three, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cL_add, cL_sub, cL_mul] <;>
    ring

private lemma slice_div {N : ℕ} (k₀ : Fin N) (S : Laurent N)
    (hS : ∀ n ∈ S.coeff.support, n k₀ = 0) (m₀ : ℤ) :
    ∀ (deg : ℕ) (P : Laurent N),
      (∀ n ∈ P.coeff.support, m₀ ≤ n k₀ ∧ n k₀ ≤ m₀ + (deg : ℤ)) →
      ∃ Q R : Laurent N, P = (lVar k₀ + S) * Q + R ∧
        ∀ n ∈ R.coeff.support, n k₀ = m₀
  | 0, P, hP => by
      refine ⟨0, P, by simp, fun n hn => ?_⟩
      have hb := hP n hn
      omega
  | deg + 1, P, hP => by
      let topVal : ℤ := m₀ + ((deg : ℤ) + 1)
      let P_top := lFilter P (fun n => n k₀ = topVal)
      let P_low := lFilter P (fun n => ¬ n k₀ = topVal)
      have hsplit : P_top + P_low = P := lFilter_add_not P _
      let Q₁ : Laurent N := lInvVar k₀ * P_top
      have hvarQ₁ : lVar k₀ * Q₁ = P_top := by
        dsimp only [Q₁]
        rw [← mul_assoc, lVar_mul_lInvVar, one_mul]
      have hQ₁_supp : ∀ n ∈ Q₁.coeff.support, n k₀ = m₀ + (deg : ℤ) := by
        intro n hn
        rw [Finsupp.mem_support_iff, coeff_lInvVar_mul] at hn
        have hmem : n + gridUnit k₀ ∈ P_top.coeff.support := Finsupp.mem_support_iff.mpr hn
        have htop := (mem_support_lFilter P _).mp hmem
        have hk : (n + gridUnit k₀) k₀ = n k₀ + 1 := by simp [gridUnit_self]
        dsimp only [topVal] at htop
        omega
      let P' : Laurent N := P_low - S * Q₁
      have hP'_supp : ∀ n ∈ P'.coeff.support, m₀ ≤ n k₀ ∧ n k₀ ≤ m₀ + (deg : ℤ) := by
        intro n hn
        rcases mem_support_sub hn with hlow | hsq
        · obtain ⟨hnP, hne⟩ := (mem_support_lFilter P _).mp hlow
          have hb := hP n hnP
          dsimp only [topVal] at hne
          push_cast at hb
          omega
        · obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul hsq
          have ha0 := hS a ha
          have hb0 := hQ₁_supp b hb
          simp only [Pi.add_apply, ha0, hb0]
          omega
      obtain ⟨Q₂, R, hP', hR⟩ := slice_div k₀ S hS m₀ deg P' hP'_supp
      refine ⟨Q₁ + Q₂, R, ?_, hR⟩
      have h1 : P = P_top + (P' + S * Q₁) := by
        dsimp only [P']
        rw [sub_add_cancel, hsplit]
      rw [h1, ← hvarQ₁, hP']
      ring

private lemma exists_common_slice_bounds {N : ℕ} (k₀ : Fin N) (A B : Laurent N) :
    ∃ (m₀ : ℤ) (deg : ℕ),
      (∀ n ∈ A.coeff.support, m₀ ≤ n k₀ ∧ n k₀ ≤ m₀ + (deg : ℤ)) ∧
      (∀ n ∈ B.coeff.support, m₀ ≤ n k₀ ∧ n k₀ ≤ m₀ + (deg : ℤ)) := by
  let U := A.coeff.support ∪ B.coeff.support
  by_cases hU : U.Nonempty
  · let m₀ : ℤ := U.inf' hU (fun n => n k₀)
    let M₀ : ℤ := U.sup' hU (fun n => n k₀)
    refine ⟨m₀, (M₀ - m₀).toNat, ?_, ?_⟩
    · intro n hn
      have hnU : n ∈ U := Finset.mem_union_left _ hn
      have hle1 : m₀ ≤ n k₀ := Finset.inf'_le _ hnU
      have hle2 : n k₀ ≤ M₀ := Finset.le_sup' (fun m => m k₀) hnU
      omega
    · intro n hn
      have hnU : n ∈ U := Finset.mem_union_right _ hn
      have hle1 : m₀ ≤ n k₀ := Finset.inf'_le _ hnU
      have hle2 : n k₀ ≤ M₀ := Finset.le_sup' (fun m => m k₀) hnU
      omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hU
    refine ⟨0, 0, ?_, ?_⟩
    · intro n hn; rw [hU.1] at hn; simp at hn
    · intro n hn; rw [hU.2] at hn; simp at hn

private lemma eq_zero_of_mul_on_slice {N : ℕ} (k₀ : Fin N) (S : Laurent N)
    (hS : ∀ n ∈ S.coeff.support, n k₀ = 0) (hSne : S ≠ 0) (m₀ : ℤ) (Y : Laurent N)
    (hY : ∀ n ∈ ((lVar k₀ + S) * Y).coeff.support, n k₀ = m₀) :
    Y = 0 := by
  by_contra hYne_zero
  have hYne : Y.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hYne_zero)
  let M_max : ℤ := Y.coeff.support.sup' hYne (fun n => n k₀)
  let M_min : ℤ := Y.coeff.support.inf' hYne (fun n => n k₀)
  have hmin_le_max : M_min ≤ M_max := by
    obtain ⟨n₀, hn₀⟩ := hYne
    exact (Finset.inf'_le _ hn₀).trans (Finset.le_sup' (fun m => m k₀) hn₀)
  -- Upper slice gives M_max + 1 = m₀
  let Y_max := lFilter Y (fun n => n k₀ = M_max)
  let Y_below := lFilter Y (fun n => ¬ n k₀ = M_max)
  have hsplit_max : Y_max + Y_below = Y := lFilter_add_not Y _
  have hYmax_ne : Y_max ≠ 0 := by
    obtain ⟨n₁, hn₁, heq₁⟩ := Finset.exists_mem_eq_sup' hYne (fun n => n k₀)
    intro h0
    have hc := congr_arg (fun p : Laurent N => p.coeff n₁) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [coeff_lFilter_of_pos Y _ heq₁.symm] at hc
    exact Finsupp.mem_support_iff.mp hn₁ hc
  have hprod_max_ne : lVar k₀ * Y_max ≠ 0 := mul_ne_zero (lVar_ne_zero k₀) hYmax_ne
  obtain ⟨n_hi, hn_hi⟩ := Finsupp.support_nonempty_iff.mpr
    (AddMonoidAlgebra.coeff_eq_zero.not.mpr hprod_max_ne)
  have hn_hi_coord : n_hi k₀ = M_max + 1 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul hn_hi
    have ha' : a = gridUnit k₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    have hb' : b k₀ = M_max := ((mem_support_lFilter Y _).mp hb).2
    simp [ha', gridUnit_self, hb', add_comm]
  have hrest_hi : (lVar k₀ * Y_below + S * Y).coeff n_hi = 0 := by
    by_contra hnz
    rcases mem_support_add (Finsupp.mem_support_iff.mpr hnz) with h1 | h2
    · obtain ⟨a, ha, b, hb, heq⟩ := mem_support_mul h1
      have ha' : a = gridUnit k₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
      obtain ⟨hbY, hbne⟩ := (mem_support_lFilter Y _).mp hb
      have hble : b k₀ ≤ M_max := Finset.le_sup' (fun m => m k₀) hbY
      have hcoord : n_hi k₀ = 1 + b k₀ := by rw [← heq]; simp [ha', gridUnit_self]
      omega
    · obtain ⟨a, ha, b, hb, heq⟩ := mem_support_mul h2
      have ha0 := hS a ha
      have hble : b k₀ ≤ M_max := Finset.le_sup' (fun m => m k₀) hb
      have hcoord : n_hi k₀ = b k₀ := by rw [← heq]; simp [ha0]
      omega
  have hhi_in : n_hi ∈ ((lVar k₀ + S) * Y).coeff.support := by
    have hexp : (lVar k₀ + S) * Y = lVar k₀ * Y_max + (lVar k₀ * Y_below + S * Y) := by
      calc
        (lVar k₀ + S) * Y = lVar k₀ * Y + S * Y := add_mul _ _ _
        _ = lVar k₀ * (Y_max + Y_below) + S * Y := by rw [hsplit_max]
        _ = lVar k₀ * Y_max + (lVar k₀ * Y_below + S * Y) := by ring
    rw [Finsupp.mem_support_iff, hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hrest_hi, add_zero]
    exact Finsupp.mem_support_iff.mp hn_hi
  have hm₀_hi : M_max + 1 = m₀ := hn_hi_coord.symm.trans (hY n_hi hhi_in)
  -- Lower slice gives M_min = m₀
  let Y_min := lFilter Y (fun n => n k₀ = M_min)
  let Y_above := lFilter Y (fun n => ¬ n k₀ = M_min)
  have hsplit_min : Y_min + Y_above = Y := lFilter_add_not Y _
  have hYmin_ne : Y_min ≠ 0 := by
    obtain ⟨n₂, hn₂, heq₂⟩ := Finset.exists_mem_eq_inf' hYne (fun n => n k₀)
    intro h0
    have hc := congr_arg (fun p : Laurent N => p.coeff n₂) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [coeff_lFilter_of_pos Y _ heq₂.symm] at hc
    exact Finsupp.mem_support_iff.mp hn₂ hc
  have hprod_min_ne : S * Y_min ≠ 0 := mul_ne_zero hSne hYmin_ne
  obtain ⟨n_lo, hn_lo⟩ := Finsupp.support_nonempty_iff.mpr
    (AddMonoidAlgebra.coeff_eq_zero.not.mpr hprod_min_ne)
  have hn_lo_coord : n_lo k₀ = M_min := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul hn_lo
    have ha0 := hS a ha
    have hb' : b k₀ = M_min := ((mem_support_lFilter Y _).mp hb).2
    simp [ha0, hb']
  have hrest_lo : (lVar k₀ * Y + S * Y_above).coeff n_lo = 0 := by
    by_contra hnz
    rcases mem_support_add (Finsupp.mem_support_iff.mpr hnz) with h1 | h2
    · obtain ⟨a, ha, b, hb, heq⟩ := mem_support_mul h1
      have ha' : a = gridUnit k₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
      have hbge : M_min ≤ b k₀ := Finset.inf'_le _ hb
      have hcoord : n_lo k₀ = 1 + b k₀ := by rw [← heq]; simp [ha', gridUnit_self]
      omega
    · obtain ⟨a, ha, b, hb, heq⟩ := mem_support_mul h2
      have ha0 := hS a ha
      obtain ⟨hbY, hbne⟩ := (mem_support_lFilter Y _).mp hb
      have hbge : M_min ≤ b k₀ := Finset.inf'_le _ hbY
      have hcoord : n_lo k₀ = b k₀ := by rw [← heq]; simp [ha0]
      omega
  have hlo_in : n_lo ∈ ((lVar k₀ + S) * Y).coeff.support := by
    have hexp : (lVar k₀ + S) * Y = S * Y_min + (lVar k₀ * Y + S * Y_above) := by
      calc
        (lVar k₀ + S) * Y = lVar k₀ * Y + S * Y := add_mul _ _ _
        _ = lVar k₀ * Y + S * (Y_min + Y_above) := by rw [hsplit_min]
        _ = S * Y_min + (lVar k₀ * Y + S * Y_above) := by ring
    rw [Finsupp.mem_support_iff, hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hrest_lo, add_zero]
    exact Finsupp.mem_support_iff.mp hn_lo
  have hm₀_lo : M_min = m₀ := hn_lo_coord.symm.trans (hY n_lo hlo_in)
  omega

private lemma laurent_cross_factor_norm {N : ℕ} {k₀ k₁ k₂ : Fin N}
    (hk₀₁ : k₀ ≠ k₁) (hk₀₂ : k₀ ≠ k₂) (hk₁₂ : k₁ ≠ k₂)
    (S₀ S₁ S₂ : Laurent N)
    (hS₀ : ∀ n ∈ S₀.coeff.support, n k₀ = 0 ∧ n k₁ = 0 ∧ n k₂ = 0)
    (hS₁ : ∀ n ∈ S₁.coeff.support, n k₀ = 0 ∧ n k₁ = 0 ∧ n k₂ = 0)
    (hS₂ : ∀ n ∈ S₂.coeff.support, n k₀ = 0 ∧ n k₁ = 0 ∧ n k₂ = 0)
    (G' : Fin 3 → Laurent N)
    (hdot : (lVar k₀ + S₀) * G' 0 + (lVar k₁ + S₁) * G' 1 + (lVar k₂ + S₂) * G' 2 = 0) :
    let F' : Fin 3 → Laurent N := ![lVar k₀ + S₀, lVar k₁ + S₁, lVar k₂ + S₂]
    ∃ H' : Fin 3 → Laurent N, G' = cross3 F' H' := by
  intro F'
  by_cases hS₀_zero : S₀ = 0
  · refine ⟨![0, lInvVar k₀ * G' 2, -(lInvVar k₀ * G' 1)], ?_⟩
    have hF0 : F' 0 = lVar k₀ := by simp [F', hS₀_zero]
    have hrel : F' 1 * G' 1 + F' 2 * G' 2 = -(lVar k₀ * G' 0) := by
      have hd : lVar k₀ * G' 0 + (F' 1 * G' 1 + F' 2 * G' 2) = 0 := by
        simpa [F', hS₀_zero, add_assoc] using hdot
      exact eq_neg_of_add_eq_zero_right hd
    ext a : 1
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc
        G' 0 = (lInvVar k₀ * lVar k₀) * G' 0 := by rw [lInvVar_mul_lVar, one_mul]
        _ = -(lInvVar k₀ * -(lVar k₀ * G' 0)) := by ring
        _ = -(lInvVar k₀ * (F' 1 * G' 1 + F' 2 * G' 2)) := by rw [hrel]
        _ = F' 1 * -(lInvVar k₀ * G' 1) - F' 2 * (lInvVar k₀ * G' 2) := by ring
    · simp only [Fin.mk_one, Fin.isValue, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hF0]
      calc
        G' 1 = (lVar k₀ * lInvVar k₀) * G' 1 := by rw [lVar_mul_lInvVar, one_mul]
        _ = F' 2 * 0 - lVar k₀ * -(lInvVar k₀ * G' 1) := by ring
    · simp only [Fin.reduceFinMk, Fin.isValue, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hF0]
      calc
        G' 2 = (lVar k₀ * lInvVar k₀) * G' 2 := by rw [lVar_mul_lInvVar, one_mul]
        _ = lVar k₀ * (lInvVar k₀ * G' 2) - F' 1 * 0 := by ring
  · obtain ⟨m₀, deg, hb1, hb2⟩ := exists_common_slice_bounds k₀ (G' 1) (G' 2)
    obtain ⟨Q₁, R₁, hG1, hR1⟩ := slice_div k₀ S₀ (fun n hn => (hS₀ n hn).1) m₀ deg (G' 1) hb1
    obtain ⟨Q₂, R₂, hG2, hR2⟩ := slice_div k₀ S₀ (fun n hn => (hS₀ n hn).1) m₀ deg (G' 2) hb2
    let H₁ : Fin 3 → Laurent N := ![0, Q₂, -Q₁]
    let G'' : Fin 3 → Laurent N := fun j => G' j - cross3 F' H₁ j
    have hG''1 : G'' 1 = R₁ := by
      dsimp only [G'', F', H₁, cross3]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hG1]; ring
    have hG''2 : G'' 2 = R₂ := by
      dsimp only [G'', F', H₁, cross3]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hG2]; ring
    have hdot'' : F' 0 * G'' 0 + F' 1 * R₁ + F' 2 * R₂ = 0 := by
      rw [← hG''1, ← hG''2]
      have hc := dot_cross3_self F' H₁
      have hd : F' 0 * G' 0 + F' 1 * G' 1 + F' 2 * G' 2 = 0 := hdot
      dsimp only [G'']
      linear_combination hd - hc
    have hF1_k0 : ∀ n ∈ (F' 1).coeff.support, n k₀ = 0 := by
      intro n hn
      rcases mem_support_add hn with hv | hs
      · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
        rw [heq]; exact gridUnit_ne hk₀₁
      · exact (hS₁ n hs).1
    have hF2_k0 : ∀ n ∈ (F' 2).coeff.support, n k₀ = 0 := by
      intro n hn
      rcases mem_support_add hn with hv | hs
      · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
        rw [heq]; exact gridUnit_ne hk₀₂
      · exact (hS₂ n hs).1
    have hG''0 : G'' 0 = 0 := by
      refine eq_zero_of_mul_on_slice k₀ S₀ (fun n hn => (hS₀ n hn).1) hS₀_zero m₀ (G'' 0) ?_
      intro n hn
      have heq : (lVar k₀ + S₀) * G'' 0 = -(F' 1 * R₁ + F' 2 * R₂) := by
        have hF0 : F' 0 = lVar k₀ + S₀ := rfl
        rw [← hF0]
        linear_combination hdot''
      rw [heq, mem_support_neg] at hn
      rcases mem_support_add hn with h1 | h2
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul h1
        simp [hF1_k0 a ha, hR1 b hb]
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul h2
        simp [hF2_k0 a ha, hR2 b hb]
    have hR12 : F' 1 * R₁ + F' 2 * R₂ = 0 := by
      simpa [hG''0] using hdot''
    by_cases hS₁_zero : S₁ = 0
    · let P : Laurent N := -(lInvVar k₁ * R₂)
      let H₂ : Fin 3 → Laurent N := ![P, 0, 0]
      have hF1 : F' 1 = lVar k₁ := by simp [F', hS₁_zero]
      have hR1_eq : R₁ = F' 2 * P := by
        have hrel : lVar k₁ * R₁ = -(F' 2 * R₂) := by
          rw [hF1] at hR12
          exact eq_neg_of_add_eq_zero_left hR12
        calc
          R₁ = lInvVar k₁ * (lVar k₁ * R₁) := by rw [← mul_assoc, lInvVar_mul_lVar, one_mul]
          _ = lInvVar k₁ * -(F' 2 * R₂) := by rw [hrel]
          _ = F' 2 * P := by dsimp only [P]; ring
      have hR2_eq : R₂ = -(F' 1 * P) := by
        rw [hF1]
        dsimp only [P]
        calc
          R₂ = (lVar k₁ * lInvVar k₁) * R₂ := by rw [lVar_mul_lInvVar, one_mul]
          _ = -(lVar k₁ * -(lInvVar k₁ * R₂)) := by ring
      refine ⟨fun j => H₁ j + H₂ j, ?_⟩
      ext a
      rw [cross3_add_right]
      have hdiff : G' a = cross3 F' H₁ a + G'' a := by dsimp only [G'']; ring
      rw [hdiff]
      congr 1
      fin_cases a
      · simp [hG''0, cross3, H₂]
      · simp [hG''1, hR1_eq, cross3, H₂]
      · simp [hG''2, hR2_eq, cross3, H₂]
    · obtain ⟨m₁, deg₁, hbR2, _⟩ := exists_common_slice_bounds k₁ R₂ 0
      obtain ⟨Q₃, R₂', hR2_div, hR2'_supp⟩ :=
        slice_div k₁ S₁ (fun n hn => (hS₁ n hn).2.1) m₁ deg₁ R₂ hbR2
      let P : Laurent N := -Q₃
      let R₁' : Laurent N := R₁ - F' 2 * P
      have hF1 : F' 1 = lVar k₁ + S₁ := rfl
      have hR2' : R₂' = R₂ + F' 1 * P := by
        dsimp only [P]; rw [← hF1] at hR2_div; linear_combination -hR2_div
      have hdot12' : F' 1 * R₁' + F' 2 * R₂' = 0 := by
        rw [hR2']
        dsimp only [R₁']
        linear_combination hR12
      have hF2_k1 : ∀ n ∈ (F' 2).coeff.support, n k₁ = 0 := by
        intro n hn
        rcases mem_support_add hn with hv | hs
        · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
          rw [heq]; exact gridUnit_ne hk₁₂
        · exact (hS₂ n hs).2.1
      have hR1'_zero : R₁' = 0 := by
        refine eq_zero_of_mul_on_slice k₁ S₁ (fun n hn => (hS₁ n hn).2.1) hS₁_zero m₁ R₁' ?_
        intro n hn
        have heq : (lVar k₁ + S₁) * R₁' = -(F' 2 * R₂') := by
          rw [← hF1]; exact eq_neg_of_add_eq_zero_left hdot12'
        rw [heq, mem_support_neg] at hn
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul hn
        simp [hF2_k1 a ha, hR2'_supp b hb]
      have hF2_ne : F' 2 ≠ 0 := by
        intro h0
        have hc := congr_arg (fun p : Laurent N => p.coeff (gridUnit k₂)) h0
        have hS2_0 : S₂.coeff (gridUnit k₂) = 0 := by
          by_contra hnz
          have hmem := Finsupp.mem_support_iff.mpr hnz
          have hk2 := (hS₂ (gridUnit k₂) hmem).2.2
          rw [gridUnit_self] at hk2
          exact one_ne_zero hk2
        simp [F', lVar, hS2_0] at hc
      have hR2'_zero : R₂' = 0 := by
        rw [hR1'_zero, mul_zero, zero_add] at hdot12'
        exact (mul_eq_zero.mp hdot12').resolve_left hF2_ne
      have hR1_eq : R₁ = F' 2 * P := sub_eq_zero.mp hR1'_zero
      have hR2_eq : R₂ = -(F' 1 * P) := by
        rw [hR2'_zero] at hR2'
        exact eq_neg_of_add_eq_zero_left hR2'.symm
      let H₂ : Fin 3 → Laurent N := ![P, 0, 0]
      refine ⟨fun j => H₁ j + H₂ j, ?_⟩
      ext a
      rw [cross3_add_right]
      have hdiff : G' a = cross3 F' H₁ a + G'' a := by dsimp only [G'']; ring
      rw [hdiff]
      congr 1
      fin_cases a
      · simp [hG''0, cross3, H₂]
      · simp [hG''1, hR1_eq, cross3, H₂]
      · simp [hG''2, hR2_eq, cross3, H₂]

private lemma laurent_cross_factor {N : ℕ} (hN : 3 ≤ N)
    (g_poly : Fin 3 → Laurent N)
    (hdot :
      let F : Fin 3 → Laurent N :=
        fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
      F 0 * g_poly 0 + F 1 * g_poly 1 + F 2 * g_poly 2 = 0) :
    let F : Fin 3 → Laurent N :=
      fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
    ∃ H : Fin 3 → Laurent N, g_poly = cross3 F H := by
  intro F
  let k₀ : Fin N := ⟨0, by omega⟩
  let k₁ : Fin N := ⟨1, by omega⟩
  let k₂ : Fin N := ⟨2, by omega⟩
  have hk₀₁ : k₀ ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp only [k₀, k₁] at this; omega
  have hk₀₂ : k₀ ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp only [k₀, k₂] at this; omega
  have hk₁₂ : k₁ ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp only [k₁, k₂] at this; omega
  let m₀ := vanderCol k₀
  let m₁ := vanderCol k₁
  let m₂ := vanderCol k₂
  have hD : det3 m₀ m₁ m₂ ≠ 0 := det3_vanderCol_ne_zero hk₀₁ hk₀₂ hk₁₂
  let M : Fin 3 → Fin 3 → ℝ := fun j b => (![m₀, m₁, m₂] b) j
  let Minv : Fin 3 → Fin 3 → ℝ := invMat3 m₀ m₁ m₂
  let K_rem : Finset (Fin N) := ((Finset.univ.erase k₀).erase k₁).erase k₂
  let S_of (a : Fin 3) : Laurent N :=
    ∑ k ∈ K_rem, AddMonoidAlgebra.single (gridUnit k) (∑ j : Fin 3, Minv a j * vanderCol k j)
  have hS_supp : ∀ (a : Fin 3) (n : Fin N → ℤ),
      n ∈ (S_of a).coeff.support → n k₀ = 0 ∧ n k₁ = 0 ∧ n k₂ = 0 := by
    intro a n hn
    obtain ⟨k, hk_mem, hnk⟩ := mem_support_finset_sum K_rem _ hn
    have heq : n = gridUnit k := Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
    simp only [K_rem, Finset.mem_erase, Finset.mem_univ, and_true] at hk_mem
    rcases hk_mem with ⟨hk2, hk1, hk0⟩
    rw [heq]
    exact ⟨gridUnit_ne hk0.symm, gridUnit_ne hk1.symm, gridUnit_ne hk2.symm⟩
  have hsum_split : ∀ f : Fin N → Laurent N,
      ∑ k : Fin N, f k = f k₀ + f k₁ + f k₂ + ∑ k ∈ K_rem, f k := by
    intro f
    have h2 : k₂ ∈ (Finset.univ.erase k₀).erase k₁ := by
      simp [hk₁₂.symm, hk₀₂.symm]
    have h1 : k₁ ∈ (Finset.univ : Finset (Fin N)).erase k₀ := by
      simp [hk₀₁.symm]
    have h0 : k₀ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ k₀
    have e2 := Finset.sum_erase_add ((Finset.univ.erase k₀).erase k₁) f h2
    have e1 := Finset.sum_erase_add (Finset.univ.erase k₀) f h1
    have e0 := Finset.sum_erase_add Finset.univ f h0
    dsimp only [K_rem]
    rw [← e0, ← e1, ← e2]
    ring
  have hMinvF : mulMat Minv F = ![lVar k₀ + S_of 0, lVar k₁ + S_of 1, lVar k₂ + S_of 2] := by
    ext a : 1
    have hlin : mulMat Minv F a =
        ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k)
          (∑ j : Fin 3, Minv a j * vanderCol k j) := by
      dsimp only [mulMat, F]
      simp_rw [Finset.mul_sum, cL_mul_single]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext n
      rw [coeff_sum_apply]
      simp [Finsupp.single_apply, Finset.sum_ite_eq']
    rw [hlin, hsum_split]
    have hc0 : ∑ j : Fin 3, Minv a j * vanderCol k₀ j = if a = 0 then 1 else 0 :=
      invMat3_mul_cols hD a 0
    have hc1 : ∑ j : Fin 3, Minv a j * vanderCol k₁ j = if a = 1 then 1 else 0 :=
      invMat3_mul_cols hD a 1
    have hc2 : ∑ j : Fin 3, Minv a j * vanderCol k₂ j = if a = 2 then 1 else 0 :=
      invMat3_mul_cols hD a 2
    rw [hc0, hc1, hc2]
    fin_cases a <;> simp [lVar, S_of]
  let F' : Fin 3 → Laurent N := ![lVar k₀ + S_of 0, lVar k₁ + S_of 1, lVar k₂ + S_of 2]
  have hMF' : mulMat M F' = F := by
    dsimp only [F']
    rw [← hMinvF]
    ext i : 1
    dsimp only [mulMat]
    have hci : ∀ j : Fin 3,
        M i 0 * Minv 0 j + M i 1 * Minv 1 j + M i 2 * Minv 2 j = if i = j then 1 else 0 := by
      intro j
      have h := cols_mul_invMat3 hD i j
      simp only [Fin.sum_univ_three, Fin.isValue] at h
      exact h
    have h0 := hci 0; have h1 := hci 1; have h2 := hci 2
    simp only [Fin.sum_univ_three, Fin.isValue]
    calc
      cL (M i 0) * (cL (Minv 0 0) * F 0 + cL (Minv 0 1) * F 1 + cL (Minv 0 2) * F 2) +
        cL (M i 1) * (cL (Minv 1 0) * F 0 + cL (Minv 1 1) * F 1 + cL (Minv 1 2) * F 2) +
        cL (M i 2) * (cL (Minv 2 0) * F 0 + cL (Minv 2 1) * F 1 + cL (Minv 2 2) * F 2)
      _ = cL (M i 0 * Minv 0 0 + M i 1 * Minv 1 0 + M i 2 * Minv 2 0) * F 0 +
          cL (M i 0 * Minv 0 1 + M i 1 * Minv 1 1 + M i 2 * Minv 2 1) * F 1 +
          cL (M i 0 * Minv 0 2 + M i 1 * Minv 1 2 + M i 2 * Minv 2 2) * F 2 := by
        simp only [cL_add, cL_mul]; ring
      _ = F i := by
        rw [h0, h1, h2]
        fin_cases i <;> simp [cL_one, cL_zero]
  let G' : Fin 3 → Laurent N := mulMatT M g_poly
  have hdot' : F' 0 * G' 0 + F' 1 * G' 1 + F' 2 * G' 2 = 0 := by
    have heq : F' 0 * G' 0 + F' 1 * G' 1 + F' 2 * G' 2 =
        F 0 * g_poly 0 + F 1 * g_poly 1 + F 2 * g_poly 2 := by
      rw [← hMF']
      dsimp only [G', mulMat, mulMatT]
      simp only [Fin.sum_univ_three, Fin.isValue]
      ring
    exact heq.trans hdot
  obtain ⟨H', hGH'⟩ := laurent_cross_factor_norm hk₀₁ hk₀₂ hk₁₂ (S_of 0) (S_of 1) (S_of 2)
    (hS_supp 0) (hS_supp 1) (hS_supp 2) G' hdot'
  let H : Fin 3 → Laurent N := fun j => cL (det3 m₀ m₁ m₂)⁻¹ * mulMat M H' j
  refine ⟨H, ?_⟩
  have hMT_eq : ∀ a : Fin 3, mulMatT M (cross3 F H) a = mulMatT M g_poly a := by
    intro a
    change mulMatT M (cross3 F H) a = G' a
    rw [← hMF']
    have hscale : cross3 (mulMat M F') H =
        fun j => cL (det3 m₀ m₁ m₂)⁻¹ * cross3 (mulMat M F') (mulMat M H') j := by
      ext j : 1
      fin_cases j <;> simp [H, cross3] <;> ring
    rw [hscale]
    have hpull : mulMatT M (fun j => cL (det3 m₀ m₁ m₂)⁻¹ *
        cross3 (mulMat M F') (mulMat M H') j) a =
        cL (det3 m₀ m₁ m₂)⁻¹ * mulMatT M (cross3 (mulMat M F') (mulMat M H')) a := by
      dsimp only [mulMatT]
      simp only [Fin.sum_univ_three]
      ring
    rw [hpull, mulMatT_cross3_mulMat]
    have hcol : det3 (fun j => M j 0) (fun j => M j 1) (fun j => M j 2) = det3 m₀ m₁ m₂ := rfl
    rw [hcol, ← mul_assoc, ← cL_mul, inv_mul_cancel₀ hD, cL_one, one_mul, hGH']
  ext i : 1
  have hinv_left : ∀ C : Fin 3 → Laurent N,
      ∑ a : Fin 3, cL (Minv a i) * mulMatT M C a = C i := by
    intro C
    dsimp only [mulMatT]
    have hci : ∀ j : Fin 3,
        Minv 0 i * M j 0 + Minv 1 i * M j 1 + Minv 2 i * M j 2 = if i = j then 1 else 0 := by
      intro j
      have h := cols_mul_invMat3 hD j i
      simp only [Fin.sum_univ_three, Fin.isValue] at h
      simpa [M, Minv, mul_comm, eq_comm] using h
    have h0 := hci 0; have h1 := hci 1; have h2 := hci 2
    simp only [Fin.sum_univ_three, Fin.isValue]
    calc
      cL (Minv 0 i) * (cL (M 0 0) * C 0 + cL (M 1 0) * C 1 + cL (M 2 0) * C 2) +
        cL (Minv 1 i) * (cL (M 0 1) * C 0 + cL (M 1 1) * C 1 + cL (M 2 1) * C 2) +
        cL (Minv 2 i) * (cL (M 0 2) * C 0 + cL (M 1 2) * C 1 + cL (M 2 2) * C 2)
      _ = cL (Minv 0 i * M 0 0 + Minv 1 i * M 0 1 + Minv 2 i * M 0 2) * C 0 +
          cL (Minv 0 i * M 1 0 + Minv 1 i * M 1 1 + Minv 2 i * M 1 2) * C 1 +
          cL (Minv 0 i * M 2 0 + Minv 1 i * M 2 1 + Minv 2 i * M 2 2) * C 2 := by
        simp only [cL_add, cL_mul]; ring
      _ = C i := by
        rw [h0, h1, h2]
        fin_cases i <;> simp [cL_one, cL_zero]
  rw [← hinv_left g_poly, ← hinv_left (cross3 F H)]
  exact Finset.sum_congr rfl fun a _ => by rw [hMT_eq a]

private lemma laurent_collinear_of_cross_eq_zero {N : ℕ}
    (J : Finset (Fin N)) (hJ : J.Nonempty)
    (H_top : Fin 3 → Laurent N)
    (hcross :
      let F_J : Fin 3 → Laurent N :=
        fun j => ∑ k ∈ J, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
      cross3 F_J H_top = 0) :
    let F_J : Fin 3 → Laurent N :=
      fun j => ∑ k ∈ J, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
    ∃ Q : Laurent N, ∀ j : Fin 3, H_top j = Q * F_J j := by
  intro F_J
  obtain ⟨k₀, hk₀⟩ := hJ
  have hcr0 : F_J 1 * H_top 2 - F_J 2 * H_top 1 = 0 := by
    simpa [cross3] using congr_fun hcross 0
  have hcr1 : F_J 2 * H_top 0 - F_J 0 * H_top 2 = 0 := by
    simpa [cross3] using congr_fun hcross 1
  have hcr2 : F_J 0 * H_top 1 - F_J 1 * H_top 0 = 0 := by
    simpa [cross3] using congr_fun hcross 2
  by_cases hJ_sub : ∀ k ∈ J, k = k₀
  · have hJ_eq : J = {k₀} := by
      ext k
      simp only [Finset.mem_singleton]
      exact ⟨fun hk => hJ_sub k hk, fun hk => hk ▸ hk₀⟩
    have hFJ0 : F_J 0 = lVar k₀ := by
      simp [F_J, hJ_eq, vanderCol, lVar]
    refine ⟨lInvVar k₀ * H_top 0, ?_⟩
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hFJ0]
      calc
        H_top 0 = (lInvVar k₀ * lVar k₀) * H_top 0 := by rw [lInvVar_mul_lVar, one_mul]
        _ = lInvVar k₀ * H_top 0 * lVar k₀ := by ring
    · simp only [Fin.mk_one, Fin.isValue]
      have h1 : lVar k₀ * H_top 1 = F_J 1 * H_top 0 := by
        rw [← hFJ0]; exact sub_eq_zero.mp hcr2
      calc
        H_top 1 = lInvVar k₀ * (lVar k₀ * H_top 1) := by
          rw [← mul_assoc, lInvVar_mul_lVar, one_mul]
        _ = lInvVar k₀ * (F_J 1 * H_top 0) := by rw [h1]
        _ = lInvVar k₀ * H_top 0 * F_J 1 := by ring
    · simp only [Fin.reduceFinMk, Fin.isValue]
      have h2 : lVar k₀ * H_top 2 = F_J 2 * H_top 0 := by
        rw [← hFJ0]; exact (sub_eq_zero.mp hcr1).symm
      calc
        H_top 2 = lInvVar k₀ * (lVar k₀ * H_top 2) := by
          rw [← mul_assoc, lInvVar_mul_lVar, one_mul]
        _ = lInvVar k₀ * (F_J 2 * H_top 0) := by rw [h2]
        _ = lInvVar k₀ * H_top 0 * F_J 2 := by ring
  · push_neg at hJ_sub
    obtain ⟨k₁, hk₁, hk₁₀⟩ := hJ_sub
    let z₀ : ℝ := (k₀.1 : ℝ)
    let z₁ : ℝ := (k₁.1 : ℝ)
    let δ : ℝ := z₁ - z₀
    have hδ : δ ≠ 0 := sub_val_ne_zero hk₁₀.symm
    let A : Laurent N := cL δ⁻¹ * (cL z₁ * F_J 0 - F_J 1)
    let B : Laurent N := cL δ⁻¹ * (F_J 1 - cL z₀ * F_J 0)
    let a : Laurent N := cL δ⁻¹ * (cL z₁ * H_top 0 - H_top 1)
    let b : Laurent N := cL δ⁻¹ * (H_top 1 - cL z₀ * H_top 0)
    have hAB0 : A + B = F_J 0 := by
      dsimp only [A, B]
      calc
        cL δ⁻¹ * (cL z₁ * F_J 0 - F_J 1) + cL δ⁻¹ * (F_J 1 - cL z₀ * F_J 0)
        _ = (cL δ⁻¹ * (cL z₁ - cL z₀)) * F_J 0 := by ring
        _ = F_J 0 := by rw [← cL_sub, ← cL_mul, inv_mul_cancel₀ hδ, cL_one, one_mul]
    have hab0 : a + b = H_top 0 := by
      dsimp only [a, b]
      calc
        cL δ⁻¹ * (cL z₁ * H_top 0 - H_top 1) + cL δ⁻¹ * (H_top 1 - cL z₀ * H_top 0)
        _ = (cL δ⁻¹ * (cL z₁ - cL z₀)) * H_top 0 := by ring
        _ = H_top 0 := by rw [← cL_sub, ← cL_mul, inv_mul_cancel₀ hδ, cL_one, one_mul]
    have hAB1 : cL z₀ * A + cL z₁ * B = F_J 1 := by
      dsimp only [A, B]
      calc
        cL z₀ * (cL δ⁻¹ * (cL z₁ * F_J 0 - F_J 1)) +
          cL z₁ * (cL δ⁻¹ * (F_J 1 - cL z₀ * F_J 0))
        _ = (cL δ⁻¹ * (cL z₁ - cL z₀)) * F_J 1 := by ring
        _ = F_J 1 := by rw [← cL_sub, ← cL_mul, inv_mul_cancel₀ hδ, cL_one, one_mul]
    have hab1 : cL z₀ * a + cL z₁ * b = H_top 1 := by
      dsimp only [a, b]
      calc
        cL z₀ * (cL δ⁻¹ * (cL z₁ * H_top 0 - H_top 1)) +
          cL z₁ * (cL δ⁻¹ * (H_top 1 - cL z₀ * H_top 0))
        _ = (cL δ⁻¹ * (cL z₁ - cL z₀)) * H_top 1 := by ring
        _ = H_top 1 := by rw [← cL_sub, ← cL_mul, inv_mul_cancel₀ hδ, cL_one, one_mul]
    have hAb_Ba : A * b = B * a := by
      apply sub_eq_zero.mp
      dsimp only [A, B, a, b]
      calc
        cL δ⁻¹ * (cL z₁ * F_J 0 - F_J 1) * (cL δ⁻¹ * (H_top 1 - cL z₀ * H_top 0)) -
          cL δ⁻¹ * (F_J 1 - cL z₀ * F_J 0) * (cL δ⁻¹ * (cL z₁ * H_top 0 - H_top 1))
        _ = (cL δ⁻¹ * cL δ⁻¹ * (cL z₁ - cL z₀)) * (F_J 0 * H_top 1 - F_J 1 * H_top 0) := by ring
        _ = 0 := by rw [hcr2, mul_zero]
    let J_rem : Finset (Fin N) := (J.erase k₀).erase k₁
    let S_A : Laurent N :=
      ∑ k ∈ J_rem, AddMonoidAlgebra.single (gridUnit k) (δ⁻¹ * (z₁ - (k.1 : ℝ)))
    let S_B : Laurent N :=
      ∑ k ∈ J_rem, AddMonoidAlgebra.single (gridUnit k) (δ⁻¹ * ((k.1 : ℝ) - z₀))
    have hJ_split : ∀ f : Fin N → Laurent N,
        ∑ k ∈ J, f k = f k₀ + f k₁ + ∑ k ∈ J_rem, f k := by
      intro f
      have hk1_mem : k₁ ∈ J.erase k₀ := Finset.mem_erase.mpr ⟨hk₁₀, hk₁⟩
      have e1 := Finset.sum_erase_add (J.erase k₀) f hk1_mem
      have e0 := Finset.sum_erase_add J f hk₀
      dsimp only [J_rem]
      rw [← e0, ← e1]
      ring
    have hA_eq : A = lVar k₀ + S_A := by
      have hlin : A = ∑ k ∈ J, AddMonoidAlgebra.single (gridUnit k) (δ⁻¹ * (z₁ - (k.1 : ℝ))) := by
        dsimp only [A, F_J]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [cL_mul_single, cL_mul_single, cL_mul_single, ← AddMonoidAlgebra.single_sub]
        simp [vanderCol, mul_sub]
      rw [hlin, hJ_split]
      have hc0 : δ⁻¹ * (z₁ - z₀) = 1 := inv_mul_cancel₀ hδ
      have hc1 : δ⁻¹ * (z₁ - z₁) = 0 := by simp
      change AddMonoidAlgebra.single (gridUnit k₀) (δ⁻¹ * (z₁ - z₀)) +
        AddMonoidAlgebra.single (gridUnit k₁) (δ⁻¹ * (z₁ - z₁)) + S_A = lVar k₀ + S_A
      rw [hc0, hc1]
      simp [lVar]
    have hB_eq : B = lVar k₁ + S_B := by
      have hlin : B = ∑ k ∈ J, AddMonoidAlgebra.single (gridUnit k) (δ⁻¹ * ((k.1 : ℝ) - z₀)) := by
        dsimp only [B, F_J]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [cL_mul_single, cL_mul_single, cL_mul_single, ← AddMonoidAlgebra.single_sub]
        simp [vanderCol, mul_sub]
      rw [hlin, hJ_split]
      have hc0 : δ⁻¹ * (z₀ - z₀) = 0 := by simp
      have hc1 : δ⁻¹ * (z₁ - z₀) = 1 := inv_mul_cancel₀ hδ
      change AddMonoidAlgebra.single (gridUnit k₀) (δ⁻¹ * (z₀ - z₀)) +
        AddMonoidAlgebra.single (gridUnit k₁) (δ⁻¹ * (z₁ - z₀)) + S_B = lVar k₁ + S_B
      rw [hc0, hc1]
      simp [lVar]
    have hSA_supp : ∀ n ∈ S_A.coeff.support, n k₀ = 0 := by
      intro n hn
      obtain ⟨k, hk_mem, hnk⟩ := mem_support_finset_sum J_rem _ hn
      have heq : n = gridUnit k := Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
      simp only [J_rem, Finset.mem_erase] at hk_mem
      rw [heq]
      exact gridUnit_ne hk_mem.2.1.symm
    have hB_supp_k0 : ∀ n ∈ B.coeff.support, n k₀ = 0 := by
      rw [hB_eq]
      intro n hn
      rcases mem_support_add hn with hv | hs
      · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
        rw [heq]; exact gridUnit_ne hk₁₀.symm
      · obtain ⟨k, hk_mem, hnk⟩ := mem_support_finset_sum J_rem _ hs
        have heq : n = gridUnit k := Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
        simp only [J_rem, Finset.mem_erase] at hk_mem
        rw [heq]; exact gridUnit_ne hk_mem.2.1.symm
    have hB_ne : B ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Laurent N => p.coeff (gridUnit k₁)) h0
      have hSB_k1 : S_B.coeff (gridUnit k₁) = 0 := by
        by_contra hnz
        obtain ⟨k, hk_mem, hnk⟩ := mem_support_finset_sum J_rem _ (Finsupp.mem_support_iff.mpr hnz)
        have heq : gridUnit k₁ = gridUnit k :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
        simp only [J_rem, Finset.mem_erase] at hk_mem
        have h1 : (gridUnit k₁) k₁ = (gridUnit k) k₁ := congr_fun heq k₁
        rw [gridUnit_self, gridUnit_ne hk_mem.1.symm] at h1
        exact one_ne_zero h1
      rw [hB_eq] at hc
      simp [lVar, hSB_k1] at hc
    have hexQ : ∃ Q : Laurent N, a = Q * A ∧ b = Q * B := by
      by_cases hSA_zero : S_A = 0
      · have hA_var : A = lVar k₀ := by rw [hA_eq, hSA_zero, add_zero]
        refine ⟨lInvVar k₀ * a, ?_, ?_⟩
        · rw [hA_var, mul_assoc, mul_comm a (lVar k₀), ← mul_assoc, lInvVar_mul_lVar, one_mul]
        · rw [hA_var] at hAb_Ba
          calc
            b = lInvVar k₀ * (lVar k₀ * b) := by rw [← mul_assoc, lInvVar_mul_lVar, one_mul]
            _ = lInvVar k₀ * (B * a) := by rw [hAb_Ba]
            _ = lInvVar k₀ * a * B := by ring
      · obtain ⟨m₀, deg, hba, _⟩ := exists_common_slice_bounds k₀ a 0
        obtain ⟨Q, r_a, ha_div, hra_supp⟩ := slice_div k₀ S_A hSA_supp m₀ deg a hba
        rw [← hA_eq] at ha_div
        let r_b : Laurent N := b - B * Q
        have hArb : A * r_b = B * r_a := by
          dsimp only [r_b]
          calc
            A * (b - B * Q) = A * b - B * (A * Q) := by ring
            _ = B * (a - A * Q) := by rw [hAb_Ba]; ring
            _ = B * r_a := by rw [ha_div]; ring
        have hrb_zero : r_b = 0 := by
          refine eq_zero_of_mul_on_slice k₀ S_A hSA_supp hSA_zero m₀ r_b ?_
          rw [← hA_eq, hArb]
          intro n hn
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_support_mul hn
          simp [hB_supp_k0 u₁ hu₁, hra_supp u₂ hu₂]
        have hra_zero : r_a = 0 := by
          rw [hrb_zero, mul_zero] at hArb
          exact (mul_eq_zero.mp hArb.symm).resolve_left hB_ne
        refine ⟨Q, ?_, ?_⟩
        · rw [ha_div, hra_zero, add_zero, mul_comm]
        · have hb_eq : b = B * Q := sub_eq_zero.mp hrb_zero
          rw [hb_eq, mul_comm]
    obtain ⟨Q, haQ, hbQ⟩ := hexQ
    have hH0 : H_top 0 = Q * F_J 0 := by
      rw [← hab0, haQ, hbQ, ← mul_add, hAB0]
    have hH1 : H_top 1 = Q * F_J 1 := by
      rw [← hab1, haQ, hbQ, ← hAB1]; ring
    have hFJ0_ne : F_J 0 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Laurent N => p.coeff (gridUnit k₀)) h0
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      dsimp only [F_J] at hc
      rw [coeff_sum_apply, Finset.sum_eq_single k₀] at hc
      · simp [vanderCol] at hc
      · intro k _ hkk0
        have hne : gridUnit k ≠ gridUnit k₀ := by
          intro he
          have h1 := congr_fun he k₀
          rw [gridUnit_ne hkk0.symm, gridUnit_self] at h1
          exact zero_ne_one h1
        simp [Finsupp.single_apply, hne]
      · intro hnot; exact absurd hk₀ hnot
    have hH2 : H_top 2 = Q * F_J 2 := by
      have hprod : F_J 0 * (H_top 2 - Q * F_J 2) = 0 := by
        calc
          F_J 0 * (H_top 2 - Q * F_J 2) = F_J 0 * H_top 2 - F_J 2 * (Q * F_J 0) := by ring
          _ = F_J 0 * H_top 2 - F_J 2 * H_top 0 := by rw [← hH0]
          _ = 0 := by linear_combination -hcr1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hFJ0_ne)
    refine ⟨Q, fun j => ?_⟩
    fin_cases j
    · exact hH0
    · exact hH1
    · exact hH2

end LaurentPolynomialHelpers

section SupportAndHeightDescent

private lemma exists_vec_of_strongDual (f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ y : EuclideanSpace ℝ (Fin d), (f ≠ 0 → y ≠ 0) ∧ ∀ z, f z = inner ℝ y z := by
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f, ?_, fun z => ?_⟩
  · intro hf hy
    exact hf ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.map_eq_zero_iff.mp hy)
  · exact (InnerProductSpace.toDual_symm_apply (x := z) (y := f)).symm

private lemma norm_inv_smul_eq_one {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg y),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private lemma exists_unitOutwardNormal_of_not_illuminates
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hnot : ¬ Illuminates K v x) :
    ∃ u : EuclideanSpace ℝ (Fin d), IsUnitOutwardNormal K x u ∧ 0 ≤ inner ℝ u v := by
  let R : Set (EuclideanSpace ℝ (Fin d)) := {q | ∃ s : ℝ, 0 < s ∧ x + s • v = q}
  have hR_conv : Convex ℝ R := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, by rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
      ← add_smul]
  have hR_ne : R.Nonempty := ⟨x + (1 : ℝ) • v, 1, zero_lt_one, rfl⟩
  have hdisj : Disjoint (interior K) R := by
    refine Set.disjoint_left.mpr ?_
    rintro q hq ⟨s, hs, rfl⟩
    exact hnot ⟨s, hs, hq⟩
  obtain ⟨f, α, hf_ne, hfK, hfR⟩ :=
    geometric_hahn_banach_of_nonempty_interior hK.1 hR_conv hdisj hK.2.2 hR_ne
  obtain ⟨y, hy_ne, hy_eq⟩ := exists_vec_of_strongDual f
  have hy : y ≠ 0 := hy_ne hf_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := norm_inv_smul_eq_one hy
  have hinv_pos : 0 < ‖y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy)
  let β : ℝ := ‖y‖⁻¹ * α
  have hK_le : ∀ z ∈ K, inner ℝ u z ≤ β := by
    intro z hz
    dsimp only [u, β]
    rw [real_inner_smul_left, ← hy_eq z]
    exact mul_le_mul_of_nonneg_left (hfK z hz) hinv_pos.le
  have hR_ge : ∀ s : ℝ, 0 < s → β ≤ inner ℝ u x + s * inner ℝ u v := by
    intro s hs
    have hmem : x + s • v ∈ R := ⟨s, hs, rfl⟩
    have h1 : ‖y‖⁻¹ * α ≤ ‖y‖⁻¹ * f (x + s • v) :=
      mul_le_mul_of_nonneg_left (hfR _ hmem) hinv_pos.le
    simpa [u, β, hy_eq, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      mul_add, mul_left_comm] using h1
  have huv : 0 ≤ inner ℝ u v := by
    have h1 := hK_le x hx
    have h2 := hR_ge 1 zero_lt_one
    linarith
  refine ⟨u, ⟨hx, hu_norm, ?_⟩, huv⟩
  intro z hz
  by_contra hgt
  push_neg at hgt
  let s₀ : ℝ := (inner ℝ u z - inner ℝ u x) / (2 * (inner ℝ u v + 1))
  have hden_pos : 0 < 2 * (inner ℝ u v + 1) := by linarith
  have hs₀_pos : 0 < s₀ := div_pos (sub_pos.mpr hgt) hden_pos
  have hle : inner ℝ u z ≤ inner ℝ u x + s₀ * inner ℝ u v :=
    (hK_le z hz).trans (hR_ge s₀ hs₀_pos)
  have hmul : (inner ℝ u z - inner ℝ u x) * (2 * (inner ℝ u v + 1)) ≤
      (inner ℝ u z - inner ℝ u x) * inner ℝ u v := by
    have hle' : inner ℝ u z - inner ℝ u x ≤ s₀ * inner ℝ u v := by linarith
    dsimp only [s₀] at hle'
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos] at hle'
    exact hle'
  nlinarith

private noncomputable def supportFun (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun z => inner ℝ u z) '' K)

private lemma le_supportFun {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (u : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ K) :
    inner ℝ u z ≤ supportFun K u :=
  le_csSup (hK.2.1.image (continuous_const.inner continuous_id)).bddAbove
    (Set.mem_image_of_mem _ hz)

private lemma supportFun_le_iff {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    supportFun K u ≤ c ↔ ∀ z ∈ K, inner ℝ u z ≤ c := by
  rw [supportFun, csSup_le_iff (hK.2.1.image (continuous_const.inner continuous_id)).bddAbove
    (hK.nonempty.image _)]
  simp

private lemma exists_mem_eq_supportFun {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ z ∈ K, inner ℝ u z = supportFun K u := by
  simpa [supportFun] using
    (hK.2.1.image (continuous_const.inner continuous_id)).sSup_mem (hK.nonempty.image _)

private lemma lt_supportFun_of_mem_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) {u z : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (hz : z ∈ interior K) :
    inner ℝ u z < supportFun K u := by
  obtain ⟨y, hyK, hy_eq⟩ := exists_mem_eq_supportFun hK u
  rw [← hy_eq]
  refine linear_lt_of_mem_interior (ℓ := (innerSL ℝ u).toLinearMap) hz
    (fun w hw => by simpa [hy_eq] using le_supportFun hK u hw) ?_
  intro h0
  have huu : inner ℝ u u = 0 := congr_arg (fun ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ => ℓ u) h0
  exact hu (inner_self_eq_zero.mp huu)

private lemma continuous_supportFun {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    Continuous (supportFun K) := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mp hK.2.1.isBounded
  let M : ℝ := max R 0
  have hM_nonneg : 0 ≤ M := le_max_right R 0
  have hnorm_le : ∀ z ∈ K, ‖z‖ ≤ M := by
    intro z hz
    have h1 : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  have hlip : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin d),
      supportFun K u₁ - supportFun K u₂ ≤ M * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    rw [sub_le_iff_le_add, supportFun_le_iff hK]
    intro z hz
    have heq : inner ℝ u₁ z = inner ℝ u₂ z + inner ℝ (u₁ - u₂) z := by
      rw [inner_sub_left]; ring
    have hbd : inner ℝ (u₁ - u₂) z ≤ M * ‖u₁ - u₂‖ := by
      calc
        inner ℝ (u₁ - u₂) z ≤ ‖u₁ - u₂‖ * ‖z‖ := real_inner_le_norm (u₁ - u₂) z
        _ ≤ ‖u₁ - u₂‖ * M := mul_le_mul_of_nonneg_left (hnorm_le z hz) (norm_nonneg _)
        _ = M * ‖u₁ - u₂‖ := mul_comm _ _
    linarith [le_supportFun hK u₂ hz]
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun u' hu' => ?_⟩
  rw [Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hu'
  have h1 : supportFun K u' - supportFun K u ≤ M * ‖u' - u‖ := hlip u' u
  have h2 : supportFun K u - supportFun K u' ≤ M * ‖u' - u‖ := by
    rw [norm_sub_rev u' u]; exact hlip u u'
  have h3 : M * ‖u' - u‖ < ε := by
    calc
      M * ‖u' - u‖ ≤ (M + 1) * ‖u' - u‖ := by nlinarith [norm_nonneg (u' - u)]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hu' (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  constructor <;> linarith

private noncomputable def maxInner {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k => inner ℝ u (x k))

private lemma le_maxInner {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (k : Fin N) :
    inner ℝ u (x k) ≤ maxInner hN x u :=
  Finset.le_sup' (fun l => inner ℝ u (x l)) (Finset.mem_univ k)

private lemma exists_mem_eq_maxInner {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin N, inner ℝ u (x k) = maxInner hN x u := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun l => inner ℝ u (x l))
  exact ⟨k, hk.symm⟩

private lemma continuous_maxInner {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Continuous (maxInner hN x) := by
  have haux : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
      Continuous (fun u : EuclideanSpace ℝ (Fin d) => s.sup' hs (fun k => inner ℝ u (x k))) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | cons a s ha ih =>
        by_cases hs' : s.Nonempty
        · have heq : (fun u => (Finset.cons a s ha).sup' hs (fun k => inner ℝ u (x k))) =
              fun u => max (inner ℝ u (x a)) (s.sup' hs' (fun k => inner ℝ u (x k))) := by
            ext u
            exact Finset.sup'_cons hs' _
          rw [heq]
          exact (continuous_id.inner continuous_const).max (ih hs')
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'
          subst hs'
          simpa using continuous_id.inner (continuous_const (y := x a))
  exact haux Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma exists_laurent_height_descent {N : ℕ} (hN : 3 ≤ N)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (g_poly H : Fin 3 → Laurent N)
    (hgH :
      let F : Fin 3 → Laurent N :=
        fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
      cross3 F H = g_poly)
    (hg_int : ∀ j : Fin 3, ∀ n ∈ (g_poly j).coeff.support, gridPoint w x n ∈ interior K)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    let F : Fin 3 → Laurent N :=
      fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
    ∃ P : Laurent N, ∀ j : Fin 3, ∀ n ∈ (H j - P * F j).coeff.support,
      inner ℝ u (gridPoint w x n) < supportFun K u - maxInner (by omega) x u := by
  intro F
  have hu_ne : u ≠ 0 := fun h => by simp [h] at hu
  let ht : (Fin N → ℤ) → ℝ := fun n => inner ℝ u (gridPoint w x n)
  let M_u : ℝ := maxInner (by omega) x u
  let h_u : ℝ := supportFun K u
  have h_ht_unit : ∀ (n : Fin N → ℤ) (k : Fin N),
      ht (n + gridUnit k) = ht n + inner ℝ u (x k) := by
    intro n k
    dsimp only [ht]
    rw [gridPoint_add_unit, inner_add_right]
  have h_ht_unit_left : ∀ (k : Fin N) (n : Fin N → ℤ),
      ht (gridUnit k + n) = ht n + inner ℝ u (x k) := by
    intro k n
    rw [add_comm, h_ht_unit]
  let J : Finset (Fin N) := Finset.univ.filter (fun k => inner ℝ u (x k) = M_u)
  have hJ_ne : J.Nonempty := by
    obtain ⟨k, hk⟩ := exists_mem_eq_maxInner (by omega) x u
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let J_compl : Finset (Fin N) := Finset.univ \ J
  have hJc_pos : ∀ k ∈ J_compl, 0 < M_u - inner ℝ u (x k) := by
    intro k hk
    simp only [J_compl, J, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hk
    have hle := le_maxInner (by omega) x u k
    exact sub_pos.mpr (lt_of_le_of_ne hle hk)
  let S₀ : Finset (Fin N → ℤ) :=
    (H 0).coeff.support ∪ (H 1).coeff.support ∪ (H 2).coeff.support
  by_cases hS₀ : S₀.Nonempty
  · let D_max : ℝ := S₀.sup' hS₀ ht
    let B : ℕ :=
      if hJc : J_compl.Nonempty then
        ⌈max (0 : ℝ)
          ((D_max - (h_u - M_u)) / J_compl.inf' hJc (fun k => M_u - inner ℝ u (x k)))⌉₊
      else 0
    let T_c : Finset (Fin N → ℕ) := Fintype.piFinset (fun _ : Fin N => Finset.range (B + 1))
    let val_fn : (Fin N → ℤ) × (Fin N → ℕ) → ℝ :=
      fun p => ht p.1 - ∑ k ∈ J_compl, (p.2 k : ℝ) * (M_u - inner ℝ u (x k))
    let A₀ : Finset ℝ := ((S₀ ×ˢ T_c).image val_fn).filter (fun r => h_u - M_u ≤ r)
    have hA₀_init : ∀ j : Fin 3, ∀ n ∈ (H j).coeff.support, h_u - M_u ≤ ht n → ht n ∈ A₀ := by
      intro j n hn hge
      have hnS₀ : n ∈ S₀ := by
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hn)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hn)
        · exact Finset.mem_union_right _ hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(n, fun _ => 0), ?_, ?_⟩, hge⟩
      · refine Finset.mem_product.mpr ⟨hnS₀, Fintype.mem_piFinset.mpr fun _ => ?_⟩
        simp
      · simp [val_fn]
    have hA₀_step : ∀ r ∈ A₀, ∀ k₀ ∈ J_compl,
        h_u - M_u ≤ r - (M_u - inner ℝ u (x k₀)) →
        r - (M_u - inner ℝ u (x k₀)) ∈ A₀ := by
      intro r hr k₀ hk₀ hge
      obtain ⟨hr_img, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨⟨n₀, c⟩, hmem_prod, rfl⟩ := Finset.mem_image.mp hr_img
      obtain ⟨hn₀, hc⟩ := Finset.mem_product.mp hmem_prod
      have hJc : J_compl.Nonempty := ⟨k₀, hk₀⟩
      let δ_min : ℝ := J_compl.inf' hJc (fun k => M_u - inner ℝ u (x k))
      have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun k hk => hJc_pos k hk
      let c' : Fin N → ℕ := Function.update c k₀ (c k₀ + 1)
      have hval_c' : val_fn (n₀, c') = val_fn (n₀, c) - (M_u - inner ℝ u (x k₀)) := by
        dsimp only [val_fn, c']
        have hsum_eq : ∑ k ∈ J_compl, (Function.update c k₀ (c k₀ + 1) k : ℝ) *
            (M_u - inner ℝ u (x k)) =
            (∑ k ∈ J_compl, (c k : ℝ) * (M_u - inner ℝ u (x k))) +
              (M_u - inner ℝ u (x k₀)) := by
          rw [← Finset.sum_erase_add J_compl _ hk₀,
            ← Finset.sum_erase_add J_compl (fun k => (c k : ℝ) * (M_u - inner ℝ u (x k))) hk₀]
          have herase : ∑ k ∈ J_compl.erase k₀,
              (Function.update c k₀ (c k₀ + 1) k : ℝ) * (M_u - inner ℝ u (x k)) =
              ∑ k ∈ J_compl.erase k₀, (c k : ℝ) * (M_u - inner ℝ u (x k)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [herase, Function.update_self, Nat.cast_add, Nat.cast_one]
          ring
        rw [hsum_eq]; ring
      rw [← hval_c'] at hge ⊢
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(n₀, c'), ?_, rfl⟩, hge⟩
      refine Finset.mem_product.mpr ⟨hn₀, Fintype.mem_piFinset.mpr fun k => ?_⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        have hB_eq : B = ⌈max (0 : ℝ) ((D_max - (h_u - M_u)) / δ_min)⌉₊ := dif_pos hJc
        have hle_sum : (c' k : ℝ) * δ_min ≤
            ∑ l ∈ J_compl, (c' l : ℝ) * (M_u - inner ℝ u (x l)) := by
          calc
            (c' k : ℝ) * δ_min ≤ (c' k : ℝ) * (M_u - inner ℝ u (x k)) :=
              mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun l => M_u - inner ℝ u (x l)) hk₀) (Nat.cast_nonneg _)
            _ ≤ ∑ l ∈ J_compl, (c' l : ℝ) * (M_u - inner ℝ u (x l)) :=
              Finset.single_le_sum
                (fun l hl => mul_nonneg (Nat.cast_nonneg _) (hJc_pos l hl).le) hk₀
        have hht_le : ht n₀ ≤ D_max := Finset.le_sup' ht hn₀
        have hsum_le : ∑ l ∈ J_compl, (c' l : ℝ) * (M_u - inner ℝ u (x l)) ≤
            D_max - (h_u - M_u) := by
          dsimp only [val_fn] at hge
          linarith
        have hck_div : (c' k : ℝ) ≤ (D_max - (h_u - M_u)) / δ_min :=
          (le_div_iff₀ hδ_pos).mpr (hle_sum.trans hsum_le)
        have hck_B : (c' k : ℝ) ≤ (B : ℝ) := by
          rw [hB_eq]
          exact (hck_div.trans (le_max_right 0 _)).trans (Nat.le_ceil _)
        exact Nat.cast_le.mp hck_B
      · dsimp only [c']
        rw [Function.update_of_ne hkk₀]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hc k))
    -- Inductive descent over downward-closed subsets A ⊆ A₀
    let F_J : Fin 3 → Laurent N :=
      fun j => ∑ k ∈ J, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
    let F_Jc : Fin 3 → Laurent N :=
      fun j => ∑ k ∈ J_compl, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
    have hF_split : ∀ j : Fin 3, F_J j + F_Jc j = F j := by
      intro j
      dsimp only [F_J, F_Jc, F, J_compl]
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ J)]
    suffices hdesc : ∀ (m : ℕ) (A : Finset ℝ) (P₀ : Laurent N),
        A.card = m →
        A ⊆ A₀ →
        (∀ a ∈ A₀, ∀ b ∈ A, a ≤ b → a ∈ A) →
        (∀ j : Fin 3, ∀ n ∈ (H j - P₀ * F j).coeff.support, h_u - M_u ≤ ht n → ht n ∈ A) →
        ∃ P : Laurent N, ∀ j : Fin 3, ∀ n ∈ (H j - P * F j).coeff.support, ht n < h_u - M_u by
      refine hdesc A₀.card A₀ 0 rfl Finset.Subset.rfl (fun _ ha _ _ _ => ha) ?_
      intro j n hn hge
      simpa using hA₀_init j n (by simpa using hn) hge
    intro m
    induction m with
    | zero =>
        intro A P₀ hcard _ _ hsupp
        have hA_empty : A = ∅ := Finset.card_eq_zero.mp hcard
        refine ⟨P₀, fun j n hn => ?_⟩
        by_contra hnot
        push_neg at hnot
        have hmem := hsupp j n hn hnot
        rw [hA_empty] at hmem
        simp at hmem
    | succ m ih =>
        intro A P₀ hcard hA_sub hA_down hsupp
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        let D : ℝ := A.max' hAne
        have hDA : D ∈ A := Finset.max'_mem A hAne
        have hD_ge : h_u - M_u ≤ D := (Finset.mem_filter.mp (hA_sub hDA)).2
        let H' : Fin 3 → Laurent N := fun j => H j - P₀ * F j
        have hcross_H' : cross3 F H' = g_poly := by
          dsimp only [H']
          rw [cross3_sub_mul]
          exact hgH
        have hH'_bound : ∀ j : Fin 3, ∀ n ∈ (H' j).coeff.support, ht n ≤ D := by
          intro j n hn
          by_cases hge : h_u - M_u ≤ ht n
          · exact Finset.le_max' A (ht n) (hsupp j n hn hge)
          · linarith
        let H_top : Fin 3 → Laurent N := fun j => lFilter (H' j) (fun n => ht n = D)
        let H_rest : Fin 3 → Laurent N := fun j => lFilter (H' j) (fun n => ¬ ht n = D)
        have hH'_split : ∀ j : Fin 3, H_top j + H_rest j = H' j :=
          fun j => lFilter_add_not (H' j) _
        have hFJ_supp : ∀ a : Fin 3, ∀ n ∈ (F_J a).coeff.support,
            ∃ k ∈ J, n = gridUnit k := by
          intro a n hn
          obtain ⟨k, hk, hnk⟩ := mem_support_finset_sum J _ hn
          exact ⟨k, hk, Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)⟩
        have hFJc_supp : ∀ a : Fin 3, ∀ n ∈ (F_Jc a).coeff.support,
            ∃ k ∈ J_compl, n = gridUnit k := by
          intro a n hn
          obtain ⟨k, hk, hnk⟩ := mem_support_finset_sum J_compl _ hn
          exact ⟨k, hk, Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)⟩
        have hcross_top : cross3 F_J H_top = 0 := by
          have hmul_FJ_Htop : ∀ a b : Fin 3, ∀ n : Fin N → ℤ,
              ht n ≠ D + M_u → (F_J a * H_top b).coeff n = 0 := by
            intro a b n hne
            by_contra hnz
            obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := mem_support_mul (Finsupp.mem_support_iff.mpr hnz)
            obtain ⟨k, hkJ, rfl⟩ := hFJ_supp a n₁ hn₁
            have hk_eq : inner ℝ u (x k) = M_u := (Finset.mem_filter.mp hkJ).2
            have hn₂_eq : ht n₂ = D := ((mem_support_lFilter (H' b) _).mp hn₂).2
            apply hne
            rw [h_ht_unit_left, hn₂_eq, hk_eq]
          have hmul_FJ_Hrest : ∀ a b : Fin 3, ∀ n : Fin N → ℤ,
              ht n = D + M_u → (F_J a * H_rest b).coeff n = 0 := by
            intro a b n heq
            by_contra hnz
            obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := mem_support_mul (Finsupp.mem_support_iff.mpr hnz)
            obtain ⟨k, hkJ, rfl⟩ := hFJ_supp a n₁ hn₁
            have hk_eq : inner ℝ u (x k) = M_u := (Finset.mem_filter.mp hkJ).2
            obtain ⟨hn₂_mem, hn₂_ne⟩ := (mem_support_lFilter (H' b) _).mp hn₂
            have hn₂_le : ht n₂ ≤ D := hH'_bound b n₂ hn₂_mem
            have hn₂_lt : ht n₂ < D := lt_of_le_of_ne hn₂_le hn₂_ne
            rw [h_ht_unit_left, hk_eq] at heq
            linarith
          have hmul_FJc_H' : ∀ a b : Fin 3, ∀ n : Fin N → ℤ,
              ht n = D + M_u → (F_Jc a * H' b).coeff n = 0 := by
            intro a b n heq
            by_contra hnz
            obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := mem_support_mul (Finsupp.mem_support_iff.mpr hnz)
            obtain ⟨k, hkJc, rfl⟩ := hFJc_supp a n₁ hn₁
            have hk_lt : inner ℝ u (x k) < M_u := sub_pos.mp (hJc_pos k hkJc)
            have hn₂_le : ht n₂ ≤ D := hH'_bound b n₂ hn₂
            rw [h_ht_unit_left] at heq
            linarith
          ext j n
          simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          by_cases hht : ht n = D + M_u
          · have hg0 : (g_poly j).coeff n = 0 := by
              by_contra hnz
              have hint := hg_int j n (Finsupp.mem_support_iff.mpr hnz)
              have hlt : ht n < h_u := lt_supportFun_of_mem_interior hK hu_ne hint
              linarith
            have hFH'0 : (cross3 F H' j).coeff n = 0 := by rw [hcross_H', hg0]
            have hdiff : (cross3 F H' j).coeff n = (cross3 F_J H_top j).coeff n := by
              have hsplit_prod : ∀ a b : Fin 3,
                  (F a * H' b).coeff n = (F_J a * H_top b).coeff n := by
                intro a b
                have hexp : F a * H' b =
                    F_J a * H_top b + F_J a * H_rest b + F_Jc a * H' b := by
                  calc
                    F a * H' b = (F_J a + F_Jc a) * H' b := by rw [hF_split a]
                    _ = F_J a * H' b + F_Jc a * H' b := add_mul _ _ _
                    _ = F_J a * (H_top b + H_rest b) + F_Jc a * H' b := by rw [hH'_split b]
                    _ = F_J a * H_top b + F_J a * H_rest b + F_Jc a * H' b := by ring
                rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
                  Finsupp.add_apply, Finsupp.add_apply,
                  hmul_FJ_Hrest a b n hht, hmul_FJc_H' a b n hht, add_zero, add_zero]
              fin_cases j <;>
                simp [cross3, hsplit_prod]
            rw [← hdiff, hFH'0]
          · have h0 := fun a b => hmul_FJ_Htop a b n hht
            fin_cases j <;>
              simp [cross3, h0]
        obtain ⟨Q₀, hQ₀⟩ := laurent_collinear_of_cross_eq_zero J hJ_ne H_top hcross_top
        let Q : Laurent N := lFilter Q₀ (fun s => ht s = D - M_u)
        let Q_other : Laurent N := lFilter Q₀ (fun s => ¬ ht s = D - M_u)
        have hQ_split : Q + Q_other = Q₀ := lFilter_add_not Q₀ _
        have hQ_top : ∀ j : Fin 3, H_top j = Q * F_J j := by
          intro j
          ext n
          by_cases hht : ht n = D
          · have hother0 : (Q_other * F_J j).coeff n = 0 := by
              by_contra hnz
              obtain ⟨s, hs, n₁, hn₁, rfl⟩ := mem_support_mul (Finsupp.mem_support_iff.mpr hnz)
              obtain ⟨k, hkJ, rfl⟩ := hFJ_supp j n₁ hn₁
              have hk_eq : inner ℝ u (x k) = M_u := (Finset.mem_filter.mp hkJ).2
              have hs_ne : ht s ≠ D - M_u := ((mem_support_lFilter Q₀ _).mp hs).2
              rw [h_ht_unit, hk_eq] at hht
              exact hs_ne (by linarith)
            rw [hQ₀ j, ← hQ_split, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              hother0, add_zero]
          · have h1 : (H_top j).coeff n = 0 := coeff_lFilter_of_neg (H' j) _ hht
            have h2 : (Q * F_J j).coeff n = 0 := by
              by_contra hnz
              obtain ⟨s, hs, n₁, hn₁, rfl⟩ := mem_support_mul (Finsupp.mem_support_iff.mpr hnz)
              obtain ⟨k, hkJ, rfl⟩ := hFJ_supp j n₁ hn₁
              have hk_eq : inner ℝ u (x k) = M_u := (Finset.mem_filter.mp hkJ).2
              have hs_eq : ht s = D - M_u := ((mem_support_lFilter Q₀ _).mp hs).2
              apply hht
              rw [h_ht_unit, hs_eq, hk_eq]; ring
            rw [h1, h2]
        let A' : Finset ℝ := A.erase D
        have hA'_card : A'.card = m := by
          rw [Finset.card_erase_of_mem hDA, hcard]; rfl
        have hA'_sub : A' ⊆ A₀ := (Finset.erase_subset D A).trans hA_sub
        have hA'_down : ∀ a ∈ A₀, ∀ b ∈ A', a ≤ b → a ∈ A' := by
          intro a ha b hb hab
          obtain ⟨hb_ne, hbA⟩ := Finset.mem_erase.mp hb
          have hb_le : b ≤ D := Finset.le_max' A b hbA
          have ha_ne : a ≠ D := by intro he; apply hb_ne; linarith
          exact Finset.mem_erase.mpr ⟨ha_ne, hA_down a ha b hbA hab⟩
        refine ih A' (P₀ + Q) hA'_card hA'_sub hA'_down ?_
        intro j n hn hge
        have hrew : H j - (P₀ + Q) * F j = H_rest j - Q * F_Jc j := by
          calc
            H j - (P₀ + Q) * F j = H' j - Q * F j := by dsimp only [H']; ring
            _ = (H_top j + H_rest j) - Q * (F_J j + F_Jc j) := by rw [hH'_split, hF_split]
            _ = H_rest j - Q * F_Jc j := by rw [hQ_top j]; ring
        rw [hrew] at hn
        rcases mem_support_sub hn with hrest | hqjc
        · obtain ⟨hnH', hn_ne⟩ := (mem_support_lFilter (H' j) _).mp hrest
          exact Finset.mem_erase.mpr ⟨hn_ne, hsupp j n hnH' hge⟩
        · obtain ⟨s, hs, n₁, hn₁, rfl⟩ := mem_support_mul hqjc
          obtain ⟨k, hkJc, rfl⟩ := hFJc_supp j n₁ hn₁
          have hs_eq : ht s = D - M_u := ((mem_support_lFilter Q₀ _).mp hs).2
          have hht_eq : ht (s + gridUnit k) = D - (M_u - inner ℝ u (x k)) := by
            rw [h_ht_unit, hs_eq]; ring
          have hpos : 0 < M_u - inner ℝ u (x k) := hJc_pos k hkJc
          have hA₀_mem : ht (s + gridUnit k) ∈ A₀ := by
            rw [hht_eq] at hge ⊢
            exact hA₀_step D (hA_sub hDA) k hkJc hge
          have hne_D : ht (s + gridUnit k) ≠ D := by rw [hht_eq]; linarith
          have hle_D : ht (s + gridUnit k) ≤ D := by rw [hht_eq]; linarith
          exact Finset.mem_erase.mpr ⟨hne_D, hA_down _ hA₀_mem D hDA hle_D⟩
  · refine ⟨0, fun j n hn => ?_⟩
    rw [zero_mul, sub_zero] at hn
    have hnS₀ : n ∈ S₀ := by
      fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hn)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hn)
      · exact Finset.mem_union_right _ hn
    exact absurd ⟨n, hnS₀⟩ hS₀

private lemma laurent_coeff_unique_on_omega {N : ℕ} (hN : 3 ≤ N)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (H : Fin 3 → Laurent N) (u : EuclideanSpace ℝ (Fin d))
    (P₁ P₂ : Laurent N)
    (hP₁ :
      let F : Fin 3 → Laurent N :=
        fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
      ∀ j : Fin 3, ∀ n ∈ (H j - P₁ * F j).coeff.support,
        inner ℝ u (gridPoint w x n) < supportFun K u - maxInner (by omega) x u)
    (hP₂ :
      let F : Fin 3 → Laurent N :=
        fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
      ∀ j : Fin 3, ∀ n ∈ (H j - P₂ * F j).coeff.support,
        inner ℝ u (gridPoint w x n) < supportFun K u - maxInner (by omega) x u)
    {s : Fin N → ℤ}
    (hs : supportFun K u ≤ inner ℝ u (gridPoint w x s) + 2 * maxInner (by omega) x u) :
    P₁.coeff s = P₂.coeff s := by
  let F : Fin 3 → Laurent N :=
    fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
  let ht : (Fin N → ℤ) → ℝ := fun n => inner ℝ u (gridPoint w x n)
  let M_u : ℝ := maxInner (by omega) x u
  let h_u : ℝ := supportFun K u
  let Δ : Laurent N := P₂ - P₁
  by_contra hne
  have hs_mem : s ∈ Δ.coeff.support :=
    Finsupp.mem_support_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hΔ_ne : Δ.coeff.support.Nonempty := ⟨s, hs_mem⟩
  let D_max : ℝ := Δ.coeff.support.sup' hΔ_ne ht
  have hD_ge : h_u - 2 * M_u ≤ D_max := by
    have h1 : h_u - 2 * M_u ≤ ht s := by dsimp only [ht, M_u, h_u]; linarith
    exact h1.trans (Finset.le_sup' ht hs_mem)
  let Δ_top : Laurent N := lFilter Δ (fun n => ht n = D_max)
  let Δ_low : Laurent N := lFilter Δ (fun n => ¬ ht n = D_max)
  have hΔ_split : Δ_top + Δ_low = Δ := lFilter_add_not Δ _
  have hΔ_top_ne : Δ_top ≠ 0 := by
    obtain ⟨n₁, hn₁, heq₁⟩ := Finset.exists_mem_eq_sup' hΔ_ne ht
    intro h0
    have hc := congr_arg (fun p : Laurent N => p.coeff n₁) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [coeff_lFilter_of_pos Δ _ heq₁.symm] at hc
    exact Finsupp.mem_support_iff.mp hn₁ hc
  let J : Finset (Fin N) := Finset.univ.filter (fun k => inner ℝ u (x k) = M_u)
  obtain ⟨k₀, hk₀_eq⟩ := exists_mem_eq_maxInner (by omega) x u
  have hk₀_J : k₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_eq⟩
  let F0_top : Laurent N := ∑ k ∈ J, AddMonoidAlgebra.single (gridUnit k) 1
  let F0_low : Laurent N := ∑ k ∈ Finset.univ \ J, AddMonoidAlgebra.single (gridUnit k) 1
  have hF0_split : F0_top + F0_low = F 0 := by
    dsimp only [F0_top, F0_low, F, vanderCol]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ J)]
  have hF0_top_ne : F0_top ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : Laurent N => p.coeff (gridUnit k₀)) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    dsimp only [F0_top] at hc
    rw [coeff_sum_apply, Finset.sum_eq_single k₀] at hc
    · simp at hc
    · intro k _ hkk₀
      have hne_u : gridUnit k ≠ gridUnit k₀ := by
        intro he
        have h1 := congr_fun he k₀
        rw [gridUnit_ne hkk₀.symm, gridUnit_self] at h1
        exact zero_ne_one h1
      simp [Finsupp.single_apply, hne_u]
    · intro hnot; exact absurd hk₀_J hnot
  have hprod_ne : Δ_top * F0_top ≠ 0 := mul_ne_zero hΔ_top_ne hF0_top_ne
  obtain ⟨n_top, hn_top⟩ :=
    Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hprod_ne)
  have hn_top_ht : ht n_top = D_max + M_u := by
    obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := mem_support_mul hn_top
    have h1 : ht n₁ = D_max := ((mem_support_lFilter Δ _).mp hn₁).2
    obtain ⟨k, hkJ, hnk⟩ := mem_support_finset_sum J _ hn₂
    have heq : n₂ = gridUnit k := Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
    have hkM : inner ℝ u (x k) = M_u := (Finset.mem_filter.mp hkJ).2
    dsimp only [ht] at h1 ⊢
    rw [heq, gridPoint_add_unit, inner_add_right, h1, hkM]
  have hrest0 : (Δ_top * F0_low + Δ_low * F 0).coeff n_top = 0 := by
    by_contra hnz
    rcases mem_support_add (Finsupp.mem_support_iff.mpr hnz) with h1 | h2
    · obtain ⟨n₁, hn₁, n₂, hn₂, heq⟩ := mem_support_mul h1
      have h1' : ht n₁ = D_max := ((mem_support_lFilter Δ _).mp hn₁).2
      obtain ⟨k, hkJc, hnk⟩ := mem_support_finset_sum (Finset.univ \ J) _ hn₂
      have heq_u : n₂ = gridUnit k := Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
      simp only [J, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hkJc
      have hk_lt : inner ℝ u (x k) < M_u :=
        lt_of_le_of_ne (le_maxInner (by omega) x u k) hkJc
      have hht : ht n_top = ht n₁ + inner ℝ u (x k) := by
        rw [← heq, heq_u]; dsimp only [ht]; rw [gridPoint_add_unit, inner_add_right]
      linarith
    · obtain ⟨n₁, hn₁, n₂, hn₂, heq⟩ := mem_support_mul h2
      obtain ⟨hn₁_mem, hn₁_ne⟩ := (mem_support_lFilter Δ _).mp hn₁
      have hn₁_lt : ht n₁ < D_max := lt_of_le_of_ne (Finset.le_sup' ht hn₁_mem) hn₁_ne
      obtain ⟨k, _, hnk⟩ := mem_support_finset_sum Finset.univ _ hn₂
      have heq_u : n₂ = gridUnit k := Finset.mem_singleton.mp (Finsupp.support_single_subset hnk)
      have hk_le : inner ℝ u (x k) ≤ M_u := le_maxInner (by omega) x u k
      have hht : ht n_top = ht n₁ + inner ℝ u (x k) := by
        rw [← heq, heq_u]; dsimp only [ht]; rw [gridPoint_add_unit, inner_add_right]
      linarith
  have hn_in_ΔF : n_top ∈ (Δ * F 0).coeff.support := by
    have hexp : Δ * F 0 = Δ_top * F0_top + (Δ_top * F0_low + Δ_low * F 0) := by
      calc
        Δ * F 0 = (Δ_top + Δ_low) * F 0 := by rw [hΔ_split]
        _ = Δ_top * (F0_top + F0_low) + Δ_low * F 0 := by rw [add_mul, ← hF0_split]
        _ = Δ_top * F0_top + (Δ_top * F0_low + Δ_low * F 0) := by ring
    rw [Finsupp.mem_support_iff, hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hrest0, add_zero]
    exact Finsupp.mem_support_iff.mp hn_top
  have hdiff_eq : Δ * F 0 = (H 0 - P₁ * F 0) - (H 0 - P₂ * F 0) := by
    dsimp only [Δ]; ring
  rw [hdiff_eq] at hn_in_ΔF
  rcases mem_support_sub hn_in_ΔF with hp1 | hp2
  · have hlt := hP₁ 0 n_top hp1
    dsimp only [ht, M_u, h_u] at hn_top_ht hD_ge
    linarith
  · have hlt := hP₂ 0 n_top hp2
    dsimp only [ht, M_u, h_u] at hn_top_ht hD_ge
    linarith

end SupportAndHeightDescent

section SphericalCapsAndBlockedSets

private lemma constant_on_preconnected {α β : Type*} [TopologicalSpace α]
    {C : Set α} (hC : IsPreconnected C) {f : α → β}
    (hloc : ∀ x ∈ C, ∃ V : Set α, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ C ∩ V, f y = f x)
    {x₀ y₀ : α} (hx₀ : x₀ ∈ C) (hy₀ : y₀ ∈ C) :
    f y₀ = f x₀ := by
  choose V hVopen hxV hVeq using fun x : ↥C => hloc x.1 x.2
  let U₁ : Set α := ⋃ x : {z : ↥C // f z.1 = f x₀}, V x.1
  let U₂ : Set α := ⋃ x : {z : ↥C // f z.1 ≠ f x₀}, V x.1
  have hU₁ : IsOpen U₁ := isOpen_iUnion fun x => hVopen x.1
  have hU₂ : IsOpen U₂ := isOpen_iUnion fun x => hVopen x.1
  have hcov : C ⊆ U₁ ∪ U₂ := by
    intro z hz
    by_cases hfz : f z = f x₀
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨⟨z, hz⟩, hfz⟩, hxV ⟨z, hz⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨z, hz⟩, hfz⟩, hxV ⟨z, hz⟩⟩)
  by_contra hne
  have hne₁ : (C ∩ U₁).Nonempty :=
    ⟨x₀, hx₀, Set.mem_iUnion.mpr ⟨⟨⟨x₀, hx₀⟩, rfl⟩, hxV ⟨x₀, hx₀⟩⟩⟩
  have hne₂ : (C ∩ U₂).Nonempty :=
    ⟨y₀, hy₀, Set.mem_iUnion.mpr ⟨⟨⟨y₀, hy₀⟩, hne⟩, hxV ⟨y₀, hy₀⟩⟩⟩
  obtain ⟨w, hwC, hwU₁, hwU₂⟩ := hC U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  obtain ⟨⟨x₁, hx₁_eq⟩, hwx₁⟩ := Set.mem_iUnion.mp hwU₁
  obtain ⟨⟨x₂, hx₂_ne⟩, hwx₂⟩ := Set.mem_iUnion.mp hwU₂
  have h1 : f w = f x₁.1 := hVeq x₁ w ⟨hwC, hwx₁⟩
  have h2 : f w = f x₂.1 := hVeq x₂ w ⟨hwC, hwx₂⟩
  exact hx₂_ne (h2.symm.trans (h1.trans hx₁_eq))

private def omegaCap {N : ℕ} (hN : 1 ≤ N)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ‖u‖ = 1 ∧ supportFun K u ≤ inner ℝ u (gridPoint w x s) + 2 * maxInner hN x u}

private def sphereCap {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℤ) (i : Fin N) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ‖u‖ = 1 ∧ supportFun K u ≤ inner ℝ u ((2 : ℝ) • x i + gridPoint w x s)}

private lemma sphereCap_subset_omegaCap {N : ℕ} (hN : 1 ≤ N)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℤ) (i : Fin N) :
    sphereCap K w x s i ⊆ omegaCap hN K w x s := by
  rintro u ⟨hu1, hsup⟩
  refine ⟨hu1, hsup.trans ?_⟩
  rw [inner_add_right, real_inner_smul_right]
  linarith [le_maxInner hN x u i]

private lemma isPreconnected_sphereCap {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℤ) (i : Fin N) :
    IsPreconnected (sphereCap K w x s i) := by
  let q : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • x i + gridPoint w x s
  let Cone : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | y ≠ 0 ∧ ∀ z ∈ K, inner ℝ y z ≤ inner ℝ y q}
  have hCone_conv : Convex ℝ Cone := by
    rintro y₁ ⟨hy₁_ne, hy₁⟩ y₂ ⟨hy₂_ne, hy₂⟩ a b ha hb hab
    have hle : ∀ z ∈ K, inner ℝ (a • y₁ + b • y₂) z ≤ inner ℝ (a • y₁ + b • y₂) q := by
      intro z hz
      simp only [inner_add_left, real_inner_smul_left]
      nlinarith [hy₁ z hz, hy₂ z hz]
    refine ⟨?_, hle⟩
    intro hzero
    have ha_pos : 0 < a := by
      by_contra ha0
      have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
      rw [ha_eq, zero_add] at hab
      rw [ha_eq, zero_smul, zero_add, hab, one_smul] at hzero
      exact hy₂_ne hzero
    have hb_pos : 0 < b := by
      by_contra hb0
      have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb
      rw [hb_eq, add_zero] at hab
      rw [hb_eq, zero_smul, add_zero, hab, one_smul] at hzero
      exact hy₁_ne hzero
    have hy₁_ge : ∀ z ∈ K, inner ℝ y₁ q ≤ inner ℝ y₁ z := by
      intro z hz
      have h2 := hy₂ z hz
      have hlin : a * inner ℝ y₁ z + b * inner ℝ y₂ z = 0 ∧
          a * inner ℝ y₁ q + b * inner ℝ y₂ q = 0 := by
        constructor
        · simpa [inner_add_left, real_inner_smul_left] using
            congr_arg (fun v => inner ℝ v z) hzero
        · simpa [inner_add_left, real_inner_smul_left] using
            congr_arg (fun v => inner ℝ v q) hzero
      nlinarith
    obtain ⟨p₀, hp₀⟩ := hK.2.2
    have hlt : inner ℝ y₁ p₀ < supportFun K y₁ :=
      lt_supportFun_of_mem_interior hK hy₁_ne hp₀
    have hsup_le : supportFun K y₁ ≤ inner ℝ y₁ q := (supportFun_le_iff hK y₁ _).mpr hy₁
    have hp₀_ge : inner ℝ y₁ q ≤ inner ℝ y₁ p₀ := hy₁_ge p₀ (interior_subset hp₀)
    linarith
  have himg : (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖⁻¹ • y) '' Cone = sphereCap K w x s i := by
    ext u
    constructor
    · rintro ⟨y, ⟨hy_ne, hy_le⟩, rfl⟩
      refine ⟨norm_inv_smul_eq_one hy_ne, (supportFun_le_iff hK _ _).mpr fun z hz => ?_⟩
      simp only [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hy_le z hz) (inv_nonneg.mpr (norm_nonneg y))
    · rintro ⟨hu1, hsup⟩
      have hu_ne : u ≠ 0 := fun h => by simp [h] at hu1
      refine ⟨u, ⟨hu_ne, (supportFun_le_iff hK u (inner ℝ u q)).mp hsup⟩, ?_⟩
      simp [hu1]
  rw [← himg]
  exact hCone_conv.isPreconnected.image (fun y => ‖y‖⁻¹ • y)
    ((continuous_norm.continuousOn.inv₀ (s := Cone) fun y hy =>
      norm_ne_zero_iff.mpr hy.1).smul continuousOn_id)

private lemma inter_interior_segment_nonempty_of_disjoint_caps {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (w : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℤ) {i j : Fin N}
    (hdisj_caps : sphereCap K w x s i ∩ sphereCap K w x s j = ∅) :
    (interior K ∩
      segment ℝ ((2 : ℝ) • x i + gridPoint w x s) ((2 : ℝ) • x j + gridPoint w x s)).Nonempty := by
  let q₁ := (2 : ℝ) • x i + gridPoint w x s
  let q₂ := (2 : ℝ) • x j + gridPoint w x s
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
  obtain ⟨f, α, hf_ne, hfK, hfS⟩ :=
    geometric_hahn_banach_of_nonempty_interior hK.1 (convex_segment q₁ q₂) hnot hK.2.2
      ⟨q₁, left_mem_segment ℝ q₁ q₂⟩
  obtain ⟨y, hy_ne, hy_eq⟩ := exists_vec_of_strongDual f
  have hy : y ≠ 0 := hy_ne hf_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
  have hu1 : ‖u‖ = 1 := norm_inv_smul_eq_one hy
  have hinv_nn : 0 ≤ ‖y‖⁻¹ := inv_nonneg.mpr (norm_nonneg y)
  have hu_i : u ∈ sphereCap K w x s i := by
    refine ⟨hu1, (supportFun_le_iff hK u (inner ℝ u q₁)).mpr fun z hz => ?_⟩
    simp only [u, real_inner_smul_left, ← hy_eq]
    exact mul_le_mul_of_nonneg_left ((hfK z hz).trans (hfS q₁ (left_mem_segment ℝ q₁ q₂))) hinv_nn
  have hu_j : u ∈ sphereCap K w x s j := by
    refine ⟨hu1, (supportFun_le_iff hK u (inner ℝ u q₂)).mpr fun z hz => ?_⟩
    simp only [u, real_inner_smul_left, ← hy_eq]
    exact mul_le_mul_of_nonneg_left ((hfK z hz).trans (hfS q₂ (right_mem_segment ℝ q₁ q₂))) hinv_nn
  have hmem : u ∈ sphereCap K w x s i ∩ sphereCap K w x s j := ⟨hu_i, hu_j⟩
  rw [hdisj_caps] at hmem
  exact hmem

private def isBlockedIdx {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Finset (Fin N)) : Prop :=
  ¬ ∃ v : EuclideanSpace ℝ (Fin d), ∀ i ∈ A, Illuminates K v (x i)

private lemma blocked_nonempty {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {A : Finset (Fin N)} (hblk : isBlockedIdx K x A) :
    A.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  exact hblk ⟨0, by simp [hne]⟩

private lemma exists_blocked_certificate {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hxK : ∀ k, x k ∈ K)
    {A : Finset (Fin N)} (hblk : isBlockedIdx K x A) :
    ∃ wA : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i ∈ A, ∀ z ∈ K, 0 ≤ inner ℝ (wA i) (x i - z)) ∧
      (∀ z : EuclideanSpace ℝ (Fin d), ∑ i ∈ A, inner ℝ (wA i) (x i - z) = 1) := by
  obtain ⟨p₀, hp₀⟩ := hK.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  let c₀ : ℝ := ε / 2
  have hc₀ : 0 < c₀ := half_pos hε
  have hcball : Metric.closedBall p₀ c₀ ⊆ K :=
    (Metric.closedBall_subset_ball (by dsimp only [c₀]; linarith)).trans hball
  have hnorm_bd : ∀ (w₀ x₀ : EuclideanSpace ℝ (Fin d)),
      (∀ z ∈ K, inner ℝ w₀ z ≤ inner ℝ w₀ x₀) →
      c₀ * ‖w₀‖ ≤ inner ℝ w₀ (x₀ - p₀) := by
    intro w₀ x₀ hsupp
    by_cases hw₀ : w₀ = 0
    · simp [hw₀]
    · let z : EuclideanSpace ℝ (Fin d) := p₀ + c₀ • (‖w₀‖⁻¹ • w₀)
      have hzK : z ∈ K := by
        apply hcball
        rw [Metric.mem_closedBall, dist_eq_norm]
        dsimp only [z]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc₀,
          norm_inv_smul_eq_one hw₀, mul_one]
      have hle := hsupp z hzK
      dsimp only [z] at hle
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw₀)] at hle
      rw [inner_sub_right]
      linarith
  let P_A : Set (↥A → EuclideanSpace ℝ (Fin d)) :=
    {w | (∀ i : ↥A, ∀ z ∈ K, inner ℝ (w i) z ≤ inner ℝ (w i) (x i.1)) ∧
         ∑ i : ↥A, inner ℝ (w i) (x i.1 - p₀) = 1}
  have hPA_sub : P_A ⊆ Set.pi Set.univ
      (fun _ : ↥A => Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / c₀)) := by
    intro w ⟨hw_supp, hw_sum⟩ i _
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hc₀]
    have h1 : c₀ * ‖w i‖ ≤ inner ℝ (w i) (x i.1 - p₀) := hnorm_bd (w i) (x i.1) (hw_supp i)
    have h2 : inner ℝ (w i) (x i.1 - p₀) ≤ ∑ j : ↥A, inner ℝ (w j) (x j.1 - p₀) :=
      Finset.single_le_sum
        (fun j _ => (mul_nonneg hc₀.le (norm_nonneg (w j))).trans
          (hnorm_bd (w j) (x j.1) (hw_supp j)))
        (Finset.mem_univ i)
    linarith
  have hPA_closed : IsClosed P_A := by
    have h1 : IsClosed {w : ↥A → EuclideanSpace ℝ (Fin d) |
        ∀ i : ↥A, ∀ z ∈ K, inner ℝ (w i) z ≤ inner ℝ (w i) (x i.1)} := by
      have heq : {w : ↥A → EuclideanSpace ℝ (Fin d) |
          ∀ i : ↥A, ∀ z ∈ K, inner ℝ (w i) z ≤ inner ℝ (w i) (x i.1)} =
          ⋂ (i : ↥A) (z : EuclideanSpace ℝ (Fin d)) (_ : z ∈ K),
            {w | inner ℝ (w i) z ≤ inner ℝ (w i) (x i.1)} := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply i).inner continuous_const)
          ((continuous_apply i).inner continuous_const)
    have hcont_sum : ∀ (s : Finset ↥A) (f : ↥A → (↥A → EuclideanSpace ℝ (Fin d)) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun w => ∑ i ∈ s, f i w) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
            ext w; exact Finset.sum_insert ha
          rw [heq]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 : IsClosed {w : ↥A → EuclideanSpace ℝ (Fin d) |
        ∑ i : ↥A, inner ℝ (w i) (x i.1 - p₀) = 1} :=
      isClosed_eq
        (hcont_sum Finset.univ (fun i w => inner ℝ (w i) (x i.1 - p₀))
          fun i _ => (continuous_apply i).inner continuous_const)
        continuous_const
    exact h1.inter h2
  have hPA_compact : IsCompact P_A :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).of_isClosed_subset hPA_closed hPA_sub
  let W_A : Set (EuclideanSpace ℝ (Fin d)) := (fun w : ↥A → EuclideanSpace ℝ (Fin d) => ∑ i, w i) '' P_A
  have hWA_closed : IsClosed W_A := by
    have hcont_WA : Continuous (fun w : ↥A → EuclideanSpace ℝ (Fin d) => ∑ i, w i) := by
      have haux : ∀ s : Finset ↥A,
          Continuous (fun w : ↥A → EuclideanSpace ℝ (Fin d) => ∑ i ∈ s, w i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
            have heq : (fun w : ↥A → EuclideanSpace ℝ (Fin d) => ∑ i ∈ insert a s, w i) =
                fun w => w a + ∑ i ∈ s, w i := by
              ext w : 1; exact Finset.sum_insert ha
            rw [heq]
            exact (continuous_apply a).add ih
      exact haux Finset.univ
    exact (hPA_compact.image hcont_WA).isClosed
  have hWA_conv : Convex ℝ W_A := by
    rintro _ ⟨w₁, ⟨hw₁_s, hw₁_1⟩, rfl⟩ _ ⟨w₂, ⟨hw₂_s, hw₂_1⟩, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, ⟨?_, ?_⟩, ?_⟩
    · intro i z hz
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
      nlinarith [hw₁_s i z hz, hw₂_s i z hz]
    · have hlin : ∑ i : ↥A, inner ℝ ((a • w₁ + b • w₂) i) (x i.1 - p₀) =
          a * (∑ i : ↥A, inner ℝ (w₁ i) (x i.1 - p₀)) +
          b * (∑ i : ↥A, inner ℝ (w₂ i) (x i.1 - p₀)) := by
        simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hw₁_1, hw₂_1, mul_one, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ W_A := by
    by_contra h0_not
    obtain ⟨f, t, hf0, hfW⟩ := geometric_hahn_banach_point_closed hWA_conv hWA_closed h0_not
    rw [map_zero] at hf0
    obtain ⟨y, _, hy_eq⟩ := exists_vec_of_strongDual f
    let v : EuclideanSpace ℝ (Fin d) := -y
    have hv_neg : ∀ u ∈ W_A, inner ℝ u v < 0 := by
      intro u hu
      have htu : t < f u := hfW u hu
      have hfu : f u = -inner ℝ u v := by
        rw [hy_eq u]; simp [v, inner_neg_right, real_inner_comm]
      linarith
    apply hblk
    refine ⟨v, fun i hi => ?_⟩
    by_contra hnot_il
    obtain ⟨u, ⟨_, hu1, hu_supp⟩, huv⟩ :=
      exists_unitOutwardNormal_of_not_illuminates hK (hxK i) hnot_il
    have hu_ne : u ≠ 0 := fun h => by simp [h] at hu1
    have hpos : 0 < inner ℝ u (x i - p₀) :=
      lt_of_lt_of_le (by rw [hu1, mul_one]; exact hc₀) (hnorm_bd u (x i) hu_supp)
    let w_i : EuclideanSpace ℝ (Fin d) := (inner ℝ u (x i - p₀))⁻¹ • u
    let w_tuple : ↥A → EuclideanSpace ℝ (Fin d) := Pi.single ⟨i, hi⟩ w_i
    have hw_mem : w_tuple ∈ P_A := by
      refine ⟨?_, ?_⟩
      · intro j z hz
        by_cases hj : j = ⟨i, hi⟩
        · subst hj
          simp only [w_tuple, Pi.single_eq_same, w_i, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (hu_supp z hz) (inv_nonneg.mpr hpos.le)
        · simp [w_tuple, Pi.single_eq_of_ne hj]
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp [w_tuple, w_i, real_inner_smul_left, inv_mul_cancel₀ hpos.ne']
        · intro j _ hj
          simp [w_tuple, Pi.single_eq_of_ne hj]
        · intro hnot; exact absurd (Finset.mem_univ (⟨i, hi⟩ : ↥A)) hnot
    have hwi_WA : w_i ∈ W_A := by
      refine ⟨w_tuple, hw_mem, ?_⟩
      dsimp only
      rw [Finset.sum_eq_single (⟨i, hi⟩ : ↥A)]
      · simp [w_tuple]
      · intro j _ hj; simp [w_tuple, Pi.single_eq_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ (⟨i, hi⟩ : ↥A)) hnot
    have hlt : inner ℝ w_i v < 0 := hv_neg w_i hwi_WA
    dsimp only [w_i] at hlt
    rw [real_inner_smul_left] at hlt
    have hge : 0 ≤ (inner ℝ u (x i - p₀))⁻¹ * inner ℝ u v :=
      mul_nonneg (inv_nonneg.mpr hpos.le) huv
    linarith
  obtain ⟨w_sol, ⟨hw_supp, hw_sum⟩, hw_zero⟩ := h0_mem
  let wA : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun k => if hk : k ∈ A then w_sol ⟨k, hk⟩ else 0
  refine ⟨wA, ?_, ?_⟩
  · intro i hi z hz
    simp only [wA, dif_pos hi, inner_sub_right, sub_nonneg]
    exact hw_supp ⟨i, hi⟩ z hz
  · intro z
    have hconv_sum : ∑ i ∈ A, inner ℝ (wA i) (x i - z) =
        ∑ i : ↥A, inner ℝ (w_sol i) (x i.1 - z) := by
      rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp [wA, hi]
    rw [hconv_sum]
    have hsplit : ∀ i : ↥A, x i.1 - z = (x i.1 - p₀) + (p₀ - z) := fun _ => by abel
    simp_rw [hsplit, inner_add_right, Finset.sum_add_distrib, hw_sum, ← sum_inner, hw_zero,
      inner_zero_left, add_zero]

private lemma blocked_values_eq {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (w : EuclideanSpace ℝ (Fin d)) {x : Fin N → EuclideanSpace ℝ (Fin d)} (hxK : ∀ k, x k ∈ K)
    (s : Fin N → ℤ) (c_fn : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_val : Fin N → ℝ)
    (hc_const : ∀ i : Fin N, ∀ u ∈ sphereCap K w x s i, c_fn u = c_val i)
    {A B : Finset (Fin N)} (hblkA : isBlockedIdx K x A) (hblkB : isBlockedIdx K x B)
    {α β : ℝ}
    (hA : ∀ i ∈ A, (sphereCap K w x s i).Nonempty ∧ c_val i = α)
    (hB : ∀ j ∈ B, (sphereCap K w x s j).Nonempty ∧ c_val j = β) :
    α = β := by
  by_contra hne
  obtain ⟨wA, hwA_nn, hwA_sum⟩ := exists_blocked_certificate hK hxK hblkA
  obtain ⟨wB, hwB_nn, hwB_sum⟩ := exists_blocked_certificate hK hxK hblkB
  let f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun i z => inner ℝ (wA i) (x i - z)
  let b : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun j z => inner ℝ (wB j) (x j - z)
  let p : EuclideanSpace ℝ (Fin d) := -gridPoint w x s
  let A' : Finset (Fin N) := A.filter (fun i => 0 < f i p)
  let B' : Finset (Fin N) := B.filter (fun j => 0 < b j p)
  let A₀ : ℝ := ∑ i ∈ A', f i p
  let B₀ : ℝ := ∑ j ∈ B', b j p
  have hA₀_ge : 1 ≤ A₀ := by
    rw [← hwA_sum p]
    refine Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ A) ?_
    intro i hi hni
    simp only [A', Finset.mem_filter, hi, true_and, not_lt] at hni
    exact hni
  have hB₀_ge : 1 ≤ B₀ := by
    rw [← hwB_sum p]
    refine Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ B) ?_
    intro j hj hnj
    simp only [B', Finset.mem_filter, hj, true_and, not_lt] at hnj
    exact hnj
  have hA'_ne : A'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : A₀ = 0 := by simp [A₀, hempty]
    linarith
  have hB'_ne : B'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : B₀ = 0 := by simp [B₀, hempty]
    linarith
  have hpair_lt : ∀ pq ∈ A' ×ˢ B',
      4 * (f pq.1 p * b pq.2 p) <
        2 * f pq.1 (x pq.2) * b pq.2 p + 2 * b pq.2 (x pq.1) * f pq.1 p := by
    rintro ⟨i, j⟩ hpq
    obtain ⟨hi', hj'⟩ := Finset.mem_product.mp hpq
    obtain ⟨hiA, hfip_pos⟩ := Finset.mem_filter.mp hi'
    obtain ⟨hjB, hbjp_pos⟩ := Finset.mem_filter.mp hj'
    have hdisj : sphereCap K w x s i ∩ sphereCap K w x s j = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hui huj
      have h1 : c_fn u = α := (hc_const i u hui).trans (hA i hiA).2
      have h2 : c_fn u = β := (hc_const j u huj).trans (hB j hjB).2
      exact hne (h1.symm.trans h2)
    obtain ⟨q, hq_int, hq_seg⟩ :=
      inter_interior_segment_nonempty_of_disjoint_caps hK w x s hdisj
    obtain ⟨a_s, c_s, ha_nn, hc_nn, hac_1, hq_eq⟩ := hq_seg
    have hwAi_ne : wA i ≠ 0 := by
      intro h0
      simp [f, h0] at hfip_pos
    have hwBj_ne : wB j ≠ 0 := by
      intro h0
      simp [b, h0] at hbjp_pos
    have hfiq_pos : 0 < f i q := by
      have hlt : inner ℝ (wA i) q < inner ℝ (wA i) (x i) :=
        linear_lt_of_mem_interior (ℓ := (innerSL ℝ (wA i)).toLinearMap) hq_int
          (fun z hz => by
            change inner ℝ (wA i) z ≤ inner ℝ (wA i) (x i)
            have := hwA_nn i hiA z hz
            rw [inner_sub_right] at this
            linarith)
          (fun h0 => hwAi_ne (inner_self_eq_zero.mp
            (congr_arg (fun ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ => ℓ (wA i)) h0)))
      dsimp only [f]
      rw [inner_sub_right]
      linarith
    have hbjq_pos : 0 < b j q := by
      have hlt : inner ℝ (wB j) q < inner ℝ (wB j) (x j) :=
        linear_lt_of_mem_interior (ℓ := (innerSL ℝ (wB j)).toLinearMap) hq_int
          (fun z hz => by
            change inner ℝ (wB j) z ≤ inner ℝ (wB j) (x j)
            have := hwB_nn j hjB z hz
            rw [inner_sub_right] at this
            linarith)
          (fun h0 => hwBj_ne (inner_self_eq_zero.mp
            (congr_arg (fun ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ => ℓ (wB j)) h0)))
      dsimp only [b]
      rw [inner_sub_right]
      linarith
    have hfiq_eq : f i q = 2 * c_s * f i (x j) - f i p := by
      rw [← hq_eq]
      dsimp only [f, p]
      have hvec : x i - (a_s • ((2 : ℝ) • x i + gridPoint w x s) +
          c_s • ((2 : ℝ) • x j + gridPoint w x s)) =
          ((2 : ℝ) * c_s) • (x i - x j) - (x i - -gridPoint w x s) := by
        have ha_eq : a_s = 1 - c_s := by linarith
        rw [ha_eq]
        ext k
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
      rw [hvec, inner_sub_right, real_inner_smul_right]
    have hbjq_eq : b j q = 2 * a_s * b j (x i) - b j p := by
      rw [← hq_eq]
      dsimp only [b, p]
      have hvec : x j - (a_s • ((2 : ℝ) • x i + gridPoint w x s) +
          c_s • ((2 : ℝ) • x j + gridPoint w x s)) =
          ((2 : ℝ) * a_s) • (x j - x i) - (x j - -gridPoint w x s) := by
        have hc_eq : c_s = 1 - a_s := by linarith
        rw [hc_eq]
        ext k
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
      rw [hvec, inner_sub_right, real_inner_smul_right]
    have hfixj_nn : 0 ≤ f i (x j) := hwA_nn i hiA (x j) (hxK j)
    have hbjxi_nn : 0 ≤ b j (x i) := hwB_nn j hjB (x i) (hxK i)
    have hc_pos : 0 < c_s := by
      by_contra hc0
      have hc_eq : c_s = 0 := le_antisymm (not_lt.mp hc0) hc_nn
      rw [hfiq_eq, hc_eq] at hfiq_pos
      linarith
    have ha_pos : 0 < a_s := by
      by_contra ha0
      have ha_eq : a_s = 0 := le_antisymm (not_lt.mp ha0) ha_nn
      rw [hbjq_eq, ha_eq] at hbjq_pos
      linarith
    have h1 : f i p / c_s < 2 * f i (x j) := by
      rw [div_lt_iff₀ hc_pos]; linarith
    have h2 : b j p / a_s < 2 * b j (x i) := by
      rw [div_lt_iff₀ ha_pos]; linarith
    have h4 : 4 ≤ 1 / c_s + 1 / a_s := by
      have hsum_inv : 1 / c_s + 1 / a_s = 1 / (c_s * a_s) := by
        field_simp [hc_pos.ne', ha_pos.ne']
        linarith
      rw [hsum_inv, le_div_iff₀ (mul_pos hc_pos ha_pos)]
      have hsq : 0 ≤ (c_s - a_s) ^ 2 := sq_nonneg _
      nlinarith
    have hprod_pos : 0 < f i p * b j p := mul_pos hfip_pos hbjp_pos
    calc
      4 * (f i p * b j p) ≤ (1 / c_s + 1 / a_s) * (f i p * b j p) :=
        mul_le_mul_of_nonneg_right h4 hprod_pos.le
      _ = (f i p / c_s) * b j p + (b j p / a_s) * f i p := by ring
      _ < 2 * f i (x j) * b j p + 2 * b j (x i) * f i p :=
        add_lt_add (mul_lt_mul_of_pos_right h1 hbjp_pos) (mul_lt_mul_of_pos_right h2 hfip_pos)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (hA'_ne.product hB'_ne) hpair_lt
  have hlhs : ∑ pq ∈ A' ×ˢ B', 4 * (f pq.1 p * b pq.2 p) = 4 * A₀ * B₀ := by
    rw [Finset.sum_product]
    dsimp only [A₀, B₀]
    simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hrhs : ∑ pq ∈ A' ×ˢ B',
      (2 * f pq.1 (x pq.2) * b pq.2 p + 2 * b pq.2 (x pq.1) * f pq.1 p) ≤
      2 * B₀ + 2 * A₀ := by
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    have h1 : ∑ i ∈ A', ∑ j ∈ B', 2 * f i (x j) * b j p ≤ 2 * B₀ := by
      rw [Finset.sum_comm]
      have hrew : ∑ j ∈ B', ∑ i ∈ A', 2 * f i (x j) * b j p =
          ∑ j ∈ B', (2 * b j p) * (∑ i ∈ A', f i (x j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      calc
        ∑ j ∈ B', (2 * b j p) * (∑ i ∈ A', f i (x j)) ≤
            ∑ j ∈ B', (2 * b j p) * 1 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hbp_pos : 0 < b j p := (Finset.mem_filter.mp hj).2
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [← hwA_sum (x j)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
            fun i hi _ => hwA_nn i hi (x j) (hxK j)
        _ = 2 * B₀ := by dsimp only [B₀]; rw [Finset.mul_sum]; simp
    have h2 : ∑ i ∈ A', ∑ j ∈ B', 2 * b j (x i) * f i p ≤ 2 * A₀ := by
      have hrew : ∑ i ∈ A', ∑ j ∈ B', 2 * b j (x i) * f i p =
          ∑ i ∈ A', (2 * f i p) * (∑ j ∈ B', b j (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      calc
        ∑ i ∈ A', (2 * f i p) * (∑ j ∈ B', b j (x i)) ≤
            ∑ i ∈ A', (2 * f i p) * 1 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hfp_pos : 0 < f i p := (Finset.mem_filter.mp hi).2
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [← hwB_sum (x i)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B)
            fun j hj _ => hwB_nn j hj (x i) (hxK i)
        _ = 2 * A₀ := by dsimp only [A₀]; rw [Finset.mul_sum]; simp
    linarith
  nlinarith [hlhs, hrhs, hsum_lt, hA₀_ge, hB₀_ge]

end SphericalCapsAndBlockedSets

/-- Proof of Theorem 1.9 (`levels`, first assertion). -/
theorem theorem_1_9_balanced_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hm : 3 ≤ minLights K X)
    (U : Set (EuclideanSpace ℝ (Fin d))) (hbal : IsBalanced U)
    (hU : ∀ u ∈ U, (∃ x ∈ X, IsUnitOutwardNormal K x u) ∧
      ((fun x => inner ℝ u x) '' (X : Set _)).ncard ≤ 3) :
    (3 : ℝ) ≤ volumeRatio K X := by
  have _hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  by_contra! hVlt
  have hXK : (X : Set _) ⊆ K := hX.trans hK.frontier_subset
  let N : ℕ := Fintype.card ↥X
  have hN_eq : N = X.card := Fintype.card_coe X
  have hN : 3 ≤ N := by
    rw [hN_eq]
    exact hm.trans (minLights_le_card hK X)
  have hN1 : 1 ≤ N := by omega
  let eX : Fin N ≃ ↥X := (Fintype.equivFin ↥X).symm
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun k => (eX k).1
  have hxX : ∀ k : Fin N, x k ∈ X := fun k => (eX k).2
  have hxK : ∀ k : Fin N, x k ∈ K := fun k => hXK (hxX k)
  have hx_surj : ∀ y ∈ X, ∃ k : Fin N, x k = y := by
    intro y hy
    refine ⟨eX.symm ⟨y, hy⟩, ?_⟩
    simp [x]
  -- Apply Lemma 7.1 with Q = ∅ and r = 3
  obtain ⟨w, g, hg_fin, hg_ne, hg_int, hg_grid⟩ :=
    lemma_7_1_grid hK (Finset.empty_subset X) (by norm_num : 1 ≤ 3)
      (by simpa [volumeRatio_empty] using hVlt) x
      (fun k => by simp [hxX k]) vanderCol
  have hg_eq : ∀ m : Fin N → ℤ,
      ∑ k : Fin N, ∑ j : Fin 3, vanderCol k j * g (m - gridUnit k) j = 0 := by
    intro m
    exact hg_grid m (by simp)
  -- Step 1: Laurent cross-product factorization g_poly = cross3 F H₀
  let F : Fin 3 → Laurent N :=
    fun j => ∑ k : Fin N, AddMonoidAlgebra.single (gridUnit k) (vanderCol k j)
  let supp_g : Finset (Fin N → ℤ) := hg_fin.toFinset
  let g_poly : Fin 3 → Laurent N :=
    fun j => ∑ n ∈ supp_g, AddMonoidAlgebra.single n (g n j)
  have hg_coeff : ∀ (j : Fin 3) (n : Fin N → ℤ), (g_poly j).coeff n = g n j := by
    intro j n
    dsimp only [g_poly]
    rw [coeff_sum_apply]
    by_cases hn : n ∈ supp_g
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Finsupp.single_apply, hbn.symm]
      · intro hnot; exact absurd hn hnot
    · have hgn0 : g n = 0 := by
        simpa [supp_g, Function.mem_support] using hn
      rw [hgn0, Pi.zero_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      simp [Finsupp.single_apply, hbn]
  have hg_poly_int : ∀ j : Fin 3, ∀ n ∈ (g_poly j).coeff.support,
      gridPoint w x n ∈ interior K := by
    intro j n hn
    rw [Finsupp.mem_support_iff, hg_coeff] at hn
    exact hg_int n (fun h0 => hn (by simp [h0]))
  have hF_dot_g : F 0 * g_poly 0 + F 1 * g_poly 1 + F 2 * g_poly 2 = 0 := by
    ext m
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hmul_j : ∀ j : Fin 3,
        (F j * g_poly j).coeff m = ∑ k : Fin N, vanderCol k j * g (m - gridUnit k) j := by
      intro j
      dsimp only [F]
      rw [Finset.sum_mul, coeff_sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hg_coeff, neg_add_eq_sub]
    change (F 0 * g_poly 0 + F 1 * g_poly 1 + F 2 * g_poly 2).coeff m = 0
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul_j]
    have hswap : ∑ k : Fin N, ∑ j : Fin 3, vanderCol k j * g (m - gridUnit k) j =
        (∑ k : Fin N, vanderCol k 0 * g (m - gridUnit k) 0) +
        (∑ k : Fin N, vanderCol k 1 * g (m - gridUnit k) 1) +
        (∑ k : Fin N, vanderCol k 2 * g (m - gridUnit k) 2) := by
      rw [Finset.sum_comm]
      simp [Fin.sum_univ_three]
    rw [← hswap, hg_eq m]
  obtain ⟨H₀, hH₀_eq⟩ := laurent_cross_factor hN g_poly hF_dot_g
  have hcross_H₀ : cross3 F H₀ = g_poly := hH₀_eq.symm
  -- Step 2: Scalar P_u(u) and c₀(s, u) on Ω_s, local constancy, finite support
  let P_raw : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1} → Laurent N :=
    fun u => Classical.choose
      (exists_laurent_height_descent hN hK w x g_poly H₀ hcross_H₀ hg_poly_int u.1 u.2)
  have hP_raw : ∀ u : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1},
      ∀ j : Fin 3, ∀ n ∈ (H₀ j - P_raw u * F j).coeff.support,
        inner ℝ u.1 (gridPoint w x n) < supportFun K u.1 - maxInner hN1 x u.1 :=
    fun u => Classical.choose_spec
      (exists_laurent_height_descent hN hK w x g_poly H₀ hcross_H₀ hg_poly_int u.1 u.2)
  let c₀ : (Fin N → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s u => if hu : ‖u‖ = 1 then (P_raw ⟨u, hu⟩).coeff s else 0
  let V_open : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1} → Set (EuclideanSpace ℝ (Fin d)) :=
    fun u₀ =>
      let S_rem := ((H₀ 0 - P_raw u₀ * F 0).coeff.support ∪
        (H₀ 1 - P_raw u₀ * F 1).coeff.support) ∪
        (H₀ 2 - P_raw u₀ * F 2).coeff.support
      ⋂ n ∈ S_rem, {u | inner ℝ u (gridPoint w x n) < supportFun K u - maxInner hN1 x u}
  have hV_isOpen : ∀ u₀, IsOpen (V_open u₀) := by
    intro u₀
    refine isOpen_biInter_finset fun n _ => ?_
    exact isOpen_lt (continuous_id.inner continuous_const)
      ((continuous_supportFun hK).sub (continuous_maxInner hN1 x))
  have hu₀_in_V : ∀ u₀ : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1}, u₀.1 ∈ V_open u₀ := by
    intro u₀
    simp only [V_open, Set.mem_iInter, Finset.mem_union]
    rintro n ((hn0 | hn1) | hn2)
    · exact hP_raw u₀ 0 n hn0
    · exact hP_raw u₀ 1 n hn1
    · exact hP_raw u₀ 2 n hn2
  have hV_works : ∀ (u₀ : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1})
      (u : EuclideanSpace ℝ (Fin d)),
      u ∈ V_open u₀ →
      ∀ j : Fin 3, ∀ n ∈ (H₀ j - P_raw u₀ * F j).coeff.support,
        inner ℝ u (gridPoint w x n) < supportFun K u - maxInner hN1 x u := by
    intro u₀ u huV j n hn
    simp only [V_open, Set.mem_iInter, Finset.mem_union] at huV
    fin_cases j
    · exact huV n (Or.inl (Or.inl hn))
    · exact huV n (Or.inl (Or.inr hn))
    · exact huV n (Or.inr hn)
  have hc₀_on_V : ∀ (u₀ : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1})
      (s : Fin N → ℤ) (u : EuclideanSpace ℝ (Fin d)),
      u ∈ omegaCap hN1 K w x s ∩ V_open u₀ →
      c₀ s u = (P_raw u₀).coeff s := by
    rintro u₀ s u ⟨⟨hu1, hs_om⟩, huV⟩
    dsimp only [c₀]
    rw [dif_pos hu1]
    exact laurent_coeff_unique_on_omega hN w x H₀ u (P_raw ⟨u, hu1⟩) (P_raw u₀)
      (hP_raw ⟨u, hu1⟩) (hV_works u₀ u huV) hs_om
  have hc₀_fin : {s : Fin N → ℤ | ∃ u ∈ omegaCap hN1 K w x s, c₀ s u ≠ 0}.Finite := by
    let Sph : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hSph_cov : Sph ⊆ ⋃ u₀ : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1}, V_open u₀ := by
      intro u hu
      have hu1 : ‖u‖ = 1 := by simpa [Sph] using hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu1⟩, hu₀_in_V ⟨u, hu1⟩⟩
    obtain ⟨T_cov, hT_cov⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).elim_finite_subcover V_open
        hV_isOpen hSph_cov
    let S_all : Finset (Fin N → ℤ) := T_cov.biUnion (fun u₀ => (P_raw u₀).coeff.support)
    refine S_all.finite_toSet.subset ?_
    rintro s ⟨u, hu_om, hc_ne⟩
    have hu_sph : u ∈ Sph := by simp [Sph, hu_om.1]
    have hu_union := hT_cov hu_sph
    simp only [Set.mem_iUnion] at hu_union
    obtain ⟨u₀, hu₀_T, hu_V⟩ := hu_union
    have heq := hc₀_on_V u₀ s u ⟨hu_om, hu_V⟩
    rw [heq] at hc_ne
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u₀, hu₀_T, Finsupp.mem_support_iff.mpr hc_ne⟩)
  -- Step 3: Constancy on sphereCap(s, i) and blocked-set normalization
  have hc₀_const_cap : ∀ (s : Fin N → ℤ) (i : Fin N)
      {u₁ u₂ : EuclideanSpace ℝ (Fin d)},
      u₁ ∈ sphereCap K w x s i → u₂ ∈ sphereCap K w x s i →
      c₀ s u₁ = c₀ s u₂ := by
    intro s i u₁ u₂ hu₁ hu₂
    refine constant_on_preconnected (isPreconnected_sphereCap hK w x s i)
      (fun u hu => ?_) hu₂ hu₁
    refine ⟨V_open ⟨u, hu.1⟩, hV_isOpen ⟨u, hu.1⟩, hu₀_in_V ⟨u, hu.1⟩, ?_⟩
    rintro y ⟨hy_cap, hy_V⟩
    have h1 := hc₀_on_V ⟨u, hu.1⟩ s y ⟨sphereCap_subset_omegaCap hN1 K w x s i hy_cap, hy_V⟩
    have h2 := hc₀_on_V ⟨u, hu.1⟩ s u
      ⟨sphereCap_subset_omegaCap hN1 K w x s i hu, hu₀_in_V ⟨u, hu.1⟩⟩
    exact h1.trans h2.symm
  let c₀_val : (Fin N → ℤ) → Fin N → ℝ :=
    fun s i => if hne : (sphereCap K w x s i).Nonempty then c₀ s (Classical.choose hne) else 0
  have hc₀_eq_val : ∀ (s : Fin N → ℤ) (i : Fin N) (u : EuclideanSpace ℝ (Fin d)),
      u ∈ sphereCap K w x s i → c₀ s u = c₀_val s i := by
    intro s i u hu
    have hne : (sphereCap K w x s i).Nonempty := ⟨u, hu⟩
    dsimp only [c₀_val]
    rw [dif_pos hne]
    exact hc₀_const_cap s i hu (Classical.choose_spec hne)
  let hasBlockedVal : (Fin N → ℤ) → ℝ → Prop :=
    fun s α => isBlockedIdx K x
      (Finset.univ.filter (fun i => (sphereCap K w x s i).Nonempty ∧ c₀_val s i = α))
  let α_blk : (Fin N → ℤ) → ℝ :=
    fun s => if h : ∃ α : ℝ, hasBlockedVal s α then Classical.choose h else 0
  have hα_fin : {s : Fin N → ℤ | α_blk s ≠ 0}.Finite := by
    refine hc₀_fin.subset ?_
    intro s hs
    change α_blk s ≠ 0 at hs
    dsimp only [α_blk] at hs
    by_cases hex : ∃ α : ℝ, hasBlockedVal s α
    · rw [dif_pos hex] at hs
      have hblk : hasBlockedVal s (Classical.choose hex) := Classical.choose_spec hex
      obtain ⟨i, hi⟩ := blocked_nonempty hblk
      obtain ⟨_, hi_ne, hi_val⟩ := Finset.mem_filter.mp hi
      obtain ⟨u, hu⟩ := hi_ne
      refine ⟨u, sphereCap_subset_omegaCap hN1 K w x s i hu, ?_⟩
      rw [hc₀_eq_val s i u hu, hi_val]
      exact hs
    · rw [dif_neg hex] at hs
      exact absurd rfl hs
  let P_blk : Laurent N := ∑ s ∈ hα_fin.toFinset, AddMonoidAlgebra.single s (α_blk s)
  have hP_blk_coeff : ∀ s : Fin N → ℤ, P_blk.coeff s = α_blk s := by
    intro s
    dsimp only [P_blk]
    rw [coeff_sum_apply]
    by_cases hs : s ∈ hα_fin.toFinset
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hbs; simp [Finsupp.single_apply, hbs.symm]
      · intro hnot; exact absurd hs hnot
    · have h0 : α_blk s = 0 := by simpa using hs
      rw [h0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbs : b ≠ s := fun h => hs (h ▸ hb)
      simp [Finsupp.single_apply, hbs]
  let H : Fin 3 → Laurent N := fun j => H₀ j - P_blk * F j
  have hcross_H : cross3 F H = g_poly := by
    dsimp only [H]
    rw [cross3_sub_mul]
    exact hcross_H₀
  let P_u : {u : EuclideanSpace ℝ (Fin d) // ‖u‖ = 1} → Laurent N :=
    fun u => P_raw u - P_blk
  let c : (Fin N → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ := fun s u => c₀ s u - α_blk s
  let c_val : (Fin N → ℤ) → Fin N → ℝ := fun s i => c₀_val s i - α_blk s
  have hc_eq_val : ∀ (s : Fin N → ℤ) (i : Fin N) (u : EuclideanSpace ℝ (Fin d)),
      u ∈ sphereCap K w x s i → c s u = c_val s i := by
    intro s i u hu
    dsimp only [c, c_val]
    rw [hc₀_eq_val s i u hu]
  have hc_fin : {s : Fin N → ℤ | ∃ u ∈ omegaCap hN1 K w x s, c s u ≠ 0}.Finite := by
    refine (hc₀_fin.union hα_fin).subset ?_
    rintro s ⟨u, hu, hc_ne⟩
    dsimp only [c] at hc_ne
    by_cases h1 : c₀ s u = 0
    · right
      intro h2
      apply hc_ne; rw [h1, h2, sub_zero]
    · left
      exact ⟨u, hu, h1⟩
  have hEq_8_1 : ∀ (n : Fin N → ℤ) (u : EuclideanSpace ℝ (Fin d)) (hu1 : ‖u‖ = 1),
      supportFun K u ≤ inner ℝ u (gridPoint w x n) + maxInner hN1 x u →
      ∀ j : Fin 3, (H j).coeff n = ∑ k : Fin N, c (n - gridUnit k) u * vanderCol k j := by
    intro n u hu1 hge j
    have hrem0 : (H j - P_u ⟨u, hu1⟩ * F j).coeff n = 0 := by
      have heq_rem : H j - P_u ⟨u, hu1⟩ * F j = H₀ j - P_raw ⟨u, hu1⟩ * F j := by
        dsimp only [H, P_u]; ring
      rw [heq_rem]
      by_contra hnz
      have hlt := hP_raw ⟨u, hu1⟩ j n (Finsupp.mem_support_iff.mpr hnz)
      linarith
    have hHj : (H j).coeff n = (P_u ⟨u, hu1⟩ * F j).coeff n :=
      sub_eq_zero.mp (by rw [← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub, hrem0])
    rw [hHj]
    dsimp only [F]
    rw [Finset.mul_sum, coeff_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsingle : AddMonoidAlgebra.single (gridUnit k) (vanderCol k j) =
        cL (vanderCol k j) * lVar k := by
      rw [lVar, cL_mul_single, mul_one]
    rw [hsingle, ← mul_assoc, mul_comm (P_u ⟨u, hu1⟩), mul_assoc, coeff_cL_mul,
      coeff_mul_lVar, mul_comm]
    congr 1
    dsimp only [P_u, c, c₀]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hP_blk_coeff, dif_pos hu1]
  have hblk_norm_zero : ∀ (s : Fin N → ℤ) (A : Finset (Fin N)) (β : ℝ),
      isBlockedIdx K x A →
      (∀ i ∈ A, (sphereCap K w x s i).Nonempty ∧ c_val s i = β) →
      β = 0 := by
    intro s A β hblkA hA
    let A_full : Finset (Fin N) :=
      Finset.univ.filter (fun i => (sphereCap K w x s i).Nonempty ∧ c₀_val s i = β + α_blk s)
    have hsub : A ⊆ A_full := by
      intro i hi
      obtain ⟨hne_i, hval_i⟩ := hA i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i, ?_⟩
      dsimp only [c_val] at hval_i
      linarith
    have hblk_full : hasBlockedVal s (β + α_blk s) := by
      intro ⟨v, hv⟩
      exact hblkA ⟨v, fun i hi => hv i (hsub hi)⟩
    have hex : ∃ α : ℝ, hasBlockedVal s α := ⟨β + α_blk s, hblk_full⟩
    have hα_spec : hasBlockedVal s (α_blk s) := by
      dsimp only [α_blk]; rw [dif_pos hex]; exact Classical.choose_spec hex
    have heq : β + α_blk s = α_blk s :=
      blocked_values_eq hK w hxK s (c₀ s) (c₀_val s) (hc₀_eq_val s)
        hblk_full hα_spec
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi => (Finset.mem_filter.mp hi).2)
    linarith
  -- Step 4: Witness comparison via Lemma 7.2 ⇒ H = 0 ⇒ g = 0
  have hwitness_cap : ∀ (m : Fin N → ℤ) (i : Fin N) (u : EuclideanSpace ℝ (Fin d)),
      IsUnitOutwardNormal K (x i) u →
      0 ≤ inner ℝ u (gridPoint w x m) →
      (∀ k : Fin N, u ∈ sphereCap K w x (m - gridUnit k) i) ∧
      (∀ j : Fin 3, (H j).coeff m = ∑ k : Fin N, c_val (m - gridUnit k) i * vanderCol k j) := by
    intro m i u ⟨_, hu1, hu_supp⟩ hum_nn
    have hsup_eq : supportFun K u = inner ℝ u (x i) :=
      le_antisymm ((supportFun_le_iff hK u _).mpr hu_supp) (le_supportFun hK u (hxK i))
    have hcaps : ∀ k : Fin N, u ∈ sphereCap K w x (m - gridUnit k) i := by
      intro k
      refine ⟨hu1, ?_⟩
      rw [hsup_eq, gridPoint_sub_unit, inner_add_right, real_inner_smul_right, inner_sub_right]
      linarith [hu_supp (x k) (hxK k)]
    refine ⟨hcaps, fun j => ?_⟩
    have hge : supportFun K u ≤ inner ℝ u (gridPoint w x m) + maxInner hN1 x u := by
      rw [hsup_eq]
      linarith [le_maxInner hN1 x u i]
    rw [hEq_8_1 m u hu1 hge j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc_eq_val (m - gridUnit k) i u (hcaps k)]
  have hH_zero : H = 0 := by
    ext j_idx n₀
    simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    let t₀ : EuclideanSpace ℝ (Fin d) := gridPoint w x n₀
    -- Balanced U gives u₀ ∈ U with 0 ≤ inner ℝ u₀ t₀
    have hex_u₀ : ∃ u₀ ∈ U, 0 ≤ inner ℝ u₀ t₀ := by
      by_contra! hneg
      have hconv_neg : Convex ℝ {y : EuclideanSpace ℝ (Fin d) | inner ℝ y t₀ < 0} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_setOf_eq, inner_add_left, real_inner_smul_left] at hy₁ hy₂ ⊢
        rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
      have h0_neg : (0 : EuclideanSpace ℝ (Fin d)) ∈
          {y : EuclideanSpace ℝ (Fin d) | inner ℝ y t₀ < 0} :=
        convexHull_min (fun u hu => hneg u hu) hconv_neg hbal
      simp at h0_neg
    obtain ⟨u₀, hu₀U, hu₀_t₀⟩ := hex_u₀
    obtain ⟨⟨x₀_pt, hx₀X, hu₀_norm_pt⟩, hu₀_3val⟩ := hU u₀ hu₀U
    obtain ⟨i₀, hi₀_eq⟩ := hx_surj x₀_pt hx₀X
    rw [← hi₀_eq] at hu₀_norm_pt
    let M_n₀ : Finset (Fin N) := Finset.univ.filter (fun i => ¬ Illuminates K t₀ (x i))
    have hM_blk : isBlockedIdx K x M_n₀ := by
      intro ⟨v₁, hv₁⟩
      let V : Finset (EuclideanSpace ℝ (Fin d)) := {t₀, v₁}
      have hV_il : IlluminatesSet K V (X : Set _) := by
        intro y hy
        obtain ⟨i, rfl⟩ := hx_surj y hy
        by_cases hil : Illuminates K t₀ (x i)
        · exact ⟨t₀, Finset.mem_insert_self t₀ {v₁}, hil⟩
        · have hiM : i ∈ M_n₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hil⟩
          exact ⟨v₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁), hv₁ i hiM⟩
      have hle : minLights K X ≤ V.card := minLights_le_of_illuminatesSet hV_il
      have hV2 : V.card ≤ 2 := Finset.card_le_two
      omega
    -- Compare i₀ with every j₁ ∈ M_n₀ via Lemma 7.2
    have hall_M : ∀ j₁ ∈ M_n₀,
        (∀ k : Fin N, (sphereCap K w x (n₀ - gridUnit k) j₁).Nonempty) ∧
        (∀ k : Fin N, c_val (n₀ - gridUnit k) j₁ = c_val (n₀ - gridUnit k) i₀) := by
      intro j₁ hj₁
      have hj₁_not : ¬ Illuminates K t₀ (x j₁) := (Finset.mem_filter.mp hj₁).2
      obtain ⟨u₁, hu₁_norm, hu₁_t₀⟩ :=
        exists_unitOutwardNormal_of_not_illuminates hK (hxK j₁) hj₁_not
      have hw₁ := (hwitness_cap n₀ j₁ u₁ hu₁_norm hu₁_t₀).1
      refine ⟨fun k => ⟨u₁, hw₁ k⟩, ?_⟩
      by_contra hdiff_k
      push_neg at hdiff_k
      let D : Fin N → Fin 2 → ℝ :=
        fun k => ![inner ℝ u₀ (x i₀) - inner ℝ u₀ (x k),
                   inner ℝ u₁ (x j₁) - inner ℝ u₁ (x k)]
      let b : (Fin N → ℤ) → Fin 2 → ℝ :=
        fun m => ![inner ℝ u₀ (gridPoint w x m), inner ℝ u₁ (gridPoint w x m)]
      let a_fn : (Fin N → ℤ) → Fin N → ℝ := fun m k => c_val (m - gridUnit k) i₀
      let a'_fn : (Fin N → ℤ) → Fin N → ℝ := fun m k => c_val (m - gridUnit k) j₁
      have hb_shift : ∀ n k l,
          b (n + gridUnit l - gridUnit k) = fun idx => b n idx + D k idx - D l idx := by
        intro n k l
        ext idx
        have hgp : gridPoint w x (n + gridUnit l - gridUnit k) =
            gridPoint w x n + x l - x k := by
          rw [gridPoint_sub_unit, gridPoint_add_unit]
        fin_cases idx <;>
          simp [b, D, hgp, inner_sub_right, inner_add_right] <;> ring
      have hrep : ∀ m, (∀ idx : Fin 2, 0 ≤ b m idx) →
          (fun j => ∑ k, a_fn m k * vanderCol k j) =
          (fun j => ∑ k, a'_fn m k * vanderCol k j) := by
        intro m hm_nn
        have hm0 : 0 ≤ inner ℝ u₀ (gridPoint w x m) := hm_nn 0
        have hm1 : 0 ≤ inner ℝ u₁ (gridPoint w x m) := hm_nn 1
        ext j
        have h1 := (hwitness_cap m i₀ u₀ hu₀_norm_pt hm0).2 j
        have h2 := (hwitness_cap m j₁ u₁ hu₁_norm hm1).2 j
        dsimp only [a_fn, a'_fn]
        rw [← h1, ← h2]
      have hfin : {m : Fin N → ℤ | (∀ idx, 0 ≤ b m idx) ∧ a_fn m ≠ a'_fn m}.Finite := by
        let S_fin := {s : Fin N → ℤ | ∃ u ∈ omegaCap hN1 K w x s, c s u ≠ 0}
        have hU_fin : (⋃ k : Fin N, (fun s => s + gridUnit k) '' S_fin).Finite :=
          Set.finite_iUnion fun k => hc_fin.image (fun s => s + gridUnit k)
        refine hU_fin.subset ?_
        rintro m ⟨hm_nn, hne_m⟩
        have hk_ex : ∃ k : Fin N, a_fn m k ≠ a'_fn m k := by
          by_contra! hall_eq
          exact hne_m (funext hall_eq)
        obtain ⟨k, hk_ne⟩ := hk_ex
        have hc0_m := (hwitness_cap m i₀ u₀ hu₀_norm_pt (hm_nn 0)).1 k
        have hc1_m := (hwitness_cap m j₁ u₁ hu₁_norm (hm_nn 1)).1 k
        have hval0 := hc_eq_val (m - gridUnit k) i₀ u₀ hc0_m
        have hval1 := hc_eq_val (m - gridUnit k) j₁ u₁ hc1_m
        have hs_mem : m - gridUnit k ∈ S_fin := by
          by_cases h0 : c (m - gridUnit k) u₀ = 0
          · refine ⟨u₁, sphereCap_subset_omegaCap hN1 K w x (m - gridUnit k) j₁ hc1_m, ?_⟩
            intro h1
            apply hk_ne
            dsimp only [a_fn, a'_fn]
            rw [← hval0, ← hval1, h0, h1]
          · exact ⟨u₀, sphereCap_subset_omegaCap hN1 K w x (m - gridUnit k) i₀ hc0_m, h0⟩
        exact Set.mem_iUnion.mpr ⟨k, m - gridUnit k, hs_mem, sub_add_cancel m (gridUnit k)⟩
      have hmove : ∀ m k l, (∀ idx, 0 ≤ b m idx) →
          (∀ idx, 0 ≤ b (m + gridUnit l - gridUnit k) idx) →
          a_fn (m + gridUnit l - gridUnit k) l - a'_fn (m + gridUnit l - gridUnit k) l =
            a_fn m k - a'_fn m k := by
        intro m k l _ _
        have hidx : m + gridUnit l - gridUnit k - gridUnit l = m - gridUnit k := by abel
        simp only [a_fn, a'_fn, hidx]
      have hne_n₀ : ∃ m, (∀ idx, 0 ≤ b m idx) ∧ a_fn m ≠ a'_fn m := by
        refine ⟨n₀, ?_, ?_⟩
        · intro idx
          fin_cases idx
          · exact hu₀_t₀
          · exact hu₁_t₀
        · obtain ⟨k, hk_ne⟩ := hdiff_k
          intro heq
          exact hk_ne (congr_fun heq k).symm
      have hpareto :=
        lemma_7_2_pareto hN vanderCol linearIndependent_vanderCol D b hb_shift
          a_fn a'_fn hrep hfin hmove hne_n₀
      dsimp only at hpareto
      let S_D : Set (Fin 2 → ℝ) := Set.range D
      let M_min : Set (Fin 2 → ℝ) :=
        {τ ∈ S_D | ∀ τ' ∈ S_D, (∀ idx, τ' idx ≤ τ idx) → τ' = τ}
      let T_vals : Set ℝ :=
        (fun r => inner ℝ u₀ (x i₀) - r) '' ((fun y => inner ℝ u₀ y) '' (X : Set _))
      have hT_fin : T_vals.Finite :=
        ((X.finite_toSet.image (fun y => inner ℝ u₀ y)).image _)
      have hT_card : T_vals.ncard ≤ 3 :=
        (Set.ncard_image_le (X.finite_toSet.image _)).trans hu₀_3val
      have hM_le_T : M_min.ncard ≤ T_vals.ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun τ => τ 0) ?_ ?_ hT_fin
        · rintro τ ⟨⟨k, rfl⟩, _⟩
          exact ⟨inner ℝ u₀ (x k), Set.mem_image_of_mem _ (hxX k), rfl⟩
        · rintro τ₁ ⟨hτ₁S, hτ₁min⟩ τ₂ ⟨hτ₂S, hτ₂min⟩ h0eq
          rcases le_total (τ₁ 1) (τ₂ 1) with h12 | h21
          · refine hτ₂min τ₁ hτ₁S fun idx => ?_
            fin_cases idx
            · exact h0eq.le
            · exact h12
          · refine (hτ₁min τ₂ hτ₂S fun idx => ?_).symm
            fin_cases idx
            · exact h0eq.symm.le
            · exact h21
      have hM_le_3 : M_min.ncard ≤ 3 := hM_le_T.trans hT_card
      change 4 ≤ M_min.ncard at hpareto
      omega
    have hc_i₀_zero : ∀ k : Fin N, c_val (n₀ - gridUnit k) i₀ = 0 := by
      intro k
      exact hblk_norm_zero (n₀ - gridUnit k) M_n₀ (c_val (n₀ - gridUnit k) i₀) hM_blk
        fun j₁ hj₁ => ⟨(hall_M j₁ hj₁).1 k, (hall_M j₁ hj₁).2 k⟩
    rw [(hwitness_cap n₀ i₀ u₀ hu₀_norm_pt hu₀_t₀).2 j_idx]
    simp [hc_i₀_zero]
  have hg_poly_zero : g_poly = 0 := by
    rw [← hcross_H, hH_zero]
    ext j n
    fin_cases j <;> simp [cross3]
  obtain ⟨n_nz, hgn_nz⟩ := hg_ne
  apply hgn_nz
  ext j
  rw [← hg_coeff j n_nz, hg_poly_zero]
  rfl

section FourLevelHelpers

private lemma exposed_face_eq_convexHull
    {S : Finset (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (hsupp : ∀ z ∈ K, inner ℝ u z ≤ c) :
    {z ∈ K | inner ℝ u z = c} =
      convexHull ℝ ((S.filter (fun s => inner ℝ u s = c) : Finset _) : Set _) := by
  let T : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun s => inner ℝ u s = c)
  have hK_conv : Convex ℝ K := by
    rw [hK]; exact convex_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin d)))
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hzK, hzc⟩
    rw [hK, Finset.convexHull_eq] at hzK
    obtain ⟨w, hw0, hw1, hwz⟩ := hzK
    rw [S.centerMass_eq_of_sum_1 id hw1] at hwz
    simp only [id_eq] at hwz
    have hsum_diff : ∑ s ∈ S, w s * (c - inner ℝ u s) = 0 := by
      have h1 : ∑ s ∈ S, w s * (c - inner ℝ u s) =
          (∑ s ∈ S, w s) * c - inner ℝ u (∑ s ∈ S, w s • s) := by
        rw [Finset.sum_mul, inner_sum]
        simp_rw [real_inner_smul_right, mul_sub]
        rw [Finset.sum_sub_distrib]
      rw [h1, hw1, one_mul, hwz, hzc, sub_self]
    have hterm_nn : ∀ s ∈ S, 0 ≤ w s * (c - inner ℝ u s) := by
      intro s hs
      have hsK : s ∈ K := by
        rw [hK]; exact subset_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin d))) hs
      exact mul_nonneg (hw0 s hs) (sub_nonneg.mpr (hsupp s hsK))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_diff
    have hw_zero_outside : ∀ s ∈ S, s ∉ T → w s = 0 := by
      intro s hs hsT
      simp only [T, Finset.mem_filter, hs, true_and] at hsT
      have hne : c - inner ℝ u s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsT)
      exact (mul_eq_zero.mp (hterm_zero s hs)).resolve_right hne
    have hw1_T : ∑ s ∈ T, w s = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ S) hw_zero_outside
    have hwz_T : ∑ s ∈ T, w s • s = z := by
      rw [← hwz]
      exact Finset.sum_subset (Finset.filter_subset _ S) fun s hs hsT => by
        rw [hw_zero_outside s hs hsT, zero_smul]
    rw [← hwz_T]
    exact (convex_convexHull ℝ (↑T : Set (EuclideanSpace ℝ (Fin d)))).sum_mem
      (fun s hs => hw0 s (Finset.filter_subset _ S hs)) hw1_T
      (fun s hs => subset_convexHull ℝ (↑T : Set (EuclideanSpace ℝ (Fin d))) hs)
  · refine convexHull_min ?_ ?_
    · intro s hs
      obtain ⟨hsS, hsc⟩ := Finset.mem_filter.mp hs
      refine ⟨?_, hsc⟩
      rw [hK]; exact subset_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin d))) hsS
    · rintro z₁ ⟨hz₁K, hz₁c⟩ z₂ ⟨hz₂K, hz₂c⟩ a b ha hb hab
      refine ⟨hK_conv hz₁K hz₂K ha hb hab, ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hz₁c, hz₂c]
      calc a * c + b * c = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

private lemma mem_orth_vectorSpan_of_const
    (T : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (hconst : ∀ s ∈ T, inner ℝ w s = c) :
    w ∈ (vectorSpan ℝ T)ᗮ := by
  have hle : vectorSpan ℝ T ≤ (Submodule.span ℝ {w})ᗮ := by
    rw [vectorSpan_def ℝ T, Submodule.span_le]
    rintro v ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp only
    rw [vsub_eq_sub, real_inner_comm, inner_sub_right, hconst p₁ hp₁, hconst p₂ hp₂, sub_self]
  rw [Submodule.mem_orthogonal']
  intro v hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)

private lemma tilt_along
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (x v w₀ w_base ξ : EuclideanSpace ℝ (Fin d))
    (hw_ne : w_base ≠ 0) (horth : inner ℝ w_base ξ = 0)
    (hw_supp : ∀ s ∈ S, inner ℝ w_base s ≤ inner ℝ w_base x)
    (hw_v : 0 ≤ inner ℝ w_base v) (hξ_v : 0 ≤ inner ℝ ξ v)
    (hTw : S.filter (fun s => inner ℝ w₀ s = inner ℝ w₀ x) ⊆
      S.filter (fun s => inner ℝ w_base s = inner ℝ w_base x))
    (hξ_Tw : ∀ s ∈ S.filter (fun s => inner ℝ w₀ s = inner ℝ w₀ x),
      inner ℝ ξ s = inner ℝ ξ x)
    (hξ_pos : ∃ s ∈ S, inner ℝ ξ x < inner ℝ ξ s) :
    ∃ w' : EuclideanSpace ℝ (Fin d),
      w' ≠ 0 ∧
      (∀ s ∈ S, inner ℝ w' s ≤ inner ℝ w' x) ∧
      0 ≤ inner ℝ w' v ∧
      (S.filter (fun s => inner ℝ w₀ s = inner ℝ w₀ x)).card <
        (S.filter (fun s => inner ℝ w' s = inner ℝ w' x)).card := by
  let S_pos := S.filter (fun s => inner ℝ ξ x < inner ℝ ξ s)
  have hS_pos_ne : S_pos.Nonempty := by
    obtain ⟨s, hs, hlt⟩ := hξ_pos
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩⟩
  let ratio : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s => (inner ℝ w_base x - inner ℝ w_base s) / (inner ℝ ξ s - inner ℝ ξ x)
  let t_star : ℝ := S_pos.inf' hS_pos_ne ratio
  obtain ⟨s₁, hs₁_pos, ht_eq⟩ := Finset.exists_mem_eq_inf' hS_pos_ne ratio
  have ht_nn : 0 ≤ t_star := by
    dsimp only [t_star]
    rw [ht_eq]
    obtain ⟨hs₁S, hs₁_lt⟩ := Finset.mem_filter.mp hs₁_pos
    exact div_nonneg (sub_nonneg.mpr (hw_supp s₁ hs₁S)) (sub_pos.mpr hs₁_lt).le
  let w' : EuclideanSpace ℝ (Fin d) := w_base + t_star • ξ
  have hw'_ne : w' ≠ 0 := by
    intro h0
    have hin : inner ℝ w_base w' = 0 := by simp [h0]
    dsimp only [w'] at hin
    rw [inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero] at hin
    exact hw_ne (inner_self_eq_zero.mp hin)
  have hw'_v : 0 ≤ inner ℝ w' v := by
    dsimp only [w']
    rw [inner_add_left, real_inner_smul_left]
    exact add_nonneg hw_v (mul_nonneg ht_nn hξ_v)
  have hw'_supp : ∀ s ∈ S, inner ℝ w' s ≤ inner ℝ w' x := by
    intro s hs
    dsimp only [w']
    simp only [inner_add_left, real_inner_smul_left]
    by_cases hlt : inner ℝ ξ x < inner ℝ ξ s
    · have hs_mem : s ∈ S_pos := Finset.mem_filter.mpr ⟨hs, hlt⟩
      have hle : t_star ≤ ratio s := Finset.inf'_le ratio hs_mem
      dsimp only [ratio] at hle
      rw [le_div_iff₀ (sub_pos.mpr hlt)] at hle
      linarith
    · push_neg at hlt
      have h1 : t_star * (inner ℝ ξ s - inner ℝ ξ x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_nn (sub_nonpos.mpr hlt)
      linarith [hw_supp s hs]
  refine ⟨w', hw'_ne, hw'_supp, hw'_v, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · intro s hs
    have hs_base := hTw hs
    obtain ⟨hsS, hsw⟩ := Finset.mem_filter.mp hs_base
    have hsξ := hξ_Tw s hs
    refine Finset.mem_filter.mpr ⟨hsS, ?_⟩
    dsimp only [w']
    simp only [inner_add_left, real_inner_smul_left, hsw, hsξ]
  · intro hsub
    obtain ⟨hs₁S, hs₁_lt⟩ := Finset.mem_filter.mp hs₁_pos
    have hs₁_in_w' : s₁ ∈ S.filter (fun s => inner ℝ w' s = inner ℝ w' x) := by
      refine Finset.mem_filter.mpr ⟨hs₁S, ?_⟩
      dsimp only [w']
      simp only [inner_add_left, real_inner_smul_left]
      have hmul : t_star * (inner ℝ ξ s₁ - inner ℝ ξ x) =
          inner ℝ w_base x - inner ℝ w_base s₁ := by
        dsimp only [t_star]
        rw [ht_eq]; dsimp only [ratio]
        exact div_mul_cancel₀ _ (sub_pos.mpr hs₁_lt).ne'
      linarith
    have hs₁_in_w₀ := hsub hs₁_in_w'
    have heq := hξ_Tw s₁ hs₁_in_w₀
    linarith

private lemma exists_facet_outward_normal_nonneg
    {S : Finset (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKS : K = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hKbody : IsConvexBody K)
    {x v w₀ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K)
    (hw₀_ne : w₀ ≠ 0) (hw₀_supp : ∀ z ∈ K, inner ℝ w₀ z ≤ inner ℝ w₀ x)
    (hw₀_v : 0 ≤ inner ℝ w₀ v) :
    ∃ w : EuclideanSpace ℝ (Fin d),
      w ≠ 0 ∧
      (∀ z ∈ K, inner ℝ w z ≤ inner ℝ w x) ∧
      0 ≤ inner ℝ w v ∧
      Module.finrank ℝ (vectorSpan ℝ {z ∈ K | inner ℝ w z = inner ℝ w x}) + 1 = d := by
  let T_of : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun w => S.filter (fun s => inner ℝ w s = inner ℝ w x)
  have hsupp_from_S : ∀ w : EuclideanSpace ℝ (Fin d),
      (∀ s ∈ S, inner ℝ w s ≤ inner ℝ w x) → ∀ z ∈ K, inner ℝ w z ≤ inner ℝ w x := by
    intro w hS_le
    rw [hKS]
    show convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {z | inner ℝ w z ≤ inner ℝ w x}
    refine convexHull_min (fun s hs => hS_le s hs) ?_
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change inner ℝ w (a • z₁ + b • z₂) ≤ inner ℝ w x
    change inner ℝ w z₁ ≤ inner ℝ w x at hz₁
    change inner ℝ w z₂ ≤ inner ℝ w x at hz₂
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ w z₁ + b * inner ℝ w z₂
        ≤ a * inner ℝ w x + b * inner ℝ w x :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      _ = (a + b) * inner ℝ w x := by ring
      _ = inner ℝ w x := by rw [hab, one_mul]
  have hnot_const_S : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      ¬ (∀ s ∈ S, inner ℝ u s = inner ℝ u x) := by
    intro u hu hconst
    have hK_le : ∀ z ∈ K, inner ℝ u z ≤ inner ℝ u x :=
      hsupp_from_S u (fun s hs => (hconst s hs).le)
    have hK_neg_le : ∀ z ∈ K, inner ℝ (-u) z ≤ inner ℝ (-u) x :=
      hsupp_from_S (-u) (fun s hs => by simp [inner_neg_left, hconst s hs])
    obtain ⟨p₀, hp₀⟩ := hKbody.2.2
    have hlt := lt_supportFun_of_mem_interior hKbody hu hp₀
    have hsup_le := (supportFun_le_iff hKbody u _).mpr hK_le
    have hp₀_ge : inner ℝ u x ≤ inner ℝ u p₀ := by
      have := hK_neg_le p₀ (interior_subset hp₀)
      simp only [inner_neg_left, neg_le_neg_iff] at this
      exact this
    linarith
  suffices hind : ∀ (rem : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      S.card - (T_of w).card ≤ rem →
      w ≠ 0 →
      (∀ z ∈ K, inner ℝ w z ≤ inner ℝ w x) →
      0 ≤ inner ℝ w v →
      ∃ w' : EuclideanSpace ℝ (Fin d),
        w' ≠ 0 ∧
        (∀ z ∈ K, inner ℝ w' z ≤ inner ℝ w' x) ∧
        0 ≤ inner ℝ w' v ∧
        Module.finrank ℝ (vectorSpan ℝ {z ∈ K | inner ℝ w' z = inner ℝ w' x}) + 1 = d by
    exact hind S.card w₀ (Nat.sub_le _ _) hw₀_ne hw₀_supp hw₀_v
  intro rem
  induction rem with
  | zero =>
      intro w hrem hw_ne hw_supp _
      exfalso
      have hcard_ge : S.card ≤ (T_of w).card := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hrem)
      have hTS : T_of w = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) hcard_ge
      refine hnot_const_S w hw_ne fun s hs => ?_
      rw [← hTS] at hs
      exact (Finset.mem_filter.mp hs).2
  | succ rem ih =>
      intro w hrem hw_ne hw_supp hw_v
      have hface_eq := exposed_face_eq_convexHull hKS w (inner ℝ w x) hw_supp
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        vectorSpan ℝ (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d)))
      have hvspan_eq : vectorSpan ℝ {z ∈ K | inner ℝ w z = inner ℝ w x} = V := by
        rw [hface_eq, ← direction_affineSpan ℝ, affineSpan_convexHull, direction_affineSpan ℝ]
      have hw_orth : w ∈ Vᗮ :=
        mem_orth_vectorSpan_of_const (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d))) w (inner ℝ w x)
          fun s hs => (Finset.mem_filter.mp hs).2
      have hV_le_w : V ≤ (Submodule.span ℝ {w})ᗮ := by
        intro u hu
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
        exact (Submodule.mem_orthogonal' V w).mp hw_orth u hu
      have hfinrank_le : Module.finrank ℝ V + 1 ≤ d := by
        have h1 : Module.finrank ℝ V ≤ Module.finrank ℝ ↥(Submodule.span ℝ {w})ᗮ :=
          Submodule.finrank_mono hV_le_w
        have h2 : Module.finrank ℝ (Submodule.span ℝ {w}) +
            Module.finrank ℝ ↥(Submodule.span ℝ {w})ᗮ = d := by
          simpa [finrank_euclideanSpace_fin] using
            (Submodule.span ℝ {w}).finrank_add_finrank_orthogonal
        have h3 : Module.finrank ℝ (Submodule.span ℝ {w}) = 1 := finrank_span_singleton hw_ne
        omega
      by_cases hfinrank_eq : Module.finrank ℝ V + 1 = d
      · exact ⟨w, hw_ne, hw_supp, hw_v, hvspan_eq.symm ▸ hfinrank_eq⟩
      · have hfinrank_lt : Module.finrank ℝ V + 1 < d :=
          lt_of_le_of_ne hfinrank_le hfinrank_eq
        -- Normalize w to unit norm w₁ (preserving T_of w₁ = T_of w)
        let w₁ : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
        have hw₁_norm : ‖w₁‖ = 1 := norm_inv_smul_eq_one hw_ne
        have hw₁_ne : w₁ ≠ 0 := fun h => by simp [h] at hw₁_norm
        have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
        have hTw₁ : T_of w₁ = T_of w := by
          ext s
          simp only [T_of, w₁, Finset.mem_filter, real_inner_smul_left]
          exact and_congr_right fun _ =>
            ⟨fun h => mul_left_cancel₀ hinv_pos.ne' h, fun h => by rw [h]⟩
        have hw₁_supp : ∀ z ∈ K, inner ℝ w₁ z ≤ inner ℝ w₁ x := by
          intro z hz
          dsimp only [w₁]; rw [real_inner_smul_left, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (hw_supp z hz) hinv_pos.le
        have hw₁_v : 0 ≤ inner ℝ w₁ v := by
          dsimp only [w₁]; rw [real_inner_smul_left]
          exact mul_nonneg hinv_pos.le hw_v
        have hw₁_orth : w₁ ∈ Vᗮ := Submodule.smul_mem Vᗮ ‖w‖⁻¹ hw_orth
        -- Find unit η ∈ Vᗮ orthogonal to w₁ with 0 ≤ inner ℝ η v
        let W_sup : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := V ⊔ Submodule.span ℝ {w₁}
        have hW_lt : Module.finrank ℝ W_sup < d := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {w₁})
          change Module.finrank ℝ W_sup +
              Module.finrank ℝ ↥(V ⊓ Submodule.span ℝ {w₁}) =
              Module.finrank ℝ V + Module.finrank ℝ (Submodule.span ℝ {w₁}) at hsup
          have hsp : Module.finrank ℝ (Submodule.span ℝ {w₁}) = 1 := finrank_span_singleton hw₁_ne
          omega
        have hWorth_pos : 0 < Module.finrank ℝ ↥W_supᗮ := by
          have hsum : Module.finrank ℝ W_sup + Module.finrank ℝ ↥W_supᗮ = d := by
            simpa [finrank_euclideanSpace_fin] using W_sup.finrank_add_finrank_orthogonal
          omega
        obtain ⟨η_raw, hη_raw_ne⟩ :=
          (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hWorth_pos
        have hη_coe_ne : (η_raw : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
          fun h => hη_raw_ne (Subtype.ext h)
        let η_u : EuclideanSpace ℝ (Fin d) := ‖(η_raw : EuclideanSpace ℝ (Fin d))‖⁻¹ • η_raw.1
        have hη_u_norm : ‖η_u‖ = 1 := norm_inv_smul_eq_one hη_coe_ne
        have hη_u_mem : η_u ∈ W_supᗮ := Submodule.smul_mem _ _ η_raw.2
        let η : EuclideanSpace ℝ (Fin d) := if 0 ≤ inner ℝ η_u v then η_u else -η_u
        have hη_norm : ‖η‖ = 1 := by
          dsimp only [η]; split_ifs <;> simp [hη_u_norm]
        have hη_ne : η ≠ 0 := fun h => by simp [h] at hη_norm
        have hη_v : 0 ≤ inner ℝ η v := by
          dsimp only [η]
          split_ifs with h
          · exact h
          · rw [inner_neg_left]; linarith
        have hη_Worth : η ∈ W_supᗮ := by
          dsimp only [η]
          split_ifs
          · exact hη_u_mem
          · exact Submodule.neg_mem _ hη_u_mem
        have hη_Vorth : η ∈ Vᗮ :=
          fun u hu => hη_Worth u (Submodule.mem_sup_left hu)
        have hw₁_η_orth : inner ℝ w₁ η = 0 :=
          hη_Worth w₁ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁))
        have hx_in_face : x ∈ convexHull ℝ (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [← hface_eq]
          exact ⟨hx, rfl⟩
        have hx_aff : x ∈ affineSpan ℝ (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d))) :=
          convexHull_subset_affineSpan (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d))) hx_in_face
        have horth_on_Tw : ∀ u ∈ Vᗮ, ∀ s ∈ T_of w, inner ℝ u s = inner ℝ u x := by
          intro u hu s hs
          have hs_aff : s ∈ affineSpan ℝ (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d))) :=
            subset_affineSpan ℝ (↑(T_of w) : Set (EuclideanSpace ℝ (Fin d))) hs
          have hvsub : s -ᵥ x ∈ V :=
            vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hs_aff hx_aff
          have h0 : inner ℝ u (s - x) = 0 :=
            (Submodule.mem_orthogonal' V u).mp hu (s -ᵥ x) hvsub
          rw [inner_sub_right] at h0
          linarith
        have hcard_lt_S : (T_of w).card < S.card := by
          refine lt_of_le_of_ne (Finset.card_le_card (Finset.filter_subset _ S)) ?_
          intro heq
          have hTS : T_of w = S :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) heq.ge
          refine hnot_const_S w hw_ne fun s hs => ?_
          rw [← hTS] at hs
          exact (Finset.mem_filter.mp hs).2
        -- Either tilt directly along η, or in Case B along ±(b • w₁ - a • η)
        have hex_next : ∃ w' : EuclideanSpace ℝ (Fin d),
            w' ≠ 0 ∧ (∀ s ∈ S, inner ℝ w' s ≤ inner ℝ w' x) ∧
            0 ≤ inner ℝ w' v ∧ (T_of w).card < (T_of w').card := by
          by_cases hη_pos : ∃ s ∈ S, inner ℝ η x < inner ℝ η s
          · rw [← hTw₁]
            exact tilt_along S x v w₁ w₁ η hw₁_ne hw₁_η_orth
              (fun s hs => hw₁_supp s (by rw [hKS]; exact subset_convexHull ℝ _ hs))
              hw₁_v hη_v Finset.Subset.rfl
              (fun s hs => horth_on_Tw η hη_Vorth s (hTw₁ ▸ hs)) hη_pos
          · push_neg at hη_pos
            let a : ℝ := inner ℝ w₁ v
            let b : ℝ := inner ℝ η v
            by_cases hab0 : a = 0 ∧ b = 0
            · have hneg_pos : ∃ s ∈ S, inner ℝ (-η) x < inner ℝ (-η) s := by
                by_contra! hle
                refine hnot_const_S η hη_ne fun s hs => ?_
                have h1 := hη_pos s hs
                have h2 := hle s hs
                simp only [inner_neg_left, neg_le_neg_iff] at h2
                linarith
              rw [← hTw₁]
              exact tilt_along S x v w₁ w₁ (-η) hw₁_ne
                (by simp [inner_neg_right, hw₁_η_orth])
                (fun s hs => hw₁_supp s (by rw [hKS]; exact subset_convexHull ℝ _ hs))
                hw₁_v (by rw [inner_neg_left]; dsimp only [b] at hab0; linarith) Finset.Subset.rfl
                (fun s hs => by simp [inner_neg_left, horth_on_Tw η hη_Vorth s (hTw₁ ▸ hs)])
                hneg_pos
            · have hab_sq : 0 < a ^ 2 + b ^ 2 := by
                by_contra hle
                have h0 : a ^ 2 + b ^ 2 = 0 :=
                  le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg a) (sq_nonneg b))
                have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
                have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
                exact hab0 ⟨ha0, hb0⟩
              have hη_w₁_orth : inner ℝ η w₁ = 0 := by rw [real_inner_comm]; exact hw₁_η_orth
              have hw₁_self : inner ℝ w₁ w₁ = 1 := by
                rw [real_inner_self_eq_norm_mul_norm, hw₁_norm, mul_one]
              have hη_self : inner ℝ η η = 1 := by
                rw [real_inner_self_eq_norm_mul_norm, hη_norm, mul_one]
              let w_base : EuclideanSpace ℝ (Fin d) := a • w₁ + b • η
              let ξ₀ : EuclideanSpace ℝ (Fin d) := b • w₁ - a • η
              have hw_base_ne : w_base ≠ 0 := by
                intro h0
                have hin : inner ℝ w_base w_base = 0 := by simp [h0]
                dsimp only [w_base] at hin
                simp only [inner_add_left, inner_add_right, real_inner_smul_left,
                  real_inner_smul_right, hw₁_η_orth, hη_w₁_orth, hw₁_self, hη_self] at hin
                have : a ^ 2 + b ^ 2 = 0 := by linear_combination hin
                linarith
              have hξ₀_ne : ξ₀ ≠ 0 := by
                intro h0
                have hin : inner ℝ ξ₀ ξ₀ = 0 := by simp [h0]
                dsimp only [ξ₀] at hin
                simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
                  real_inner_smul_right, hw₁_η_orth, hη_w₁_orth, hw₁_self, hη_self] at hin
                have : a ^ 2 + b ^ 2 = 0 := by linear_combination hin
                linarith
              have horth_bξ : inner ℝ w_base ξ₀ = 0 := by
                dsimp only [w_base, ξ₀]
                simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
                  real_inner_smul_right, hw₁_η_orth, hη_w₁_orth, hw₁_self, hη_self]
                ring
              have hξ₀_v : inner ℝ ξ₀ v = 0 := by
                dsimp only [ξ₀]
                rw [inner_sub_left, real_inner_smul_left (r := b), real_inner_smul_left (r := a)]
                dsimp only [a, b]; ring
              have hw_base_v : 0 ≤ inner ℝ w_base v := by
                dsimp only [w_base]
                rw [inner_add_left, real_inner_smul_left (r := a), real_inner_smul_left (r := b)]
                have h1 : a * inner ℝ w₁ v + b * inner ℝ η v = a ^ 2 + b ^ 2 := by
                  dsimp only [a, b]; ring
                rw [h1]; exact hab_sq.le
              have hw_base_supp : ∀ s ∈ S, inner ℝ w_base s ≤ inner ℝ w_base x := by
                intro s hs
                dsimp only [w_base]
                simp only [inner_add_left, real_inner_smul_left]
                have h1 : inner ℝ w₁ s ≤ inner ℝ w₁ x :=
                  hw₁_supp s (by rw [hKS]; exact subset_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin d))) hs)
                have h2 : inner ℝ η s ≤ inner ℝ η x := hη_pos s hs
                have ha_nn : 0 ≤ a := hw₁_v
                have hb_nn : 0 ≤ b := hη_v
                exact add_le_add (mul_le_mul_of_nonneg_left h1 ha_nn)
                  (mul_le_mul_of_nonneg_left h2 hb_nn)
              have hTw_sub_base : T_of w₁ ⊆ T_of w_base := by
                intro s hs
                obtain ⟨hsS, hsw₁⟩ := Finset.mem_filter.mp hs
                have hsη := horth_on_Tw η hη_Vorth s (hTw₁ ▸ hs)
                refine Finset.mem_filter.mpr ⟨hsS, ?_⟩
                dsimp only [w_base]
                simp [inner_add_left, real_inner_smul_left, hsw₁, hsη]
              have hξ₀_Vorth : ξ₀ ∈ Vᗮ :=
                Submodule.sub_mem Vᗮ (Submodule.smul_mem Vᗮ b hw₁_orth)
                  (Submodule.smul_mem Vᗮ a hη_Vorth)
              by_cases hξ₀_pos : ∃ s ∈ S, inner ℝ ξ₀ x < inner ℝ ξ₀ s
              · rw [← hTw₁]
                exact tilt_along S x v w₁ w_base ξ₀ hw_base_ne horth_bξ hw_base_supp
                  hw_base_v (by rw [hξ₀_v]) hTw_sub_base
                  (fun s hs => horth_on_Tw ξ₀ hξ₀_Vorth s (hTw₁ ▸ hs)) hξ₀_pos
              · push_neg at hξ₀_pos
                have hneg_ξ₀_pos : ∃ s ∈ S, inner ℝ (-ξ₀) x < inner ℝ (-ξ₀) s := by
                  by_contra! hle
                  refine hnot_const_S ξ₀ hξ₀_ne fun s hs => ?_
                  have h1 := hξ₀_pos s hs
                  have h2 := hle s hs
                  simp only [inner_neg_left, neg_le_neg_iff] at h2
                  linarith
                rw [← hTw₁]
                exact tilt_along S x v w₁ w_base (-ξ₀) hw_base_ne
                  (by simp [inner_neg_right, horth_bξ]) hw_base_supp
                  hw_base_v (by simp [inner_neg_left, hξ₀_v]) hTw_sub_base
                  (fun s hs => by simp [inner_neg_left, horth_on_Tw ξ₀ hξ₀_Vorth s (hTw₁ ▸ hs)])
                  hneg_ξ₀_pos
        obtain ⟨w_next, hw_next_ne, hw_next_S, hw_next_v, hcard_lt⟩ := hex_next
        exact ih w_next (by omega) hw_next_ne (hsupp_from_S w_next hw_next_S) hw_next_v

private lemma isFacetSlack_of_unitOutwardNormal
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKbody : IsConvexBody K)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : IsUnitOutwardNormal K x u)
    (hdim : Module.finrank ℝ (vectorSpan ℝ {z ∈ K | inner ℝ u z = inner ℝ u x}) + 1 = d) :
    IsFacetSlack K (slackOfInwardNormal x (-u)) := by
  rcases hu with ⟨hxK, hu1, hu_supp⟩
  have hu_ne : u ≠ 0 := fun h => by simp [h] at hu1
  let f := slackOfInwardNormal x (-u)
  have hf_val : ∀ z, f z = inner ℝ u x - inner ℝ u z := by
    intro z
    change inner ℝ (-u) (z - x) = inner ℝ u x - inner ℝ u z
    rw [inner_neg_left, inner_sub_right]
    ring
  have hf_slack : IsSupportingSlack K f := by
    refine ⟨?_, ?_, ⟨x, hxK, by simp [hf_val]⟩⟩
    · intro h0
      have h1 : f.linear u = 0 := by rw [h0]; rfl
      change inner ℝ (-u) u = 0 at h1
      rw [inner_neg_left, neg_eq_zero] at h1
      exact hu_ne (inner_self_eq_zero.mp h1)
    · intro z hz
      rw [hf_val]
      exact sub_nonneg.mpr (hu_supp z hz)
  have hzero_set : {z ∈ K | f z = 0} = {z ∈ K | inner ℝ u z = inner ℝ u x} := by
    ext z
    simp only [Set.mem_setOf_eq, hf_val, sub_eq_zero]
    exact and_congr_right fun _ => eq_comm
  refine ⟨hf_slack, ?_⟩
  rw [hzero_set]
  refine ⟨fun z hz => hz.1, ⟨x, hxK, rfl⟩, ?_, ⟨f, hf_slack, hzero_set.symm⟩, hdim⟩
  intro hFK
  obtain ⟨p₀, hp₀⟩ := hKbody.2.2
  have hp₀_F : p₀ ∈ {z ∈ K | inner ℝ u z = inner ℝ u x} := by
    rw [hFK]; exact interior_subset hp₀
  have hlt : inner ℝ u p₀ < supportFun K u :=
    lt_supportFun_of_mem_interior hKbody hu_ne hp₀
  have hsup_le : supportFun K u ≤ inner ℝ u x := (supportFun_le_iff hKbody u _).mpr hu_supp
  linarith [hp₀_F.2]

private lemma finite_facet_normals
    {S : Finset (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKS : K = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    {u : EuclideanSpace ℝ (Fin d) |
      ∃ x ∈ X, IsUnitOutwardNormal K x u ∧ IsFacetSlack K (slackOfInwardNormal x (-u))}.Finite := by
  let unitOrth : Finset (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun T =>
      let W := (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))))ᗮ
      if Module.finrank ℝ ↥W = 1 then {u | u ∈ W ∧ ‖u‖ = 1} else ∅
  have hfin_each : ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (unitOrth T).Finite := by
    intro T
    dsimp only [unitOrth]
    split_ifs with h1
    · obtain ⟨e, he_ne, he_span⟩ :=
        (finrank_eq_one_iff' (K := ℝ)
          (V := ↥(vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))))ᗮ)).mp h1
      have he_coe_ne : (e : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
        fun h => he_ne (Subtype.ext h)
      have he_norm_ne : ‖(e : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.mpr he_coe_ne
      let e₀ : EuclideanSpace ℝ (Fin d) := ‖(e : EuclideanSpace ℝ (Fin d))‖⁻¹ • e.1
      refine ((Set.finite_singleton (-e₀)).insert e₀).subset ?_
      rintro u ⟨huW, hu1⟩
      obtain ⟨c, hc⟩ := he_span ⟨u, huW⟩
      have hu_eq : u = c • e.1 := congr_arg Subtype.val hc.symm
      have habs : |c| = ‖e.1‖⁻¹ := by
        have h2 : ‖c • e.1‖ = 1 := hu_eq ▸ hu1
        rw [norm_smul, Real.norm_eq_abs] at h2
        exact eq_inv_of_mul_eq_one_left h2
      rcases le_total 0 c with hc_nn | hc_np
      · rw [abs_of_nonneg hc_nn] at habs
        left; rw [hu_eq, habs]
      · rw [abs_of_nonpos hc_np] at habs
        have hc_neg : c = -‖e.1‖⁻¹ := by linarith
        right
        simp [e₀, hu_eq, hc_neg, neg_smul]
    · exact Set.finite_empty
  refine (S.powerset.finite_toSet.biUnion fun T _ => hfin_each T).subset ?_
  rintro u ⟨x, _, ⟨_, hu1, hu_supp⟩, _, hfacet⟩
  have hzero_set : {z ∈ K | slackOfInwardNormal x (-u) z = 0} =
      {z ∈ K | inner ℝ u z = inner ℝ u x} := by
    ext z
    change z ∈ K ∧ inner ℝ (-u) (z - x) = 0 ↔ z ∈ K ∧ inner ℝ u z = inner ℝ u x
    rw [inner_neg_left, inner_sub_right, neg_eq_zero, sub_eq_zero]
  rw [hzero_set] at hfacet
  let T_u : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun s => inner ℝ u s = inner ℝ u x)
  have hface_eq := exposed_face_eq_convexHull hKS u (inner ℝ u x) hu_supp
  have hvspan_eq : vectorSpan ℝ {z ∈ K | inner ℝ u z = inner ℝ u x} =
      vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hface_eq, ← direction_affineSpan ℝ, affineSpan_convexHull, direction_affineSpan ℝ]
  have hdim : Module.finrank ℝ (vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d)))) + 1 = d :=
    hvspan_eq ▸ hfacet.2.2.2.2
  have horth_dim : Module.finrank ℝ ↥(vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d))))ᗮ = 1 := by
    have hsum : Module.finrank ℝ (vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d)))) +
        Module.finrank ℝ ↥(vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d))))ᗮ = d := by
      simpa [finrank_euclideanSpace_fin] using
        (vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d)))).finrank_add_finrank_orthogonal
    omega
  have hu_orth : u ∈ (vectorSpan ℝ (↑T_u : Set (EuclideanSpace ℝ (Fin d))))ᗮ :=
    mem_orth_vectorSpan_of_const (↑T_u : Set (EuclideanSpace ℝ (Fin d))) u (inner ℝ u x)
      fun s hs => (Finset.mem_filter.mp hs).2
  have hTu_mem : T_u ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  refine Set.mem_iUnion₂.mpr ⟨T_u, hTu_mem, ?_⟩
  dsimp only [unitOrth]
  rw [if_pos horth_dim]
  exact ⟨hu_orth, hu1⟩

end FourLevelHelpers

/-- Proof of Theorem 1.9 (`levels`, second assertion). -/
theorem theorem_1_9_fourlevel_proof
    (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsRLevelPolytope 4 K)
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ Set.extremePoints ℝ K)
    (hm : 3 ≤ minLights K X) :
    (3 : ℝ) ≤ volumeRatio K X := by
  have hKbody : IsConvexBody K := isConvexBody_of_isPolytope hK.1 hK.2.1
  have hXfront : (X : Set _) ⊆ frontier K := hX.trans (hKbody.extremePoints_subset_frontier hd)
  have hXK : (X : Set _) ⊆ K := hXfront.trans hKbody.frontier_subset
  -- Case 1: X contains an antipodal pair
  by_cases hant : ∃ x₁ ∈ X, ∃ x₂ ∈ X, Antipodal K x₁ x₂
  · obtain ⟨x₁, hx₁, x₂, hx₂, h_ant⟩ := hant
    have hne : x₁ ≠ x₂ := antipodal_ne h_ant
    let Q : Finset (EuclideanSpace ℝ (Fin d)) := {x₁, x₂}
    have hQ : Q ⊆ X := by
      intro z hz
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hQ_card : Q.card = 2 := Finset.card_pair hne
    have hQ_ant : PairwiseAntipodal K Q := by
      intro a ha b hb hab
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact h_ant
      · exact antipodal_symm h_ant
      · exact absurd rfl hab
    have hVQ : volumeRatio K Q = 2 := by
      rw [volumeRatio_antipodal_eq_card hKbody ((Finset.coe_subset.mpr hQ).trans hXK) hQ_ant,
        hQ_card]
      norm_num
    have hge := volumeRatio_ge_add_one K hKbody X Q hXfront hQ (by omega)
    linarith
  -- Case 2: X has no antipodal pair; reduce to theorem_1_9_balanced_proof
  · push_neg at hant
    obtain ⟨S, hKS⟩ := hK.1
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {u | ∃ x ∈ X, IsUnitOutwardNormal K x u ∧ IsFacetSlack K (slackOfInwardNormal x (-u))}
    have hext_sub_S : Set.extremePoints ℝ K ⊆ (S : Set _) := by
      rw [hKS]
      exact extremePoints_convexHull_subset
    have hext_fin : (Set.extremePoints ℝ K).Finite := S.finite_toSet.subset hext_sub_S
    have hK_eq_ext : K = convexHull ℝ (Set.extremePoints ℝ K) := by
      have hcl := closure_convexHull_extremePoints hKbody.2.1 hKbody.1
      rw [(hext_fin.isClosed_convexHull ℝ).closure_eq] at hcl
      exact hcl.symm
    have hX_ne : X.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, minLights_empty] at hm
      omega
    -- Step 2a: Each u ∈ U is a unit outward normal at X taking at most 3 values on X
    have hU_props : ∀ u ∈ U, (∃ x ∈ X, IsUnitOutwardNormal K x u) ∧
        ((fun x => inner ℝ u x) '' (X : Set _)).ncard ≤ 3 := by
      rintro u ⟨x₀, hx₀X, hu_norm, hfac⟩
      refine ⟨⟨x₀, hx₀X, hu_norm⟩, ?_⟩
      rcases hu_norm with ⟨hx₀K, hu1, hu_supp⟩
      have hu_ne : u ≠ 0 := fun h => by simp [h] at hu1
      let f := slackOfInwardNormal x₀ (-u)
      have hf_val : ∀ z, f z = inner ℝ u x₀ - inner ℝ u z := by
        intro z
        change inner ℝ (-u) (z - x₀) = inner ℝ u x₀ - inner ℝ u z
        rw [inner_neg_left, inner_sub_right]
        ring
      have hncard_f_ext : (f '' Set.extremePoints ℝ K).ncard ≤ 4 := hK.2.2 f hfac
      let V_ext : Finset (EuclideanSpace ℝ (Fin d)) := hext_fin.toFinset
      have hV_ext_ne : V_ext.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hX_ne
        exact ⟨y₀, hext_fin.mem_toFinset.mpr (hX hy₀)⟩
      obtain ⟨v_min, hv_min_V, hv_min_eq⟩ :=
        Finset.exists_mem_eq_inf' hV_ext_ne (fun z => inner ℝ u z)
      have hv_min_ext : v_min ∈ Set.extremePoints ℝ K := hext_fin.mem_toFinset.mp hv_min_V
      have hv_min_K : v_min ∈ K := hv_min_ext.1
      have hv_min_le_K : ∀ z ∈ K, inner ℝ u v_min ≤ inner ℝ u z := by
        rw [hK_eq_ext]
        show convexHull ℝ (Set.extremePoints ℝ K) ⊆ {z | inner ℝ u v_min ≤ inner ℝ u z}
        refine convexHull_min ?_ ?_
        · intro v hv
          rw [← hv_min_eq]
          exact Finset.inf'_le (fun z => inner ℝ u z) (hext_fin.mem_toFinset.mpr hv)
        · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
          change inner ℝ u v_min ≤ inner ℝ u (a • z₁ + b • z₂)
          change inner ℝ u v_min ≤ inner ℝ u z₁ at hz₁
          change inner ℝ u v_min ≤ inner ℝ u z₂ at hz₂
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          calc inner ℝ u v_min = (a + b) * inner ℝ u v_min := by rw [hab, one_mul]
            _ = a * inner ℝ u v_min + b * inner ℝ u v_min := by ring
            _ ≤ a * inner ℝ u z₁ + b * inner ℝ u z₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      have hv_min_lt_x₀ : inner ℝ u v_min < inner ℝ u x₀ := by
        obtain ⟨p₀, hp₀⟩ := hKbody.2.2
        have hlt := lt_supportFun_of_mem_interior hKbody hu_ne hp₀
        have hsup_le := (supportFun_le_iff hKbody u _).mpr hu_supp
        linarith [hv_min_le_K p₀ (interior_subset hp₀)]
      have hfv_not_in_fX : f v_min ∉ f '' (X : Set _) := by
        rintro ⟨y, hyX, hfy⟩
        rw [hf_val, hf_val] at hfy
        have huy : inner ℝ u y = inner ℝ u v_min := by linarith
        refine hant y hyX x₀ hx₀X ⟨hXK hyX, hx₀K, (innerSL ℝ u).toLinearMap, ?_, ?_⟩
        · intro z hz
          exact ⟨by simpa [huy] using hv_min_le_K z hz, hu_supp z hz⟩
        · change inner ℝ u y < inner ℝ u x₀
          linarith
      have hins_sub : insert (f v_min) (f '' (X : Set _)) ⊆ f '' Set.extremePoints ℝ K := by
        intro r hr
        rcases Set.mem_insert_iff.mp hr with rfl | hrX
        · exact Set.mem_image_of_mem f hv_min_ext
        · exact Set.image_mono hX hrX
      have hcard_ins : (f '' (X : Set _)).ncard + 1 ≤ 4 := by
        have h1 := Set.ncard_le_ncard hins_sub (hext_fin.image f)
        rw [Set.ncard_insert_of_notMem hfv_not_in_fX (X.finite_toSet.image f)] at h1
        exact h1.trans hncard_f_ext
      have himg_eq : ((fun x => inner ℝ u x) '' (X : Set _)).ncard = (f '' (X : Set _)).ncard := by
        have hcomp : (f '' (X : Set _)) =
            (fun r => inner ℝ u x₀ - r) '' ((fun x => inner ℝ u x) '' (X : Set _)) := by
          ext r
          simp [hf_val]
        rw [hcomp]
        exact (Set.ncard_image_of_injective _
          fun r₁ r₂ (h : inner ℝ u x₀ - r₁ = inner ℝ u x₀ - r₂) => by linarith).symm
      omega
    -- Step 2b: U is balanced (0 ∈ convexHull ℝ U)
    have hU_bal : IsBalanced U := by
      change (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ U
      have hU_fin : U.Finite := finite_facet_normals hKS X
      have hU_conv_closed : IsClosed (convexHull ℝ U) := hU_fin.isClosed_convexHull ℝ
      by_contra h0_not
      obtain ⟨φ, t, hφ0, hφU⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ U) hU_conv_closed h0_not
      rw [map_zero] at hφ0
      obtain ⟨y, _, hy_eq⟩ := exists_vec_of_strongDual φ
      let v : EuclideanSpace ℝ (Fin d) := -y
      have hv_neg : ∀ u ∈ U, inner ℝ u v < 0 := by
        intro u hu
        have htu : t < φ u := hφU u (subset_convexHull ℝ U hu)
        have hφu : φ u = -inner ℝ u v := by
          rw [hy_eq u]; simp [v, inner_neg_right, real_inner_comm]
        linarith
      have hV_il : IlluminatesSet K {v} (X : Set _) := by
        intro x hxX
        refine ⟨v, Finset.mem_singleton_self v, ?_⟩
        by_contra hnot_il
        obtain ⟨w₀, ⟨_, hw₀1, hw₀_supp⟩, hw₀_v⟩ :=
          exists_unitOutwardNormal_of_not_illuminates hKbody (hXK hxX) hnot_il
        have hw₀_ne : w₀ ≠ 0 := fun h => by simp [h] at hw₀1
        obtain ⟨w_fac, hw_fac_ne, hw_fac_supp, hw_fac_v, hw_fac_dim⟩ :=
          exists_facet_outward_normal_nonneg hKS hKbody (hXK hxX) hw₀_ne hw₀_supp hw₀_v
        let u_fac : EuclideanSpace ℝ (Fin d) := ‖w_fac‖⁻¹ • w_fac
        have hu_fac1 : ‖u_fac‖ = 1 := norm_inv_smul_eq_one hw_fac_ne
        have hinv_pos : 0 < ‖w_fac‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_fac_ne)
        have hu_fac_norm : IsUnitOutwardNormal K x u_fac := by
          refine ⟨hXK hxX, hu_fac1, fun z hz => ?_⟩
          dsimp only [u_fac]
          rw [real_inner_smul_left, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (hw_fac_supp z hz) hinv_pos.le
        have hface_eq : {z ∈ K | inner ℝ u_fac z = inner ℝ u_fac x} =
            {z ∈ K | inner ℝ w_fac z = inner ℝ w_fac x} := by
          ext z
          simp only [Set.mem_setOf_eq, u_fac, real_inner_smul_left]
          exact and_congr_right fun _ =>
            ⟨fun h => mul_left_cancel₀ hinv_pos.ne' h, fun h => by rw [h]⟩
        have hu_fac_dim :
            Module.finrank ℝ (vectorSpan ℝ {z ∈ K | inner ℝ u_fac z = inner ℝ u_fac x}) + 1 = d :=
          hface_eq.symm ▸ hw_fac_dim
        have hu_fac_U : u_fac ∈ U :=
          ⟨x, hxX, hu_fac_norm,
            isFacetSlack_of_unitOutwardNormal hKbody hu_fac_norm hu_fac_dim⟩
        have hlt := hv_neg u_fac hu_fac_U
        dsimp only [u_fac] at hlt
        rw [real_inner_smul_left] at hlt
        have hge : 0 ≤ ‖w_fac‖⁻¹ * inner ℝ w_fac v := mul_nonneg hinv_pos.le hw_fac_v
        linarith
      have hle : minLights K X ≤ ({v} : Finset _).card := minLights_le_of_illuminatesSet hV_il
      rw [Finset.card_singleton] at hle
      omega
    exact theorem_1_9_balanced_proof hd K hKbody X hXfront hm U hU_bal hU_props

end HadwigerThreeClasses
