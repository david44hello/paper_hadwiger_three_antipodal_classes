-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerThreeClasses.MeasureTransfer

/-!
# Collisions on the Last Two Classes (Section 3)

Proves:
- **Lemma 3.1 (`lemma_3_1_local`):** Finite bipartite collision counting with `+1/2`
  exclusivity gain,
- **Theorem 1.4 (`theorem_1_4_proof`):** Fixed-list bipartite missed-set integral and
  increment bound,
- **Theorem 1.3 (`theorem_1_3_proof`):** Three-colorable measure comparison and
  simultaneous-exclusivity gain.
-/

@[expose] public section

namespace HadwigerThreeClasses

open MeasureTheory Set
open scoped Classical

variable {d : ℕ}

private lemma minLights_union_le {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (A B : Finset (EuclideanSpace ℝ (Fin d))) :
    minLights K (A ∪ B) ≤ minLights K A + minLights K B := by
  obtain ⟨VA, hVA_card, hVA⟩ := exists_finset_minLights hK A
  obtain ⟨VB, hVB_card, hVB⟩ := exists_finset_minLights hK B
  have hU : IlluminatesSet K (VA ∪ VB) ((A ∪ B : Finset _) : Set _) := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxA | hxB
    · obtain ⟨v, hv, hxv⟩ := hVA x hxA
      exact ⟨v, Finset.mem_union_left VB hv, hxv⟩
    · obtain ⟨v, hv, hxv⟩ := hVB x hxB
      exact ⟨v, Finset.mem_union_right VA hv, hxv⟩
  calc
    minLights K (A ∪ B) ≤ (VA ∪ VB).card := minLights_le_of_illuminatesSet hU
    _ ≤ VA.card + VB.card := Finset.card_union_le VA VB
    _ = minLights K A + minLights K B := by rw [hVA_card, hVB_card]

private lemma minLights_pair_le_one {K : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d)} (hcomp : Compatible K u v) :
    minLights K ({u, v} : Finset _) ≤ 1 := by
  rcases hcomp with ⟨_, w, hwu, hwv⟩
  have hV : IlluminatesSet K ({w} : Finset _) (({u, v} : Finset _) : Set _) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨w, Finset.mem_singleton_self w, hwu⟩
    · exact ⟨w, Finset.mem_singleton_self w, hwv⟩
  exact (minLights_le_of_illuminatesSet hV).trans (by simp)

/-- Helper: covering a chain of `2 * m` vertices where consecutive vertices `y (2*j), y (2*j+1)`
are compatible requires at most `m` lights. -/
private lemma minLights_pairs_le {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {m : ℕ} (y : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hcomp : ∀ j : Fin m, Compatible K (y ⟨2 * j.1, by omega⟩) (y ⟨2 * j.1 + 1, by omega⟩)) :
    minLights K (Finset.univ.image y) ≤ m := by
  have hex : ∀ j : Fin m, ∃ w,
      Illuminates K w (y ⟨2 * j.1, by omega⟩) ∧ Illuminates K w (y ⟨2 * j.1 + 1, by omega⟩) :=
    fun j => (hcomp j).2
  choose w hw using hex
  let V : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image w
  have hV : IlluminatesSet K V ((Finset.univ.image y : Finset _) : Set _) := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    let j : Fin m := ⟨i.1 / 2, by omega⟩
    refine ⟨w j, Finset.mem_image_of_mem w (Finset.mem_univ j), ?_⟩
    rcases Nat.even_or_odd' i.1 with ⟨q, hq | hq⟩
    · have hi : i = ⟨2 * j.1, by dsimp [j]; omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi]; exact (hw j).1
    · have hi : i = ⟨2 * j.1 + 1, by dsimp [j]; omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi]; exact (hw j).2
  exact (minLights_le_of_illuminatesSet hV).trans
    (Finset.card_image_le.trans (by simp))

/-- Core bipartite partial-bijection matching bound (Section 3, Lemma 3.1). -/
private lemma minLights_bipartite_partial_bijection
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    ∀ (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin d))),
      V.card ≤ n →
      IsColorable K V 2 →
      ∀ (succ : EuclideanSpace ℝ (Fin d) → Option (EuclideanSpace ℝ (Fin d))),
        (∀ x ∈ V, ∀ y, succ x = some y → y ∈ V ∧ Compatible K x y) →
        (∀ x₁ ∈ V, ∀ x₂ ∈ V, ∀ y, succ x₁ = some y → succ x₂ = some y → x₁ = x₂) →
        (2 * minLights K V + (V.filter fun x => (succ x).isSome).card ≤ 2 * V.card) ∧
        (∀ u ∈ V, ∀ v ∈ V, Compatible K u v →
          (∀ x ∈ V, succ x ≠ some u) → (∀ x ∈ V, succ x ≠ some v) →
          2 * minLights K V + (V.filter fun x => (succ x).isSome).card + 1 ≤ 2 * V.card) := by
  intro n
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hVcard hcol succ hsucc_mem hsucc_inj
    let edges : Finset (EuclideanSpace ℝ (Fin d)) := V.filter fun x => (succ x).isSome
    let inDeg1 : Finset (EuclideanSpace ℝ (Fin d)) :=
      V.filter fun y => ∃ x ∈ V, succ x = some y
    -- Helper: restricting coloring to any subset W ⊆ V
    have hcol_sub : ∀ W : Finset (EuclideanSpace ℝ (Fin d)), W ⊆ V → IsColorable K W 2 := by
      intro W hWV
      rcases hcol with ⟨c, hc⟩
      exact ⟨fun x => c ⟨x.1, hWV x.2⟩, fun x y hxy => hc ⟨x.1, hWV x.2⟩ ⟨y.1, hWV y.2⟩ hxy⟩
    -- Case 1: there exists an indegree-0 vertex x₀ ∈ V with succ x₀ ≠ none
    by_cases hstart : ∃ x₀ ∈ V, (∀ x ∈ V, succ x ≠ some x₀) ∧ (succ x₀).isSome
    · obtain ⟨x₀, hx₀V, hx₀_in0, hx₀_out⟩ := hstart
      -- Forward walk from x₀
      let walk : ℕ → Option (EuclideanSpace ℝ (Fin d)) :=
        Nat.rec (some x₀) fun _ prev => prev.bind succ
      have hwalk_mem : ∀ r y, walk r = some y → y ∈ V := by
        intro r
        induction r with
        | zero => intro y hy; simp only [walk] at hy; exact (Option.some.inj hy) ▸ hx₀V
        | succ r ihr =>
          intro y hy
          cases hprev : walk r with
          | none => simp [walk, hprev] at hy
          | some z =>
            simp only [walk, hprev, Option.bind_some] at hy
            exact (hsucc_mem z (ihr z hprev) y hy).1
      -- Walk never repeats a vertex because x₀ has indegree 0 and succ is injective on V
      have hwalk_inj : ∀ r₁ r₂ y, walk r₁ = some y → walk r₂ = some y → r₁ = r₂ := by
        intro r₁
        induction r₁ with
        | zero =>
          intro r₂ y h1 h2
          simp only [walk] at h1
          have hy : y = x₀ := (Option.some.inj h1).symm
          subst hy
          cases r₂ with
          | zero => rfl
          | succ r₂ =>
            exfalso
            cases hprev : walk r₂ with
            | none => simp [walk, hprev] at h2
            | some z =>
              simp only [walk, hprev, Option.bind_some] at h2
              exact hx₀_in0 z (hwalk_mem r₂ z hprev) h2
        | succ r₁ ihr₁ =>
          intro r₂ y h1 h2
          cases r₂ with
          | zero =>
            exfalso
            simp only [walk] at h2
            have hy : y = x₀ := (Option.some.inj h2).symm
            subst hy
            cases hprev : walk r₁ with
            | none => simp [walk, hprev] at h1
            | some z =>
              simp only [walk, hprev, Option.bind_some] at h1
              exact hx₀_in0 z (hwalk_mem r₁ z hprev) h1
          | succ r₂ =>
            cases hp1 : walk r₁ with
            | none => simp [walk, hp1] at h1
            | some z₁ =>
              cases hp2 : walk r₂ with
              | none => simp [walk, hp2] at h2
              | some z₂ =>
                simp only [walk, hp1, Option.bind_some] at h1
                simp only [walk, hp2, Option.bind_some] at h2
                have hz : z₁ = z₂ := hsucc_inj z₁ (hwalk_mem r₁ z₁ hp1) z₂ (hwalk_mem r₂ z₂ hp2) y h1 h2
                rw [hz] at hp1
                exact congrArg Nat.succ (ihr₁ r₂ z₂ hp1 hp2)
      -- Walk must hit none by step V.card + 1
      have hwalk_term : ∃ r, walk r = none := by
        by_contra hall
        push Not at hall
        have hex : ∀ r : Fin (V.card + 1), ∃ y ∈ V, walk r.1 = some y := by
          intro r
          cases h : walk r.1 with
          | none => exact absurd h (hall r.1)
          | some y => exact ⟨y, hwalk_mem r.1 y h, rfl⟩
        choose f hfV hfw using hex
        have hinj : Function.Injective f := fun r₁ r₂ heq =>
          Fin.ext (hwalk_inj r₁.1 r₂.1 (f r₂) (heq ▸ hfw r₁) (hfw r₂))
        have hle : (Finset.univ.image f).card ≤ V.card :=
          Finset.card_le_card fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩; exact hfV r
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨k0, hk0_none, hk0_min⟩ : ∃ r, walk r = none ∧ ∀ r' < r, walk r' ≠ none := by
        haveI : DecidablePred (fun r => walk r = none) := Classical.decPred _
        exact ⟨Nat.find hwalk_term, Nat.find_spec hwalk_term, fun r' hr' => Nat.find_min hwalk_term hr'⟩
      let k : ℕ := k0 - 1
      have hfind_pos : 2 ≤ k0 := by
        have h0 : walk 0 ≠ none := by simp [walk]
        have h1 : walk 1 ≠ none := by
          simp only [walk, Option.bind_some]
          exact Option.isSome_iff_ne_none.mp hx₀_out
        have hne0 : k0 ≠ 0 := fun h => h0 (h ▸ hk0_none)
        have hne1 : k0 ≠ 1 := fun h => h1 (h ▸ hk0_none)
        omega
      have hk_pos : 1 ≤ k := by omega
      have hwalk_some : ∀ r ≤ k, (walk r).isSome := by
        intro r hr
        exact Option.isSome_iff_ne_none.mpr (hk0_min r (by omega))
      have hwalk_end : walk (k + 1) = none := by
        have : k + 1 = k0 := by omega
        rw [this]; exact hk0_none
      let y (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin d) :=
        Option.get (walk j.1) (hwalk_some j.1 (by omega))
      have hy_eq : ∀ j : Fin (k + 1), walk j.1 = some (y j) := fun j =>
        (Option.some_get (hwalk_some j.1 (by omega))).symm
      have hy_mem : ∀ j : Fin (k + 1), y j ∈ V := fun j => hwalk_mem j.1 (y j) (hy_eq j)
      have hy_inj : Function.Injective y := fun j₁ j₂ heq =>
        Fin.ext (hwalk_inj j₁.1 j₂.1 (y j₂) (heq ▸ hy_eq j₁) (hy_eq j₂))
      have hy_zero : y ⟨0, by omega⟩ = x₀ := by
        have h := hy_eq ⟨0, by omega⟩
        simp only [walk] at h
        exact (Option.some.inj h).symm
      have hy_step : ∀ j : Fin (k + 1), (hj : j.1 < k) →
          succ (y j) = some (y ⟨j.1 + 1, by omega⟩) := by
        intro j hj
        have h := hy_eq ⟨j.1 + 1, by omega⟩
        simp only [walk, hy_eq j, Option.bind_some] at h
        exact h
      have hy_last : succ (y ⟨k, by omega⟩) = none := by
        have h := hwalk_end
        simp only [walk, hy_eq ⟨k, by omega⟩, Option.bind_some] at h
        exact h
      rcases Nat.even_or_odd' k with ⟨m, hm_even | hm_odd⟩
      · -- Subcase 1b: k = 2 * m (m ≥ 1); remove tail P' = {y 1, ..., y k}, keeping x₀!
        have hm_pos : 1 ≤ m := by omega
        let idxTail : Finset (Fin (k + 1)) := Finset.univ.filter fun j => 0 < j.1
        let P' : Finset (EuclideanSpace ℝ (Fin d)) := idxTail.image y
        have hP'_sub : P' ⊆ V := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact hy_mem j
        have hP'_card : P'.card = 2 * m := by
          rw [Finset.card_image_of_injective _ hy_inj]
          have hcompl : idxTail = Finset.univ.erase ⟨0, by omega⟩ := by
            ext j
            simp only [idxTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              ne_eq, Fin.ext_iff, and_true]
            omega
          rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          omega
        have hx₀_notP' : x₀ ∉ P' := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hyj⟩
          have hj0 : j = ⟨0, by omega⟩ := hy_inj (hyj.trans hy_zero.symm)
          have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
          rw [hj0] at hpos; simp at hpos
        have hP'_lights : minLights K P' ≤ m := by
          let yTail : Fin (2 * m) → EuclideanSpace ℝ (Fin d) := fun i => y ⟨i.1 + 1, by omega⟩
          have hP'_eq : P' = Finset.univ.image yTail := by
            ext z
            simp only [P', idxTail, yTail, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩
              have hj2 := j.2
              refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
              have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (2 * m)).1 + 1, by omega⟩ : Fin (k + 1)) = j :=
                Fin.ext (by dsimp; omega)
              exact congrArg y hidx
            · rintro ⟨i, rfl⟩
              have hi2 := i.2
              exact ⟨⟨i.1 + 1, by omega⟩, Nat.succ_pos i.1, rfl⟩
          rw [hP'_eq]
          apply minLights_pairs_le hK yTail
          intro j
          have hj2 := j.2
          let idx1 : Fin (k + 1) := ⟨2 * j.1 + 1, by omega⟩
          have hst : succ (y idx1) = some (y ⟨idx1.1 + 1, by dsimp [idx1]; omega⟩) :=
            hy_step idx1 (by dsimp [idx1]; omega)
          have hmem := (hsucc_mem (y idx1) (hy_mem idx1) _ hst).2
          have heq1 : yTail ⟨2 * j.1, by omega⟩ = y idx1 := rfl
          have heq2 : yTail ⟨2 * j.1 + 1, by omega⟩ = y ⟨idx1.1 + 1, by dsimp [idx1]; omega⟩ := rfl
          rw [heq1, heq2]; exact hmem
        let V' : Finset (EuclideanSpace ℝ (Fin d)) := V \ P'
        have hV'_lt : V'.card < n := by
          have hP'_le : P'.card ≤ V.card := Finset.card_le_card hP'_sub
          rw [Finset.card_sdiff_of_subset hP'_sub, hP'_card]; omega
        let succ' (x : EuclideanSpace ℝ (Fin d)) : Option (EuclideanSpace ℝ (Fin d)) :=
          if x = x₀ then none else succ x
        have hsucc'_mem : ∀ x ∈ V', ∀ z, succ' x = some z → z ∈ V' ∧ Compatible K x z := by
          intro x hxV' z hz
          have hxV : x ∈ V := (Finset.mem_sdiff.mp hxV').1
          have hx_notP' : x ∉ P' := (Finset.mem_sdiff.mp hxV').2
          have hx_ne0 : x ≠ x₀ := by
            intro h0; subst h0; simp [succ'] at hz
          have hsz : succ x = some z := by simpa [succ', hx_ne0] using hz
          have hmem := hsucc_mem x hxV z hsz
          refine ⟨Finset.mem_sdiff.mpr ⟨hmem.1, fun hzP' => ?_⟩, hmem.2⟩
          rcases Finset.mem_image.mp hzP' with ⟨j, hj, rfl⟩
          have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
          have hj2 := j.2
          have hprev := hy_step ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
          have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k + 1)).1 + 1, by dsimp; omega⟩ : Fin (k + 1)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hprev
          have hxeq : x = y ⟨j.1 - 1, by omega⟩ :=
            hsucc_inj x hxV (y ⟨j.1 - 1, by omega⟩) (hy_mem _) (y j) hsz hprev
          by_cases hj1 : j.1 = 1
          · have h0 : (⟨j.1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0, hy_zero] at hxeq
            exact hx_ne0 hxeq
          · apply hx_notP'
            rw [hxeq]
            exact Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        have hsucc'_inj : ∀ x₁ ∈ V', ∀ x₂ ∈ V', ∀ z,
            succ' x₁ = some z → succ' x₂ = some z → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ z h1 h2
          have hne1 : x₁ ≠ x₀ := fun h => by subst h; simp [succ'] at h1
          have hne2 : x₂ ≠ x₀ := fun h => by subst h; simp [succ'] at h2
          exact hsucc_inj x₁ (Finset.mem_sdiff.mp hx₁).1 x₂ (Finset.mem_sdiff.mp hx₂).1 z
            (by simpa [succ', hne1] using h1) (by simpa [succ', hne2] using h2)
        have hedges_eq : (V.filter fun x => (succ x).isSome).card =
            (V'.filter fun x => (succ' x).isSome).card + 2 * m := by
          let E_rem : Finset (EuclideanSpace ℝ (Fin d)) :=
            (Finset.univ.filter fun j : Fin (k + 1) => j.1 < k).image y
          have hE_rem_card : E_rem.card = 2 * m := by
            rw [Finset.card_image_of_injective _ hy_inj]
            have hcompl : (Finset.univ.filter fun j : Fin (k + 1) => j.1 < k) =
                Finset.univ.erase ⟨k, by omega⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
                Fin.ext_iff, and_true]
              have := j.2; omega
            rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
            omega
          have hdisj : Disjoint (V'.filter fun x => (succ' x).isSome) E_rem := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
            have hxV' : y j ∈ V' := (Finset.mem_filter.mp hx1).1
            have hs' : (succ' (y j)).isSome := (Finset.mem_filter.mp hx1).2
            by_cases hj0 : j.1 = 0
            · have : y j = x₀ := by
                have hfeq : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [hfeq, hy_zero]
              rw [this] at hs'; simp [succ'] at hs'
            · exact (Finset.mem_sdiff.mp hxV').2
                (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
          have hunion : (V.filter fun x => (succ x).isSome) =
              (V'.filter fun x => (succ' x).isSome) ∪ E_rem := by
            ext x
            simp only [V', E_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
              Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hxV, hxs⟩
              by_cases hx0 : x = x₀
              · right; exact ⟨⟨0, by omega⟩, by dsimp; omega, by rw [hy_zero, hx0]⟩
              · by_cases hxP' : x ∈ P'
                · right
                  rcases Finset.mem_image.mp hxP' with ⟨j, _, rfl⟩
                  have hj2 := j.2
                  have hlt : j.1 < k := by
                    by_contra hge
                    have hjk : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hjk, hy_last] at hxs; simp at hxs
                  exact ⟨j, hlt, rfl⟩
                · left; exact ⟨⟨hxV, hxP'⟩, by simpa [succ', hx0] using hxs⟩
            · rintro (⟨⟨hxV, _⟩, hs'⟩ | ⟨j, hjk, rfl⟩)
              · have hx0 : x ≠ x₀ := fun h => by subst h; simp [succ'] at hs'
                exact ⟨hxV, by simpa [succ', hx0] using hs'⟩
              · exact ⟨hy_mem j, by rw [hy_step j hjk]; rfl⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, hE_rem_card]
        have hih := ih V'.card hV'_lt V' le_rfl (hcol_sub V' Finset.sdiff_subset)
          succ' hsucc'_mem hsucc'_inj
        have hV_union : V = P' ∪ V' := (Finset.union_sdiff_of_subset hP'_sub).symm
        have hm_le : minLights K V ≤ m + minLights K V' := by
          rw [hV_union]
          exact (minLights_union_le hK P' V').trans (Nat.add_le_add_right hP'_lights _)
        have hV_card_eq : V.card = V'.card + 2 * m := by
          have h1 : V'.card + P'.card = V.card := Finset.card_sdiff_add_card_eq_card hP'_sub
          omega
        refine ⟨?_, ?_⟩
        · have h1 := hih.1; omega
        · intro u huV v hvV huv hu_in0 hv_in0
          have hu_notP' : u ∉ P' := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
            have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
            have hj2 := j.2
            have hst := hy_step ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k + 1)).1 + 1, by dsimp; omega⟩ : Fin (k + 1)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hst
            exact hu_in0 _ (hy_mem _) hst
          have hv_notP' : v ∉ P' := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
            have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
            have hj2 := j.2
            have hst := hy_step ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k + 1)).1 + 1, by dsimp; omega⟩ : Fin (k + 1)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hst
            exact hv_in0 _ (hy_mem _) hst
          have h2 := hih.2 u (Finset.mem_sdiff.mpr ⟨huV, hu_notP'⟩)
            v (Finset.mem_sdiff.mpr ⟨hvV, hv_notP'⟩) huv
            (fun x hx => by
              dsimp [succ']; split_ifs with hx0
              · simp
              · exact hu_in0 x (Finset.mem_sdiff.mp hx).1)
            (fun x hx => by
              dsimp [succ']; split_ifs with hx0
              · simp
              · exact hv_in0 x (Finset.mem_sdiff.mp hx).1)
          omega
      · -- Subcase 1a: k = 2 * m + 1 (odd); remove entire path P = {y 0, ..., y k}, saving +1!
        let P : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image y
        have hP_sub : P ⊆ V := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact hy_mem j
        have hP_card : P.card = 2 * (m + 1) := by
          rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
          omega
        have hP_lights : minLights K P ≤ m + 1 := by
          let yAll : Fin (2 * (m + 1)) → EuclideanSpace ℝ (Fin d) := fun i => y ⟨i.1, by omega⟩
          have hP_eq : P = Finset.univ.image yAll := by
            ext z
            simp only [P, yAll, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, rfl⟩; exact ⟨⟨j.1, by have := j.2; omega⟩, rfl⟩
            · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by have := i.2; omega⟩, rfl⟩
          rw [hP_eq]
          apply minLights_pairs_le hK yAll
          intro j
          have hj2 := j.2
          have hst := hy_step ⟨2 * j.1, by omega⟩ (by dsimp; omega)
          exact (hsucc_mem _ (hy_mem _) _ hst).2
        let V' : Finset (EuclideanSpace ℝ (Fin d)) := V \ P
        have hV'_lt : V'.card < n := by
          have hP_le : P.card ≤ V.card := Finset.card_le_card hP_sub
          rw [Finset.card_sdiff_of_subset hP_sub, hP_card]; omega
        have hsucc_V' : ∀ x ∈ V', ∀ z, succ x = some z → z ∈ V' ∧ Compatible K x z := by
          intro x hxV' z hz
          have hxV : x ∈ V := (Finset.mem_sdiff.mp hxV').1
          have hx_notP : x ∉ P := (Finset.mem_sdiff.mp hxV').2
          have hmem := hsucc_mem x hxV z hz
          refine ⟨Finset.mem_sdiff.mpr ⟨hmem.1, fun hzP => ?_⟩, hmem.2⟩
          rcases Finset.mem_image.mp hzP with ⟨j, _, rfl⟩
          have hj2 := j.2
          by_cases hj0 : j.1 = 0
          · have hfeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hfeq, hy_zero] at hz
            exact hx₀_in0 x hxV hz
          · have hprev := hy_step ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k + 1)).1 + 1, by dsimp; omega⟩ : Fin (k + 1)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hprev
            have hxeq := hsucc_inj x hxV (y ⟨j.1 - 1, by omega⟩) (hy_mem _) (y j) hz hprev
            exact hx_notP (hxeq ▸ Finset.mem_image_of_mem y (Finset.mem_univ _))
        have hedges_eq : (V.filter fun x => (succ x).isSome).card =
            (V'.filter fun x => (succ x).isSome).card + (2 * m + 1) := by
          let E_rem : Finset (EuclideanSpace ℝ (Fin d)) :=
            (Finset.univ.filter fun j : Fin (k + 1) => j.1 < k).image y
          have hE_rem_card : E_rem.card = 2 * m + 1 := by
            rw [Finset.card_image_of_injective _ hy_inj]
            have hcompl : (Finset.univ.filter fun j : Fin (k + 1) => j.1 < k) =
                Finset.univ.erase ⟨k, by omega⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
                Fin.ext_iff, and_true]
              have := j.2; omega
            rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
            omega
          have hdisj : Disjoint (V'.filter fun x => (succ x).isSome) E_rem := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2
              (Finset.mem_image_of_mem y (Finset.mem_univ j))
          have hunion : (V.filter fun x => (succ x).isSome) =
              (V'.filter fun x => (succ x).isSome) ∪ E_rem := by
            ext x
            simp only [V', E_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
              Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hxV, hxs⟩
              by_cases hxP : x ∈ P
              · right
                rcases Finset.mem_image.mp hxP with ⟨j, _, rfl⟩
                have hj2 := j.2
                have hlt : j.1 < k := by
                  by_contra hge
                  have hjk : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hjk, hy_last] at hxs; simp at hxs
                exact ⟨j, hlt, rfl⟩
              · left; exact ⟨⟨hxV, hxP⟩, hxs⟩
            · rintro (⟨⟨hxV, _⟩, hxs⟩ | ⟨j, hjk, rfl⟩)
              · exact ⟨hxV, hxs⟩
              · exact ⟨hy_mem j, by rw [hy_step j hjk]; rfl⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, hE_rem_card]
        have hih := (ih V'.card hV'_lt V' le_rfl (hcol_sub V' Finset.sdiff_subset)
          succ hsucc_V' (fun x₁ hx₁ x₂ hx₂ z h1 h2 =>
            hsucc_inj x₁ (Finset.mem_sdiff.mp hx₁).1 x₂ (Finset.mem_sdiff.mp hx₂).1 z h1 h2)).1
        have hV_union : V = P ∪ V' := (Finset.union_sdiff_of_subset hP_sub).symm
        have hm_le : minLights K V ≤ (m + 1) + minLights K V' := by
          rw [hV_union]
          exact (minLights_union_le hK P V').trans (Nat.add_le_add_right hP_lights _)
        have hV_card_eq : V.card = V'.card + 2 * (m + 1) := by
          have h1 : V'.card + P.card = V.card := Finset.card_sdiff_add_card_eq_card hP_sub
          omega
        refine ⟨by omega, fun _ _ _ _ _ _ _ => by omega⟩
    · -- Case 2: No indegree-0 vertex has outdegree 1!
      push Not at hstart
      by_cases hedges_empty : edges = ∅
      · -- Subcase 2a: No edges at all
        have he0 : (V.filter fun x => (succ x).isSome).card = 0 := by
          change edges.card = 0; rw [hedges_empty]; rfl
        refine ⟨?_, ?_⟩
        · have := minLights_le_card hK V; omega
        · intro u huV v hvV huv _ _
          have hpair_sub : ({u, v} : Finset _) ⊆ V := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair_card : ({u, v} : Finset _).card = 2 := Finset.card_pair huv.1
          have hV_eq : V = {u, v} ∪ (V \ {u, v}) := (Finset.union_sdiff_of_subset hpair_sub).symm
          have hm1 : minLights K V ≤ 1 + (V \ {u, v}).card := by
            calc
              minLights K V = minLights K ({u, v} ∪ (V \ {u, v})) := by rw [← hV_eq]
              _ ≤ minLights K {u, v} + minLights K (V \ {u, v}) := minLights_union_le hK _ _
              _ ≤ 1 + (V \ {u, v}).card :=
                Nat.add_le_add (minLights_pair_le_one huv) (minLights_le_card hK _)
          have hcard_sdiff : (V \ {u, v}).card + 2 = V.card := by
            rw [← hpair_card]; exact Finset.card_sdiff_add_card_eq_card hpair_sub
          omega
      · -- Subcase 2b: edges is nonempty; every x ∈ edges has indegree 1, so edges = inDeg1!
        have hedges_sub_in : edges ⊆ inDeg1 := by
          intro x hx
          have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
          have hxs : (succ x).isSome := (Finset.mem_filter.mp hx).2
          have hnot0 : ¬ ∀ z ∈ V, succ z ≠ some x := fun h =>
            absurd hxs (hstart x hxV h)
          push Not at hnot0
          exact Finset.mem_filter.mpr ⟨hxV, hnot0⟩
        have hin_card_eq : inDeg1.card = edges.card := by
          let f (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
            (succ x).getD x
          have hmaps : edges.image f = inDeg1 := by
            ext y
            simp only [Finset.mem_image, inDeg1, edges, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨hxV, hxs⟩, rfl⟩
              rcases Option.isSome_iff_exists.mp hxs with ⟨z, hz⟩
              have hf : f x = z := by simp [f, hz]
              rw [hf]
              exact ⟨(hsucc_mem x hxV z hz).1, x, hxV, hz⟩
            · rintro ⟨_, x, hxV, hxy⟩
              exact ⟨x, ⟨hxV, by rw [hxy]; rfl⟩, by simp [f, hxy]⟩
          have hinj : Set.InjOn f (edges : Set _) := by
            intro x₁ hx₁ x₂ hx₂ heq
            have h1 := Finset.mem_filter.mp hx₁
            have h2 := Finset.mem_filter.mp hx₂
            rcases Option.isSome_iff_exists.mp h1.2 with ⟨z₁, hz₁⟩
            rcases Option.isSome_iff_exists.mp h2.2 with ⟨z₂, hz₂⟩
            have hfeq : z₁ = z₂ := by simpa [f, hz₁, hz₂] using heq
            subst hfeq
            exact hsucc_inj x₁ h1.1 x₂ h2.1 z₁ hz₁ hz₂
          rw [← hmaps, Finset.card_image_of_injOn hinj]
        have hedges_eq_in : edges = inDeg1 :=
          Finset.eq_of_subset_of_card_le hedges_sub_in (le_of_eq hin_card_eq)
        -- Every x ∈ edges maps via succ to an element of edges!
        have hsucc_edges : ∀ x ∈ edges, ∃ y ∈ edges, succ x = some y := by
          intro x hx
          have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2 with ⟨y, hy⟩
          have hy_in : y ∈ inDeg1 := Finset.mem_filter.mpr ⟨(hsucc_mem x hxV y hy).1, x, hxV, hy⟩
          exact ⟨y, hedges_eq_in ▸ hy_in, hy⟩
        -- Pick x₀ ∈ edges and follow the permutation to get an even cycle
        obtain ⟨x₀, hx₀E⟩ := Finset.ne_empty_iff_nonempty.mp hedges_empty
        let step (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (succ x).getD x
        have hstep_mem : ∀ x ∈ edges, step x ∈ edges ∧ succ x = some (step x) := by
          intro x hx
          obtain ⟨y, hyE, hxy⟩ := hsucc_edges x hx
          have hst : step x = y := by simp [step, hxy]
          exact ⟨hst ▸ hyE, hst ▸ hxy⟩
        have hstep_inj : ∀ x₁ ∈ edges, ∀ x₂ ∈ edges, step x₁ = step x₂ → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (hstep_mem x₁ hx₁).2
          have h2 := (hstep_mem x₂ hx₂).2
          rw [heq] at h1
          exact hsucc_inj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 _ h1 h2
        let orb (r : ℕ) : EuclideanSpace ℝ (Fin d) := step^[r] x₀
        have horb_mem : ∀ r, orb r ∈ edges := by
          intro r
          induction r with
          | zero => exact hx₀E
          | succ r ih =>
            rw [show orb (r + 1) = step (orb r) from Function.iterate_succ_apply' step r x₀]
            exact (hstep_mem _ ih).1
        have horb_step : ∀ r, succ (orb r) = some (orb (r + 1)) := by
          intro r
          have : orb (r + 1) = step (orb r) := Function.iterate_succ_apply' step r x₀
          rw [this]
          exact (hstep_mem _ (horb_mem r)).2
        -- By pigeonhole, orb repeats; by injectivity, orb returns to x₀!
        have hret : ∃ L, 0 < L ∧ orb L = x₀ := by
          have hnotinj : ¬ Function.Injective (fun r : Fin (edges.card + 1) => orb r.1) := by
            intro hinj
            have hle : (Finset.univ.image fun r : Fin (edges.card + 1) => orb r.1).card ≤ edges.card :=
              Finset.card_le_card fun z hz => by
                rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩; exact horb_mem r.1
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
            omega
          unfold Function.Injective at hnotinj
          push Not at hnotinj
          obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
          have hcancel : ∀ a b, orb a = orb b → a < b → orb (b - a) = x₀ := by
            intro a
            induction a with
            | zero => intro b h _; simpa [orb] using h.symm
            | succ a iha =>
              intro b h hab
              obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
              have hstep_eq : step (orb a) = step (orb b') := by
                simpa only [orb, Function.iterate_succ_apply'] using h
              have hab' := hstep_inj _ (horb_mem a) _ (horb_mem b') hstep_eq
              have : b'.succ - a.succ = b' - a := by omega
              rw [this]
              exact iha b' hab' (by omega)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ⟨r₂.1 - r₁.1, by omega, hcancel r₁.1 r₂.1 heq hlt⟩
          · exact ⟨r₁.1 - r₂.1, by omega, hcancel r₂.1 r₁.1 heq.symm hgt⟩
        let L : ℕ := Nat.find hret
        have hL_pos : 0 < L := (Nat.find_spec hret).1
        have hL_eq : orb L = x₀ := (Nat.find_spec hret).2
        have horb_inj : ∀ i j : Fin L, orb i.1 = orb j.1 → i = j := by
          intro i j heq
          by_contra hne
          have hcancel : ∀ a b, orb a = orb b → a < b → orb (b - a) = x₀ := by
            intro a
            induction a with
            | zero => intro b h _; simpa [orb] using h.symm
            | succ a iha =>
              intro b h hab
              obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
              have hstep_eq : step (orb a) = step (orb b') := by
                simpa only [orb, Function.iterate_succ_apply'] using h
              have hab' := hstep_inj _ (horb_mem a) _ (horb_mem b') hstep_eq
              have : b'.succ - a.succ = b' - a := by omega
              rw [this]
              exact iha b' hab' (by omega)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact (Nat.find_min hret (by omega : j.1 - i.1 < L))
              ⟨by omega, hcancel i.1 j.1 heq hlt⟩
          · exact (Nat.find_min hret (by omega : i.1 - j.1 < L))
              ⟨by omega, hcancel j.1 i.1 heq.symm hgt⟩
        -- Because V is 2-colorable, L must be even!
        have hL_even : Even L := by
          rcases hcol with ⟨c, hc⟩
          have horbV : ∀ r, orb r ∈ V := fun r => (Finset.mem_filter.mp (horb_mem r)).1
          have halt : ∀ r, (c ⟨orb r, horbV r⟩).1 =
              if r % 2 = 0 then (c ⟨x₀, horbV 0⟩).1 else 1 - (c ⟨x₀, horbV 0⟩).1 := by
            intro r
            induction r with
            | zero => simp [orb]
            | succ r ih =>
              have hcomp : Compatible K (orb r) (orb (r + 1)) :=
                (hsucc_mem _ (horbV r) _ (horb_step r)).2
              have hne := hc ⟨orb r, horbV r⟩ ⟨orb (r + 1), horbV (r + 1)⟩ hcomp
              have hne_val : (c ⟨orb r, horbV r⟩).1 ≠ (c ⟨orb (r + 1), horbV (r + 1)⟩).1 :=
                fun h => hne (Fin.ext h)
              have hlt1 := (c ⟨orb r, horbV r⟩).2
              have hlt2 := (c ⟨orb (r + 1), horbV (r + 1)⟩).2
              have hlt0 := (c ⟨x₀, horbV 0⟩).2
              split_ifs at ih ⊢ <;> omega
          have hL_c := halt L
          have hL_same : (c ⟨orb L, horbV L⟩).1 = (c ⟨x₀, horbV 0⟩).1 := by
            have hsub : (⟨orb L, horbV L⟩ : ↥V) = ⟨x₀, horbV 0⟩ := Subtype.ext hL_eq
            rw [hsub]
          rw [hL_same] at hL_c
          have hlt0 := (c ⟨x₀, horbV 0⟩).2
          have hmod : L % 2 = 0 := by
            by_contra hodd
            simp only [hodd, ↓reduceIte] at hL_c
            omega
          exact Nat.even_iff.mpr hmod
        obtain ⟨m, hm⟩ := hL_even
        have hm_pos : 1 ≤ m := by omega
        have hL_2m : L = 2 * m := by omega
        let C : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (fun j : Fin L => orb j.1)
        have hC_sub_edges : C ⊆ edges := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact horb_mem j.1
        have hC_sub_V : C ⊆ V := fun z hz => (Finset.mem_filter.mp (hC_sub_edges hz)).1
        have hC_card : C.card = 2 * m := by
          rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, Fintype.card_fin, hL_2m]
        have hC_lights : minLights K C ≤ m := by
          let yC : Fin (2 * m) → EuclideanSpace ℝ (Fin d) := fun i => orb i.1
          have hC_eq : C = Finset.univ.image yC := by
            ext z
            simp only [C, yC, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩
            · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
          rw [hC_eq]
          apply minLights_pairs_le hK yC
          intro j
          exact (hsucc_mem _ (Finset.mem_filter.mp (horb_mem _)).1 _ (horb_step (2 * j.1))).2
        let V' : Finset (EuclideanSpace ℝ (Fin d)) := V \ C
        have hV'_lt : V'.card < n := by
          have hCle : C.card ≤ V.card := Finset.card_le_card hC_sub_V
          rw [Finset.card_sdiff_of_subset hC_sub_V, hC_card]; omega
        have hsucc_V' : ∀ x ∈ V', ∀ z, succ x = some z → z ∈ V' ∧ Compatible K x z := by
          intro x hxV' z hz
          have hxV : x ∈ V := (Finset.mem_sdiff.mp hxV').1
          have hx_notC : x ∉ C := (Finset.mem_sdiff.mp hxV').2
          have hmem := hsucc_mem x hxV z hz
          refine ⟨Finset.mem_sdiff.mpr ⟨hmem.1, fun hzC => ?_⟩, hmem.2⟩
          rcases Finset.mem_image.mp hzC with ⟨j, _, rfl⟩
          let prevIdx : Fin L := if j.1 = 0 then ⟨L - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
          have hprev : succ (orb prevIdx.1) = some (orb j.1) := by
            dsimp [prevIdx]
            split_ifs with hj0
            · have h1 : L - 1 + 1 = L := by omega
              have hst := horb_step (L - 1)
              rw [h1, hL_eq] at hst
              have hj_eq : j.1 = 0 := hj0
              simpa [hj_eq, orb] using hst
            · have h1 : j.1 - 1 + 1 = j.1 := by omega
              have hst := horb_step (j.1 - 1)
              rwa [h1] at hst
          have hxeq := hsucc_inj x hxV (orb prevIdx.1) (Finset.mem_filter.mp (horb_mem _)).1
            (orb j.1) hz hprev
          exact hx_notC (hxeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ prevIdx))
        have hedges_eq : edges.card = (V'.filter fun x => (succ x).isSome).card + 2 * m := by
          have hdisj : Disjoint (V'.filter fun x => (succ x).isSome) C :=
            Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx2
          have hunion : edges = (V'.filter fun x => (succ x).isSome) ∪ C := by
            ext x
            simp only [edges, V', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hxV, hxs⟩
              by_cases hxC : x ∈ C
              · exact Or.inr hxC
              · exact Or.inl ⟨⟨hxV, hxC⟩, hxs⟩
            · rintro (⟨⟨hxV, _⟩, hxs⟩ | hxC)
              · exact ⟨hxV, hxs⟩
              · exact Finset.mem_filter.mp (hC_sub_edges hxC)
          rw [hunion, Finset.card_union_of_disjoint hdisj, hC_card]
        have hih := ih V'.card hV'_lt V' le_rfl (hcol_sub V' Finset.sdiff_subset)
          succ hsucc_V' (fun x₁ hx₁ x₂ hx₂ z h1 h2 =>
            hsucc_inj x₁ (Finset.mem_sdiff.mp hx₁).1 x₂ (Finset.mem_sdiff.mp hx₂).1 z h1 h2)
        have hV_union : V = C ∪ V' := (Finset.union_sdiff_of_subset hC_sub_V).symm
        have hm_le : minLights K V ≤ m + minLights K V' := by
          rw [hV_union]
          exact (minLights_union_le hK C V').trans (Nat.add_le_add_right hC_lights _)
        have hV_card_eq : V.card = V'.card + 2 * m := by
          have h1 : V'.card + C.card = V.card := Finset.card_sdiff_add_card_eq_card hC_sub_V
          omega
        have hedges_eq' : (V.filter fun x => (succ x).isSome).card =
            (V'.filter fun x => (succ x).isSome).card + 2 * m := hedges_eq
        refine ⟨by have := hih.1; omega, ?_⟩
        intro u huV v hvV huv hu_in0 hv_in0
        have hu_notC : u ∉ C := fun huC => by
          have hu_in : u ∈ inDeg1 := hedges_eq_in ▸ hC_sub_edges huC
          rcases (Finset.mem_filter.mp hu_in).2 with ⟨z, hzV, hzu⟩
          exact hu_in0 z hzV hzu
        have hv_notC : v ∉ C := fun hvC => by
          have hv_in : v ∈ inDeg1 := hedges_eq_in ▸ hC_sub_edges hvC
          rcases (Finset.mem_filter.mp hv_in).2 with ⟨z, hzV, hzv⟩
          exact hv_in0 z hzV hzv
        have h2 := hih.2 u (Finset.mem_sdiff.mpr ⟨huV, hu_notC⟩)
          v (Finset.mem_sdiff.mpr ⟨hvV, hv_notC⟩) huv
          (fun x hx => hu_in0 x (Finset.mem_sdiff.mp hx).1)
          (fun x hx => hv_in0 x (Finset.mem_sdiff.mp hx).1)
        omega

/-- **Lemma 3.1 (`local`):** For finite `F ⊆ interior K` and bipartite subsets `B(t) ⊆ X`
satisfying collision closure (`t + i = s + j → i, j ∈ B(t) ∩ B(s)`), the total number of
distinct used outputs `t + i` (`t ∈ F`, `i ∈ B(t)`) is at least `∑_{t ∈ F} m(B(t))`, plus
`1/2` for each `t ∈ F` having two compatible labels `u, v ∈ B(t)` with exclusive outputs. -/
theorem lemma_3_1_local
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    {X F : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (X : Set _) ⊆ frontier K) (hF : (F : Set _) ⊆ interior K)
    (B : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)))
    (hBsub : ∀ t ∈ F, B t ⊆ X)
    (hBbip : ∀ t ∈ F, IsColorable K (B t) 2)
    (hclos : ∀ t ∈ F, ∀ s ∈ F, ∀ i ∈ B t, ∀ j ∈ B s,
      t + i = s + j → i ∈ B s ∧ j ∈ B t)
    (G : Finset (EuclideanSpace ℝ (Fin d)))
    (hG : ∀ t ∈ G, t ∈ F ∧ ∃ u ∈ B t, ∃ v ∈ B t,
      Compatible K u v ∧ IsExclusiveAt K X t u ∧ IsExclusiveAt K X t v) :
    (∑ t ∈ F, (minLights K (B t) : ℝ)) + (G.card : ℝ) / 2 ≤
      ((F.biUnion fun t => (B t).image fun i => t + i).card : ℝ) := by
  let Used : Finset (EuclideanSpace ℝ (Fin d)) :=
    F.biUnion fun t => (B t).image fun i => t + i
  let users (y : EuclideanSpace ℝ (Fin d)) :
      Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (F ×ˢ X).filter fun p => p.2 ∈ B p.1 ∧ p.1 + p.2 = y
  have hXK : (X : Set _) ⊆ K := fun x hx => hK.frontier_subset (hX hx)
  -- No 3-way collisions (triangle in bipartite B t)
  have husers_le_two : ∀ y ∈ Used, (users y).card ≤ 2 := by
    intro y _
    by_contra hgt
    have hge3 : 3 ≤ (users y).card := by omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (users y).card)
    have h2 : 2 ≤ ((users y).erase p₁).card := by
      rw [Finset.card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂e⟩ := Finset.card_pos.mp (by omega : 0 < ((users y).erase p₁).card)
    have h1 : 1 ≤ (((users y).erase p₁).erase p₂).card := by
      rw [Finset.card_erase_of_mem hp₂e]; omega
    obtain ⟨p₃, hp₃e⟩ := Finset.card_pos.mp (by omega : 0 < (((users y).erase p₁).erase p₂).card)
    have hp₂ : p₂ ∈ users y := Finset.mem_of_mem_erase hp₂e
    have hp₃ : p₃ ∈ users y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃e)
    have hne12 : p₂ ≠ p₁ := Finset.ne_of_mem_erase hp₂e
    have hne13 : p₃ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃e)
    have hne23 : p₃ ≠ p₂ := Finset.ne_of_mem_erase hp₃e
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁FX, hp₁B, hp₁sum⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂FX, hp₂B, hp₂sum⟩
    rcases Finset.mem_filter.mp hp₃ with ⟨hp₃FX, hp₃B, hp₃sum⟩
    have ht₁F : p₁.1 ∈ F := (Finset.mem_product.mp hp₁FX).1
    have ht₂F : p₂.1 ∈ F := (Finset.mem_product.mp hp₂FX).1
    have ht₃F : p₃.1 ∈ F := (Finset.mem_product.mp hp₃FX).1
    have hi₂_B1 : p₂.2 ∈ B p₁.1 := (hclos p₁.1 ht₁F p₂.1 ht₂F p₁.2 hp₁B p₂.2 hp₂B (hp₁sum.trans hp₂sum.symm)).2
    have hi₃_B1 : p₃.2 ∈ B p₁.1 := (hclos p₁.1 ht₁F p₃.1 ht₃F p₁.2 hp₁B p₃.2 hp₃B (hp₁sum.trans hp₃sum.symm)).2
    have hne_i : ∀ a b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        a ≠ b → a.1 + a.2 = y → b.1 + b.2 = y → a.2 ≠ b.2 := by
      intro a b hab ha hb h2eq
      apply hab
      apply Prod.ext
      · have : a.1 + a.2 = b.1 + a.2 := by rw [ha, ← hb, h2eq]
        exact add_right_cancel this
      · exact h2eq
    have hi12 : p₂.2 ≠ p₁.2 := hne_i p₂ p₁ hne12 hp₂sum hp₁sum
    have hi13 : p₃.2 ≠ p₁.2 := hne_i p₃ p₁ hne13 hp₃sum hp₁sum
    have hi23 : p₃.2 ≠ p₂.2 := hne_i p₃ p₂ hne23 hp₃sum hp₂sum
    have hcomp : ∀ a b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        a.1 ∈ F → b.1 ∈ F → a.2 ∈ X → b.2 ∈ X → a.1 + a.2 = y → b.1 + b.2 = y → a.2 ≠ b.2 →
        Compatible K a.2 b.2 := by
      intro a b haF hbF haX hbX has hbs hne
      rw [compatible_iff_inter_interior_nonempty hK.1 (hXK haX) (hXK hbX) hne]
      exact ⟨y, ⟨a.1, hF haF, has⟩, ⟨b.1, hF hbF, hbs⟩⟩
    have hc12 := hcomp p₂ p₁ ht₂F ht₁F (Finset.mem_product.mp hp₂FX).2 (Finset.mem_product.mp hp₁FX).2 hp₂sum hp₁sum hi12
    have hc13 := hcomp p₃ p₁ ht₃F ht₁F (Finset.mem_product.mp hp₃FX).2 (Finset.mem_product.mp hp₁FX).2 hp₃sum hp₁sum hi13
    have hc23 := hcomp p₃ p₂ ht₃F ht₂F (Finset.mem_product.mp hp₃FX).2 (Finset.mem_product.mp hp₂FX).2 hp₃sum hp₂sum hi23
    rcases hBbip p₁.1 ht₁F with ⟨c, hc⟩
    have h1 := hc ⟨p₂.2, hi₂_B1⟩ ⟨p₁.2, hp₁B⟩ hc12
    have h2' := hc ⟨p₃.2, hi₃_B1⟩ ⟨p₁.2, hp₁B⟩ hc13
    have h3 := hc ⟨p₃.2, hi₃_B1⟩ ⟨p₂.2, hi₂_B1⟩ hc23
    have hv1 : (c ⟨p₁.2, hp₁B⟩).1 < 2 := (c ⟨p₁.2, hp₁B⟩).2
    have hv2 : (c ⟨p₂.2, hi₂_B1⟩).1 < 2 := (c ⟨p₂.2, hi₂_B1⟩).2
    have hv3 : (c ⟨p₃.2, hi₃_B1⟩).1 < 2 := (c ⟨p₃.2, hi₃_B1⟩).2
    have hne_v12 : (c ⟨p₂.2, hi₂_B1⟩).1 ≠ (c ⟨p₁.2, hp₁B⟩).1 := fun h => h1 (Fin.ext h)
    have hne_v13 : (c ⟨p₃.2, hi₃_B1⟩).1 ≠ (c ⟨p₁.2, hp₁B⟩).1 := fun h => h2' (Fin.ext h)
    have hne_v23 : (c ⟨p₃.2, hi₃_B1⟩).1 ≠ (c ⟨p₂.2, hi₂_B1⟩).1 := fun h => h3 (Fin.ext h)
    omega
  -- Double counting: #Used = ∑_{t ∈ F} ∑_{i ∈ B t} (1 / #(users (t + i)))
  have hdouble : (Used.card : ℝ) =
      ∑ t ∈ F, ∑ i ∈ B t, (1 : ℝ) / ((users (t + i)).card : ℝ) := by
    have h1 : (Used.card : ℝ) =
        ∑ y ∈ Used, ∑ _p ∈ users y, (1 : ℝ) / ((users y).card : ℝ) := by
      have hcard : (Used.card : ℝ) = ∑ _y ∈ Used, (1 : ℝ) := by simp
      rw [hcard]
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases Finset.mem_biUnion.mp hy with ⟨t, htF, hti⟩
      rcases Finset.mem_image.mp hti with ⟨i, hiB, rfl⟩
      have hpos : 0 < (users (t + i)).card := Finset.card_pos.mpr ⟨(t, i),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, hBsub t htF hiB⟩, hiB, rfl⟩⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self (Nat.cast_ne_zero.mpr (ne_of_gt hpos))]
    rw [h1]
    -- Rewrite LHS as sum over pairs (t, i) ∈ (F ×ˢ X).filter (i ∈ B t)
    let Pairs : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (F ×ˢ X).filter fun p => p.2 ∈ B p.1
    have hLHS : ∑ y ∈ Used, ∑ p ∈ users y, (1 : ℝ) / ((users y).card : ℝ) =
        ∑ p ∈ Pairs, (1 : ℝ) / ((users (p.1 + p.2)).card : ℝ) := by
      have hpart : ∀ p ∈ Pairs, p.1 + p.2 ∈ Used := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpFX, hpB⟩
        exact Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hpFX).1,
          Finset.mem_image.mpr ⟨p.2, hpB, rfl⟩⟩
      symm
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (f := fun p => (1 : ℝ) / ((users (p.1 + p.2)).card : ℝ)) hpart]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfib : (Pairs.filter fun p => p.1 + p.2 = y) = users y := by
        ext p; simp [Pairs, users, and_assoc]
      rw [hfib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2]
    have hRHS : ∑ t ∈ F, ∑ i ∈ B t, (1 : ℝ) / ((users (t + i)).card : ℝ) =
        ∑ p ∈ Pairs, (1 : ℝ) / ((users (p.1 + p.2)).card : ℝ) := by
      have h1' : ∑ t ∈ F, ∑ i ∈ B t, (1 : ℝ) / ((users (t + i)).card : ℝ) =
          ∑ t ∈ F, ∑ i ∈ X, if i ∈ B t then (1 : ℝ) / ((users (t + i)).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hBsub t ht)]
      rw [h1', ← Finset.sum_product']
      rw [← Finset.sum_filter]
    rw [hLHS, hRHS]
  -- Per-t bound via minLights_bipartite_partial_bijection
  have hper_t : ∀ t ∈ F,
      (minLights K (B t) : ℝ) + (if t ∈ G then (1 : ℝ) / 2 else 0) ≤
        ∑ i ∈ B t, (1 : ℝ) / ((users (t + i)).card : ℝ) := by
    intro t htF
    -- Arrow relation on B t: j → i iff j ≠ i ∧ t + i - j ∈ F ∧ j ∈ B (t + i - j)
    let arrow (j i : EuclideanSpace ℝ (Fin d)) : Prop :=
      j ∈ B t ∧ i ∈ B t ∧ j ≠ i ∧ t + i - j ∈ F ∧ j ∈ B (t + i - j)
    -- Every arrow connects compatible targets
    have harrow_comp : ∀ j i, arrow j i → Compatible K j i := by
      intro j i ⟨hjB, hiB, hne, hsF, hjBs⟩
      rw [compatible_iff_inter_interior_nonempty hK.1 (hXK (hBsub t htF hjB)) (hXK (hBsub t htF hiB)) hne]
      exact ⟨t + i, ⟨t + i - j, hF hsF, by abel⟩, ⟨t, hF htF, rfl⟩⟩
    -- Indegree ≤ 1
    have harrow_in_le1 : ∀ j₁ j₂ i, arrow j₁ i → arrow j₂ i → j₁ = j₂ := by
      intro j₁ j₂ i h1 h2
      by_contra hne
      let p₀ := (t, i)
      let p₁ := (t + i - j₁, j₁)
      let p₂ := (t + i - j₂, j₂)
      have hp₀ : p₀ ∈ users (t + i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, hBsub t htF h1.2.1⟩, h1.2.1, rfl⟩
      have hp₁ : p₁ ∈ users (t + i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2.2.2.1, hBsub t htF h1.1⟩,
          h1.2.2.2.2, by dsimp [p₁]; abel⟩
      have hp₂ : p₂ ∈ users (t + i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2.2.2.2.1, hBsub t htF h2.1⟩,
          h2.2.2.2.2, by dsimp [p₂]; abel⟩
      have hsub : ({p₀, p₁, p₂} : Finset _) ⊆ users (t + i) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      have hne01 : p₀ ≠ p₁ := fun h => h1.2.2.1 (congrArg Prod.snd h).symm
      have hne02 : p₀ ≠ p₂ := fun h => h2.2.2.1 (congrArg Prod.snd h).symm
      have hne12 : p₁ ≠ p₂ := fun h => hne (congrArg Prod.snd h)
      have hcard3 : ({p₀, p₁, p₂} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
          Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
      have hused : t + i ∈ Used :=
        Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨i, h1.2.1, rfl⟩⟩
      have hle2 := husers_le_two (t + i) hused
      have hle3 : 3 ≤ (users (t + i)).card := hcard3 ▸ Finset.card_le_card hsub
      omega
    -- Outdegree ≤ 1 (otherwise t - j illuminates triangle {j, i₁, i₂} in B t)
    have harrow_out_le1 : ∀ j i₁ i₂, arrow j i₁ → arrow j i₂ → i₁ = i₂ := by
      intro j i₁ i₂ h1 h2
      by_contra hne
      have hil_j : Illuminates K (t - j) j := ⟨1, zero_lt_one, by simpa using hF htF⟩
      have hil_1 : Illuminates K (t - j) i₁ := ⟨1, zero_lt_one, by
        have : i₁ + (1 : ℝ) • (t - j) = t + i₁ - j := by rw [one_smul]; abel
        rw [this]; exact hF h1.2.2.2.1⟩
      have hil_2 : Illuminates K (t - j) i₂ := ⟨1, zero_lt_one, by
        have : i₂ + (1 : ℝ) • (t - j) = t + i₂ - j := by rw [one_smul]; abel
        rw [this]; exact hF h2.2.2.2.1⟩
      have hc1 : Compatible K j i₁ := ⟨h1.2.2.1, t - j, hil_j, hil_1⟩
      have hc2 : Compatible K j i₂ := ⟨h2.2.2.1, t - j, hil_j, hil_2⟩
      have hc12 : Compatible K i₁ i₂ := ⟨hne, t - j, hil_1, hil_2⟩
      rcases hBbip t htF with ⟨c, hc⟩
      have hne1 := hc ⟨j, h1.1⟩ ⟨i₁, h1.2.1⟩ hc1
      have hne2 := hc ⟨j, h1.1⟩ ⟨i₂, h2.2.1⟩ hc2
      have hne12 := hc ⟨i₁, h1.2.1⟩ ⟨i₂, h2.2.1⟩ hc12
      have hv0 := (c ⟨j, h1.1⟩).2
      have hv1 := (c ⟨i₁, h1.2.1⟩).2
      have hv2 := (c ⟨i₂, h2.2.1⟩).2
      have hnv1 : (c ⟨j, h1.1⟩).1 ≠ (c ⟨i₁, h1.2.1⟩).1 := fun h => hne1 (Fin.ext h)
      have hnv2 : (c ⟨j, h1.1⟩).1 ≠ (c ⟨i₂, h2.2.1⟩).1 := fun h => hne2 (Fin.ext h)
      have hnv12 : (c ⟨i₁, h1.2.1⟩).1 ≠ (c ⟨i₂, h2.2.1⟩).1 := fun h => hne12 (Fin.ext h)
      omega
    -- Define succ : E → Option E encoding arrow
    let succ (j : EuclideanSpace ℝ (Fin d)) : Option (EuclideanSpace ℝ (Fin d)) :=
      if h : ∃ i, arrow j i then some (Classical.choose h) else none
    have hsucc_iff : ∀ j i, succ j = some i ↔ arrow j i := by
      intro j i
      dsimp [succ]
      split_ifs with h
      · constructor
        · intro heq; rw [← Option.some.inj heq]; exact Classical.choose_spec h
        · intro ha; exact congrArg some (harrow_out_le1 j _ i (Classical.choose_spec h) ha)
      · constructor
        · intro heq; cases heq
        · intro ha; exact absurd ⟨i, ha⟩ h
    have hsucc_mem : ∀ j ∈ B t, ∀ i, succ j = some i → i ∈ B t ∧ Compatible K j i := by
      intro j _ i hji
      have ha := (hsucc_iff j i).mp hji
      exact ⟨ha.2.1, harrow_comp j i ha⟩
    have hsucc_inj : ∀ j₁ ∈ B t, ∀ j₂ ∈ B t, ∀ i,
        succ j₁ = some i → succ j₂ = some i → j₁ = j₂ := by
      intro j₁ _ j₂ _ i h1 h2
      exact harrow_in_le1 j₁ j₂ i ((hsucc_iff j₁ i).mp h1) ((hsucc_iff j₂ i).mp h2)
    -- Count incoming arrows = count outgoing arrows
    let inSet : Finset (EuclideanSpace ℝ (Fin d)) := (B t).filter fun i => ∃ j ∈ B t, succ j = some i
    let outSet : Finset (EuclideanSpace ℝ (Fin d)) := (B t).filter fun j => (succ j).isSome
    have hin_eq_out : inSet.card = outSet.card := by
      let f (j : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (succ j).getD j
      have himg : outSet.image f = inSet := by
        ext i
        simp only [Finset.mem_image, inSet, outSet, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hjB, hjs⟩, rfl⟩
          rcases Option.isSome_iff_exists.mp hjs with ⟨i', hi'⟩
          have hf : f j = i' := by simp [f, hi']
          rw [hf]
          exact ⟨(hsucc_mem j hjB i' hi').1, j, hjB, hi'⟩
        · rintro ⟨_, j, hjB, hji⟩
          exact ⟨j, ⟨hjB, by rw [hji]; rfl⟩, by simp [f, hji]⟩
      have hinj : Set.InjOn f (outSet : Set _) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_filter.mp hj₁
        have h2 := Finset.mem_filter.mp hj₂
        rcases Option.isSome_iff_exists.mp h1.2 with ⟨i₁, hi₁⟩
        rcases Option.isSome_iff_exists.mp h2.2 with ⟨i₂, hi₂⟩
        have hfeq : i₁ = i₂ := by simpa [f, hi₁, hi₂] using heq
        subst hfeq
        exact hsucc_inj j₁ h1.1 j₂ h2.1 i₁ hi₁ hi₂
      rw [← himg, Finset.card_image_of_injOn hinj]
    -- Share lower bound: ∑_{i ∈ B t} 1 / #(users (t + i)) ≥ #(B t) - outSet.card / 2
    have hshare : ((B t).card : ℝ) - (outSet.card : ℝ) / 2 ≤
        ∑ i ∈ B t, (1 : ℝ) / ((users (t + i)).card : ℝ) := by
      have hterm : ∀ i ∈ B t,
          (if i ∈ inSet then (1 : ℝ) / 2 else 1) ≤ (1 : ℝ) / ((users (t + i)).card : ℝ) := by
        intro i hiB
        have hused : t + i ∈ Used :=
          Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨i, hiB, rfl⟩⟩
        have hti_mem : (t, i) ∈ users (t + i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, hBsub t htF hiB⟩, hiB, rfl⟩
        have hpos : 1 ≤ (users (t + i)).card := Finset.card_pos.mpr ⟨_, hti_mem⟩
        have hle2 := husers_le_two (t + i) hused
        split_ifs with hin
        · have hle2R : ((users (t + i)).card : ℝ) ≤ 2 := by exact_mod_cast hle2
          have hposR : (0 : ℝ) < ((users (t + i)).card : ℝ) := by exact_mod_cast hpos
          exact one_div_le_one_div_of_le hposR hle2R
        · -- If i ∉ inSet, then users(t + i) = {(t, i)}, so card = 1!
          have hcard1 : (users (t + i)).card = 1 := by
            apply le_antisymm _ hpos
            have hsub : users (t + i) ⊆ {(t, i)} := by
              intro p hp
              rw [Finset.mem_singleton]
              by_contra hne
              rcases Finset.mem_filter.mp hp with ⟨hpFX, hpB, hpsum⟩
              have hsF : p.1 ∈ F := (Finset.mem_product.mp hpFX).1
              have hj_ne_i : p.2 ≠ i := by
                intro heq
                apply hne
                apply Prod.ext
                · rw [heq] at hpsum
                  exact add_right_cancel hpsum
                · exact heq
              have hjBt : p.2 ∈ B t :=
                (hclos t htF p.1 hsF i hiB p.2 hpB hpsum.symm).2
              have hs_eq : p.1 = t + i - p.2 := by
                have := hpsum; exact eq_sub_of_add_eq hpsum
              have ha : arrow p.2 i :=
                ⟨hjBt, hiB, hj_ne_i, hs_eq ▸ hsF, hs_eq ▸ hpB⟩
              exact hin (Finset.mem_filter.mpr ⟨hiB, p.2, hjBt, (hsucc_iff p.2 i).mpr ha⟩)
            exact (Finset.card_le_card hsub).trans (by simp)
          rw [hcard1]; norm_num
      have hsum_ge := Finset.sum_le_sum hterm
      have hsum_eval : ∑ i ∈ B t, (if i ∈ inSet then (1 : ℝ) / 2 else 1) =
          ((B t).card : ℝ) - (inSet.card : ℝ) / 2 := by
        have h1 : ∀ i ∈ B t, (if i ∈ inSet then (1 : ℝ) / 2 else 1) =
            (1 : ℝ) - (if i ∈ inSet then (1 : ℝ) / 2 else 0) := by
          intro i _; split_ifs <;> norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_eval, hin_eq_out] at hsum_ge
      exact hsum_ge
    -- Apply minLights_bipartite_partial_bijection
    have hmatch := minLights_bipartite_partial_bijection hK (B t).card (B t) le_rfl
      (hBbip t htF) succ hsucc_mem hsucc_inj
    split_ifs with htG
    · obtain ⟨_, u, huB, v, hvB, huv, hu_ex, hv_ex⟩ := hG t htG
      have hexcl_in0 : ∀ z ∈ B t, IsExclusiveAt K X t z → ∀ j ∈ B t, succ j ≠ some z := by
        intro z hzB hz_ex j _ hjeq
        have ha := (hsucc_iff j z).mp hjeq
        have hzX : z ∈ X := hBsub t htF hzB
        have hjX : j ∈ X := hBsub t htF ha.1
        have hz_mem : z ∈ X.filter fun x => t + z ∈ (fun p => p + x) '' interior K :=
          Finset.mem_filter.mpr ⟨hzX, t, hF htF, rfl⟩
        have hj_mem : j ∈ X.filter fun x => t + z ∈ (fun p => p + x) '' interior K :=
          Finset.mem_filter.mpr ⟨hjX, t + z - j, hF ha.2.2.2.1, by abel⟩
        have hsub : ({j, z} : Finset _) ⊆ X.filter fun x => t + z ∈ (fun p => p + x) '' interior K := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2le : 2 ≤ (X.filter fun x => t + z ∈ (fun p => p + x) '' interior K).card := by
          rw [← Finset.card_pair ha.2.2.1]; exact Finset.card_le_card hsub
        unfold IsExclusiveAt at hz_ex
        omega
      have hbound := hmatch.2 u huB v hvB huv (hexcl_in0 u huB hu_ex) (hexcl_in0 v hvB hv_ex)
      have hboundR : (2 : ℝ) * (minLights K (B t) : ℝ) + (outSet.card : ℝ) + 1 ≤
          2 * ((B t).card : ℝ) := by exact_mod_cast hbound
      linarith
    · have hbound := hmatch.1
      have hboundR : (2 : ℝ) * (minLights K (B t) : ℝ) + (outSet.card : ℝ) ≤
          2 * ((B t).card : ℝ) := by exact_mod_cast hbound
      linarith
  -- Sum hper_t over t ∈ F
  have hGsub : G ⊆ F := fun t ht => (hG t ht).1
  have hsum := Finset.sum_le_sum hper_t
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hGsub, Finset.sum_const, nsmul_eq_mul, ← hdouble] at hsum
  linarith

/-- Helper: measurability of `t ↦ (minLights K (missedSet K X Q t) : ℝ)`. -/
private lemma measurable_minLights_missedSet
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (X Q : Finset (EuclideanSpace ℝ (Fin d))) :
    Measurable (fun t : EuclideanSpace ℝ (Fin d) => (minLights K (missedSet K X Q t) : ℝ)) := by
  have hfiber : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      MeasurableSet {t : EuclideanSpace ℝ (Fin d) | missedSet K X Q t = S} := by
    intro S
    by_cases hSX : S ⊆ X \ Q
    · have heq : {t : EuclideanSpace ℝ (Fin d) | missedSet K X Q t = S} =
          (⋂ x ∈ S, ⋂ q ∈ Q, {t | ¬ Illuminates K (t - q) x}) ∩
          (⋂ x ∈ (X \ Q) \ S, ⋃ q ∈ Q, {t | Illuminates K (t - q) x}) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro hEq
          refine ⟨fun x hxS q hqQ => ?_, fun x hxDiff => ?_⟩
          · rw [← hEq] at hxS
            exact (Finset.mem_filter.mp hxS).2 q hqQ
          · rcases Finset.mem_sdiff.mp hxDiff with ⟨hxXQ, hxnotS⟩
            have : x ∉ missedSet K X Q t := by rwa [hEq]
            by_contra hno
            push Not at hno
            exact this (Finset.mem_filter.mpr ⟨hxXQ, hno⟩)
        · rintro ⟨h1, h2⟩
          ext x
          simp only [missedSet, Finset.mem_filter]
          constructor
          · rintro ⟨hxXQ, hno⟩
            by_contra hxnotS
            obtain ⟨q, hqQ, hqil⟩ := h2 x (Finset.mem_sdiff.mpr ⟨hxXQ, hxnotS⟩)
            exact hno q hqQ hqil
          · intro hxS
            exact ⟨hSX hxS, h1 x hxS⟩
      rw [heq]
      have hopen_il : ∀ x q : EuclideanSpace ℝ (Fin d),
          MeasurableSet {t : EuclideanSpace ℝ (Fin d) | Illuminates K (t - q) x} := fun x q =>
        (isOpen_illuminates x).measurableSet.preimage (measurable_sub_const q)
      refine (MeasurableSet.biInter S.countable_toSet fun x _ =>
          MeasurableSet.biInter Q.countable_toSet fun q _ => (hopen_il x q).compl).inter
        (MeasurableSet.biInter ((X \ Q) \ S).countable_toSet fun x _ =>
          MeasurableSet.biUnion Q.countable_toSet fun q _ => hopen_il x q)
    · have hempty : {t : EuclideanSpace ℝ (Fin d) | missedSet K X Q t = S} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hSX (hEq ▸ Finset.filter_subset _ _)
      rw [hempty]; exact MeasurableSet.empty
  have hfun : (fun t => (minLights K (missedSet K X Q t) : ℝ)) =
      fun t => ∑ S ∈ (X \ Q).powerset,
        Set.indicator {u | missedSet K X Q u = S} (fun _ => (minLights K S : ℝ)) t := by
    ext t
    have hmem : missedSet K X Q t ∈ (X \ Q).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single (missedSet K X Q t)
      (fun S _ hne => Set.indicator_of_notMem (fun h : missedSet K X Q t = S => hne h.symm) _)
      (fun h => absurd hmem h)]
    exact (Set.indicator_of_mem (s := {u | missedSet K X Q u = missedSet K X Q t})
      rfl (fun _ => (minLights K (missedSet K X Q t) : ℝ))).symm
  rw [hfun]
  exact Finset.measurable_sum _ fun S _ => measurable_const.indicator (hfiber S)

/-- Helper: missedSet satisfies collision closure and avoids `U + Q`. -/
private lemma missedSet_collision_closure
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
      have h1 : (1 / (1 + ε)) + (ε / (1 + ε)) = 1 := by field_simp
      have hne : 1 + ε ≠ 0 := ne_of_gt hpos1
      calc
        v + (ε / (1 + ε)) • (a + u - v - q)
            = ((1 : ℝ) - ε / (1 + ε)) • v + (ε / (1 + ε)) • (a - q) + (ε / (1 + ε)) • u := by
          rw [sub_smul, one_smul]
          have : a + u - v - q = (a - q) + u - v := by abel
          rw [this, smul_sub, smul_add]
          abel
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

private lemma missedSet_avoids_UQ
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

/-- Proof of Theorem 1.4 (`list`). -/
theorem theorem_1_4_proof
    {hd : 1 ≤ d}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (X : Set _) ⊆ frontier K) (hQ : Q ⊆ X)
    (hbip : ∀ t ∈ interior K, IsColorable K (missedSet K X Q t) 2)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    Integrable (fun t => (minLights K (missedSet K X Q t) : ℝ)) μ ∧
      (minLights K X : ℝ) - (Q.card : ℝ) ≤
        ∫ t, (minLights K (missedSet K X Q t) : ℝ) ∂μ ∧
      ∫ t, (minLights K (missedSet K X Q t) : ℝ) ∂μ ≤
        measureUnionMass μ X - measureUnionMass μ Q := by
  by_cases hXempty : X = ∅
  · subst hXempty
    have hQe : Q = ∅ := Finset.subset_empty.mp hQ
    subst hQe
    simp [missedSet, minLights_empty, measureUnionMass_empty]
  · have hXne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hXempty
    let b (t : EuclideanSpace ℝ (Fin d)) : ℝ := (minLights K (missedSet K X Q t) : ℝ)
    have hb_meas : Measurable b := measurable_minLights_missedSet K X Q
    have hb_nn : ∀ t, 0 ≤ b t := fun _ => Nat.cast_nonneg _
    have hb_le : ∀ t, b t ≤ (X.card : ℝ) := fun t => by
      dsimp [b]
      have hle : minLights K (missedSet K X Q t) ≤ X.card :=
        (minLights_le_card hK _).trans
          (Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
      exact_mod_cast hle
    have hb_int : Integrable b μ :=
      (integrable_const (X.card : ℝ)).mono' hb_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (hb_nn t)]; exact hb_le t)
    -- Lower bound: for all t ∈ interior K, m(X) - #Q ≤ m(W(t))
    have hlow_pt : ∀ t ∈ interior K, (minLights K X : ℝ) - (Q.card : ℝ) ≤ b t := by
      intro t htU
      obtain ⟨V, hVcard, hV⟩ := exists_finset_minLights hK (missedSet K X Q t)
      let VQ : Finset (EuclideanSpace ℝ (Fin d)) := Q.image fun q => t - q
      have hall : IlluminatesSet K (VQ ∪ V) (X : Set _) := by
        intro x hx
        have hxX : x ∈ X := Finset.mem_coe.mp hx
        by_cases hxQ : x ∈ Q
        · exact ⟨t - x, Finset.mem_union_left V (Finset.mem_image_of_mem _ hxQ),
            illuminates_of_mem_interior htU⟩
        · by_cases hxW : x ∈ missedSet K X Q t
          · obtain ⟨v, hv, hxv⟩ := hV x hxW
            exact ⟨v, Finset.mem_union_right VQ hv, hxv⟩
          · have hex : ∃ q ∈ Q, Illuminates K (t - q) x := by
              by_contra hno
              push Not at hno
              exact hxW (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX, hxQ⟩, hno⟩)
            obtain ⟨q, hqQ, hqil⟩ := hex
            exact ⟨t - q, Finset.mem_union_left V (Finset.mem_image_of_mem _ hqQ), hqil⟩
      have hcard_le : minLights K X ≤ Q.card + minLights K (missedSet K X Q t) := by
        calc
          minLights K X ≤ (VQ ∪ V).card := minLights_le_of_illuminatesSet hall
          _ ≤ VQ.card + V.card := Finset.card_union_le VQ V
          _ ≤ Q.card + minLights K (missedSet K X Q t) := by
            rw [hVcard]; exact Nat.add_le_add_right Finset.card_image_le _
      have hR : (minLights K X : ℝ) ≤ (Q.card : ℝ) + b t := by
        dsimp [b]; exact_mod_cast hcard_le
      linarith
    have hμUc : μ (interior K)ᶜ = 0 := by
      rw [measure_compl isOpen_interior.measurableSet (measure_ne_top μ _),
        measure_univ, hμU, tsub_self]
    have hlow_ae : ∀ᵐ t ∂μ, (minLights K X : ℝ) - (Q.card : ℝ) ≤ b t := by
      filter_upwards [ae_iff.mpr hμUc] with t ht
      exact hlow_pt t (by simpa using ht)
    have hlow : (minLights K X : ℝ) - (Q.card : ℝ) ≤ ∫ t, b t ∂μ := by
      have h1 := integral_mono_ae (integrable_const _) hb_int hlow_ae
      simpa using h1
    -- Upper bound via Lemma 2.1 + Lemma 3.1
    have hup : ∫ t, b t ∂μ ≤ measureUnionMass μ X - measureUnionMass μ Q := by
      apply lemma_2_1_transfer hK hQ hXne b hb_meas (fun t _ => hb_nn t) ⟨X.card, fun t _ => hb_le t⟩ _ μ hμU
      intro F hF
      have h31 := lemma_3_1_local hK hX hF (fun t => missedSet K X Q t)
        (fun t _ => (Finset.filter_subset _ _).trans Finset.sdiff_subset)
        (fun t ht => hbip t (hF ht))
        (fun t _ s _ i hi j hj hsum => missedSet_collision_closure hK hX hi hj hsum)
        ∅ (fun _ h => absurd h (Finset.notMem_empty _))
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at h31
      have hsub : F.biUnion (fun t => (missedSet K X Q t).image fun i => t + i) ⊆
          (F.biUnion fun t => X.image fun x => t + x).filter
            (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K) := by
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨t, htF, hti⟩
        rcases Finset.mem_image.mp hti with ⟨i, hiW, rfl⟩
        have hiX : i ∈ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiW).1).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨i, hiX, rfl⟩⟩,
           missedSet_avoids_UQ hiW⟩
      have hcard_le : ((F.biUnion fun t => (missedSet K X Q t).image fun i => t + i).card : ℝ) ≤
          (((F.biUnion fun t => X.image fun x => t + x).filter
            (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact h31.trans hcard_le
    exact ⟨hb_int, hlow, hup⟩

/-- Proof of Theorem 1.3 (`measure`). -/
theorem theorem_1_3_proof
    {hd : 1 ≤ d}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsConvexBody K)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : (X : Set _) ⊆ frontier K)
    (hcol : IsColorable K X 3)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμU : μ (interior K) = 1) :
    (minLights K X : ℝ) ≤ measureUnionMass μ X ∧
      ∀ u ∈ X, ∀ v ∈ X, Compatible K u v →
        (minLights K X : ℝ) + (μ (exclusivitySet K X u v)).toReal / 2 ≤
          measureUnionMass μ X := by
  by_cases hXempty : X = ∅
  · subst hXempty
    simp [minLights_empty, measureUnionMass_empty]
  · have hXne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hXempty
    rcases hcol with ⟨c, hc⟩
    have hXK : (X : Set _) ⊆ K := fun x hx => hK.frontier_subset (hX hx)
    -- Helper: any single color class Q = {x ∈ X | c x = k₀} is pairwise antipodal and X \ Q is 2-colorable
    have hcolor_class : ∀ k₀ : Fin 3,
        let Q := X.filter fun x => ∃ h : x ∈ X, c ⟨x, h⟩ = k₀
        Q ⊆ X ∧ PairwiseAntipodal K Q ∧ IsColorable K (X \ Q) 2 := by
      intro k₀
      dsimp only
      refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
      · intro x hx y hy hne
        have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
        have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
        obtain ⟨_, hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨_, hcy⟩ := (Finset.mem_filter.mp hy).2
        rw [← not_compatible_iff_antipodal hK (hXK hxX) (hXK hyX) hne]
        intro hcomp
        exact hc ⟨x, hxX⟩ ⟨y, hyX⟩ hcomp (hcx.trans hcy.symm)
      · let recolor (k : Fin 3) : Fin 2 :=
          if h : k.1 < k₀.1 then ⟨k.1, by have := k₀.2; omega⟩
          else ⟨k.1 - 1, by have := k.2; omega⟩
        refine ⟨fun x => recolor (c ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩), ?_⟩
        intro x y hxy heq
        have hxX : x.1 ∈ X := (Finset.mem_sdiff.mp x.2).1
        have hyX : y.1 ∈ X := (Finset.mem_sdiff.mp y.2).1
        have hcx_ne : c ⟨x.1, hxX⟩ ≠ k₀ := fun h =>
          (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨hxX, hxX, h⟩)
        have hcy_ne : c ⟨y.1, hyX⟩ ≠ k₀ := fun h =>
          (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨hyX, hyX, h⟩)
        have hne_c : c ⟨x.1, hxX⟩ ≠ c ⟨y.1, hyX⟩ := hc ⟨x.1, hxX⟩ ⟨y.1, hyX⟩ hxy
        have hv : (recolor (c ⟨x.1, hxX⟩)).1 = (recolor (c ⟨y.1, hyX⟩)).1 := congrArg Fin.val heq
        have h1 : (c ⟨x.1, hxX⟩).1 ≠ k₀.1 := fun h => hcx_ne (Fin.ext h)
        have h2 : (c ⟨y.1, hyX⟩).1 ≠ k₀.1 := fun h => hcy_ne (Fin.ext h)
        have h3 : (c ⟨x.1, hxX⟩).1 ≠ (c ⟨y.1, hyX⟩).1 := fun h => hne_c (Fin.ext h)
        have hb1 := (c ⟨x.1, hxX⟩).2
        have hb2 := (c ⟨y.1, hyX⟩).2
        have hb0 := k₀.2
        dsimp only [recolor] at hv
        split_ifs at hv <;> simp only at hv <;> omega
    -- First assertion: use k₀ = 0 and Theorem 1.4
    have hfirst : (minLights K X : ℝ) ≤ measureUnionMass μ X := by
      let Q := X.filter fun x => ∃ h : x ∈ X, c ⟨x, h⟩ = 0
      obtain ⟨hQsub, hQant, hR2⟩ := hcolor_class 0
      have hbip : ∀ t ∈ interior K, IsColorable K (missedSet K X Q t) 2 := by
        intro t _
        rcases hR2 with ⟨c2, hc2⟩
        have hsub : missedSet K X Q t ⊆ X \ Q := Finset.filter_subset _ _
        exact ⟨fun x => c2 ⟨x.1, hsub x.2⟩, fun x y hxy => hc2 ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ hxy⟩
      have h14 := theorem_1_4_proof (hd := hd) K hK X Q hX hQsub hbip μ hμU
      have hVQ := measureUnionMass_antipodal_eq_card hK (fun x hx => hXK (hQsub hx)) hQant μ hμU
      linarith [h14.2.1, h14.2.2]
    refine ⟨hfirst, ?_⟩
    -- Second assertion: compatible u, v ∈ X
    intro u huX v hvX huv
    have hc_ne : c ⟨u, huX⟩ ≠ c ⟨v, hvX⟩ := hc ⟨u, huX⟩ ⟨v, hvX⟩ huv
    have hk₀_ex : ∃ k₀ : Fin 3, k₀ ≠ c ⟨u, huX⟩ ∧ k₀ ≠ c ⟨v, hvX⟩ := by
      have hu3 := (c ⟨u, huX⟩).2
      have hv3 := (c ⟨v, hvX⟩).2
      have hne3 : (c ⟨u, huX⟩).1 ≠ (c ⟨v, hvX⟩).1 := fun h => hc_ne (Fin.ext h)
      refine ⟨⟨3 - (c ⟨u, huX⟩).1 - (c ⟨v, hvX⟩).1, by omega⟩, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨k₀, hk₀u, hk₀v⟩ := hk₀_ex
    let Q := X.filter fun x => ∃ h : x ∈ X, c ⟨x, h⟩ = k₀
    obtain ⟨hQsub, hQant, hR2⟩ := hcolor_class k₀
    have hu_notQ : u ∉ Q := fun h => hk₀u (Finset.mem_filter.mp h).2.2.symm
    have hv_notQ : v ∉ Q := fun h => hk₀v (Finset.mem_filter.mp h).2.2.symm
    have hbip : ∀ t ∈ interior K, IsColorable K (missedSet K X Q t) 2 := by
      intro t _
      rcases hR2 with ⟨c2, hc2⟩
      have hsub : missedSet K X Q t ⊆ X \ Q := Finset.filter_subset _ _
      exact ⟨fun x => c2 ⟨x.1, hsub x.2⟩, fun x y hxy => hc2 ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ hxy⟩
    -- Measurability of exclusivitySet K X u v
    let E : Set (EuclideanSpace ℝ (Fin d)) := exclusivitySet K X u v
    have hEx_meas : ∀ z ∈ X, MeasurableSet {t : EuclideanSpace ℝ (Fin d) | IsExclusiveAt K X t z} := by
      intro z hzX
      have hopen_x : ∀ x : EuclideanSpace ℝ (Fin d),
          MeasurableSet {t : EuclideanSpace ℝ (Fin d) | t + z ∈ (fun p => p + x) '' interior K} :=
        fun x => ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet.preimage
          (measurable_add_const z)
      have heq : {t : EuclideanSpace ℝ (Fin d) | IsExclusiveAt K X t z} =
          ⋃ x₀ ∈ X, {t | t + z ∈ (fun p => p + x₀) '' interior K} ∩
            ⋂ x ∈ X.erase x₀, {t | t + z ∉ (fun p => p + x) '' interior K} := by
        ext t
        simp only [Set.mem_ofPred_eq, IsExclusiveAt, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_erase]
        constructor
        · intro hcard1
          obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
          have hx₀_in : x₀ ∈ X.filter fun x => t + z ∈ (fun p => p + x) '' interior K := by
            rw [hx₀]; exact Finset.mem_singleton_self x₀
          refine ⟨x₀, (Finset.mem_filter.mp hx₀_in).1, (Finset.mem_filter.mp hx₀_in).2,
            fun x ⟨hne, hxX⟩ hmem => hne ?_⟩
          have : x ∈ ({x₀} : Finset _) := hx₀ ▸ Finset.mem_filter.mpr ⟨hxX, hmem⟩
          exact Finset.mem_singleton.mp this
        · rintro ⟨x₀, hx₀X, hmem₀, hothers⟩
          have hfilt : (X.filter fun x => t + z ∈ (fun p => p + x) '' interior K) = {x₀} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hxX, hmem⟩
              by_contra hne
              exact hothers x ⟨hne, hxX⟩ hmem
            · rintro rfl; exact ⟨hx₀X, hmem₀⟩
          rw [hfilt, Finset.card_singleton]
      rw [heq]
      exact MeasurableSet.biUnion X.countable_toSet fun x₀ _ =>
        (hopen_x x₀).inter (MeasurableSet.biInter (X.erase x₀).countable_toSet fun x _ =>
          (hopen_x x).compl)
    have hE_meas : MeasurableSet E :=
      isOpen_interior.measurableSet.inter ((hEx_meas u huX).inter (hEx_meas v hvX))
    -- Apply Lemma 2.1 to b(t) = m(W(t)) + (1/2) * 1_E(t)
    let b1 (t : EuclideanSpace ℝ (Fin d)) : ℝ := (minLights K (missedSet K X Q t) : ℝ)
    let b2 (t : EuclideanSpace ℝ (Fin d)) : ℝ := Set.indicator E (fun _ => (1 : ℝ) / 2) t
    let b (t : EuclideanSpace ℝ (Fin d)) : ℝ := b1 t + b2 t
    have hb1_meas : Measurable b1 := measurable_minLights_missedSet K X Q
    have hb2_meas : Measurable b2 := measurable_const.indicator hE_meas
    have hb_meas : Measurable b := hb1_meas.add hb2_meas
    have hb_nn : ∀ t ∈ interior K, 0 ≤ b t := fun t _ =>
      add_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => by norm_num) t)
    have hb_bdd : ∃ M : ℝ, ∀ t ∈ interior K, b t ≤ M :=
      ⟨(X.card : ℝ) + 1, fun t _ => by
        have h1 : b1 t ≤ (X.card : ℝ) := by
          dsimp [b1]
          exact_mod_cast (minLights_le_card hK _).trans
            (Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
        have h2 : b2 t ≤ 1 := by
          dsimp [b2]; by_cases ht : t ∈ E <;> simp [ht]; norm_num
        linarith⟩
    have htrans := lemma_2_1_transfer hK hQsub hXne b hb_meas hb_nn hb_bdd ?_ μ hμU
    · -- Integrate b = b1 + b2 and use Theorem 1.4 lower bound
      have h14 := theorem_1_4_proof (hd := hd) K hK X Q hX hQsub hbip μ hμU
      have hb2_int : Integrable b2 μ :=
        (integrable_const ((1 : ℝ) / 2)).indicator hE_meas
      have hb2_eval : ∫ t, b2 t ∂μ = (μ E).toReal / 2 := by
        dsimp [b2]
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
        ring
      rw [integral_add h14.1 hb2_int, hb2_eval] at htrans
      have hVQ := measureUnionMass_antipodal_eq_card hK (fun x hx => hXK (hQsub hx)) hQant μ hμU
      linarith [h14.2.1]
    · -- Verify finite hypothesis for any finite F ⊆ interior K
      intro F hF
      let FE : Finset (EuclideanSpace ℝ (Fin d)) := F.filter fun t => t ∈ E
      let G : Finset (EuclideanSpace ℝ (Fin d)) :=
        FE.filter fun t => u ∈ missedSet K X Q t ∧ v ∈ missedSet K X Q t
      let H : Finset (EuclideanSpace ℝ (Fin d)) := FE \ G
      have h31 := lemma_3_1_local hK hX hF (fun t => missedSet K X Q t)
        (fun t _ => (Finset.filter_subset _ _).trans Finset.sdiff_subset)
        (fun t ht => hbip t (hF ht))
        (fun t _ s _ i hi j hj hsum => missedSet_collision_closure hK hX hi hj hsum)
        G (fun t htG => by
          have htFE : t ∈ FE := (Finset.mem_filter.mp htG).1
          have htF : t ∈ F := (Finset.mem_filter.mp htFE).1
          have htE : t ∈ E := (Finset.mem_filter.mp htFE).2
          have hW := (Finset.mem_filter.mp htG).2
          exact ⟨htF, u, hW.1, v, hW.2, huv, htE.2.1, htE.2.2⟩)
      let Used : Finset (EuclideanSpace ℝ (Fin d)) :=
        F.biUnion fun t => (missedSet K X Q t).image fun i => t + i
      let AllOut : Finset (EuclideanSpace ℝ (Fin d)) :=
        (F.biUnion fun t => X.image fun x => t + x).filter
          (fun y => y ∉ ⋃ q ∈ Q, (fun p => p + q) '' interior K)
      have hUsed_sub : Used ⊆ AllOut := by
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨t, htF, hti⟩
        rcases Finset.mem_image.mp hti with ⟨i, hiW, rfl⟩
        have hiX : i ∈ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiW).1).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨i, hiX, rfl⟩⟩,
           missedSet_avoids_UQ hiW⟩
      -- Each t ∈ H contributes an exclusive extra output t + x_t in AllOut \ Used!
      let xH (t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
        if u ∈ missedSet K X Q t then v else u
      have hxH_props : ∀ t ∈ H,
          xH t ∈ X ∧ xH t ∉ Q ∧ xH t ∉ missedSet K X Q t ∧ IsExclusiveAt K X t (xH t) := by
        intro t htH
        have htFE : t ∈ FE := (Finset.mem_sdiff.mp htH).1
        have htE : t ∈ E := (Finset.mem_filter.mp htFE).2
        have htnotG : t ∉ G := (Finset.mem_sdiff.mp htH).2
        dsimp [xH]
        split_ifs with huW
        · have hvW : v ∉ missedSet K X Q t := fun hv =>
            htnotG (Finset.mem_filter.mpr ⟨htFE, huW, hv⟩)
          exact ⟨hvX, hv_notQ, hvW, htE.2.2⟩
        · exact ⟨huX, hu_notQ, huW, htE.2.1⟩
      -- Helper: exclusivity pins down the unique x ∈ X such that t + z ∈ U + x
      have hexcl_unique : ∀ t ∈ F, ∀ z ∈ X, IsExclusiveAt K X t z →
          ∀ x ∈ X, t + z ∈ (fun p => p + x) '' interior K → x = z := by
        intro t htF z hzX hexcl x hxX hmem
        have hz_in : z ∈ X.filter fun a => t + z ∈ (fun p => p + a) '' interior K :=
          Finset.mem_filter.mpr ⟨hzX, t, hF htF, rfl⟩
        have hx_in : x ∈ X.filter fun a => t + z ∈ (fun p => p + a) '' interior K :=
          Finset.mem_filter.mpr ⟨hxX, hmem⟩
        obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hexcl
        rw [ha₀] at hz_in hx_in
        exact (Finset.mem_singleton.mp hx_in).trans (Finset.mem_singleton.mp hz_in).symm
      let Extra : Finset (EuclideanSpace ℝ (Fin d)) := H.image fun t => t + xH t
      have hExtra_sub : Extra ⊆ AllOut := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, htH, rfl⟩
        have htF : t ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htH).1).1
        obtain ⟨hxX, hxnotQ, _, hx_ex⟩ := hxH_props t htH
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨t, htF, Finset.mem_image.mpr ⟨xH t, hxX, rfl⟩⟩, fun hUQ => ?_⟩
        rcases Set.mem_iUnion₂.mp hUQ with ⟨q, hqQ, hqmem⟩
        have hqx := hexcl_unique t htF (xH t) hxX hx_ex q (hQsub hqQ) hqmem
        exact hxnotQ (hqx ▸ hqQ)
      have hdisj : Disjoint Used Extra := by
        rw [Finset.disjoint_right]
        intro y hyE hyU
        rcases Finset.mem_image.mp hyE with ⟨t, htH, rfl⟩
        rcases Finset.mem_biUnion.mp hyU with ⟨s, hsF, hsi⟩
        rcases Finset.mem_image.mp hsi with ⟨i, hiW, hsi_eq⟩
        have htF : t ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htH).1).1
        obtain ⟨hxX, _, hxnotW, hx_ex⟩ := hxH_props t htH
        have hiX : i ∈ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiW).1).1
        have hmem : t + xH t ∈ (fun p => p + i) '' interior K := ⟨s, hF hsF, hsi_eq⟩
        have hix := hexcl_unique t htF (xH t) hxX hx_ex i hiX hmem
        have hst : s = t := by
          rw [hix] at hsi_eq; exact add_right_cancel hsi_eq
        rw [hix, hst] at hiW
        exact hxnotW hiW
      have hExtra_card : Extra.card = H.card := by
        apply Finset.card_image_of_injOn
        intro t₁ ht₁ t₂ ht₂ heq
        have ht₁F : t₁ ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht₁).1).1
        have ht₂F : t₂ ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht₂).1).1
        obtain ⟨hx₁X, _, _, hx₁_ex⟩ := hxH_props t₁ ht₁
        obtain ⟨hx₂X, _, _, _⟩ := hxH_props t₂ ht₂
        have hmem : t₁ + xH t₁ ∈ (fun p => p + xH t₂) '' interior K := ⟨t₂, hF ht₂F, heq.symm⟩
        have hx_eq := hexcl_unique t₁ ht₁F (xH t₁) hx₁X hx₁_ex (xH t₂) hx₂X hmem
        dsimp only at heq
        rw [hx_eq] at heq
        exact add_right_cancel heq
      have hcard_all : Used.card + H.card ≤ AllOut.card := by
        rw [← hExtra_card, ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hUsed_sub hExtra_sub)
      have hFE_card : FE.card = G.card + H.card := by
        have hGFE : G ⊆ FE := Finset.filter_subset _ _
        have h1 : H.card + G.card = FE.card := Finset.card_sdiff_add_card_eq_card hGFE
        omega
      have hsum_b : ∑ t ∈ F, b t =
          (∑ t ∈ F, (minLights K (missedSet K X Q t) : ℝ)) + (FE.card : ℝ) / 2 := by
        dsimp [b, b1, b2]
        rw [Finset.sum_add_distrib]
        congr 1
        have h1 : ∑ t ∈ F, Set.indicator E (fun _ => (1 : ℝ) / 2) t =
            ∑ t ∈ F, if t ∈ E then (1 : ℝ) / 2 else 0 :=
          Finset.sum_congr rfl fun t _ => Set.indicator_apply E _ t
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      have hcard_allR : (Used.card : ℝ) + (H.card : ℝ) ≤ (AllOut.card : ℝ) := by
        exact_mod_cast hcard_all
      have hFE_R : (FE.card : ℝ) = (G.card : ℝ) + (H.card : ℝ) := by exact_mod_cast hFE_card
      have hH_nn : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
      linarith

end HadwigerThreeClasses
