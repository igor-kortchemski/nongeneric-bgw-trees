/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge

/-! Helper lemmas for the proof of Theorem 2.1. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal BigOperators

namespace NongenericBGWTrees.Proofs.Theorem2_1

noncomputable def swapFirstMaxDrop (n : ℕ) (x : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  let j : Option (Fin n) := (List.finRange n).find? fun i => decide (∀ l, x l ≤ x i)
  fun i => if (j.map (·.val)) = some i.val then x ⟨n - 1, by have := i.isLt; omega⟩
    else x ⟨i, by have := i.isLt; omega⟩

private lemma find_firstMaxIndex {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (List.finRange (n + 1)).find? (fun i => decide (∀ l, x l ≤ x i)) =
      some (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex x) := by
  rw [← List.ofFn_id]
  apply (List.find?_ofFn_eq_some_of_injective
    (f := (id : Fin (n + 1) → Fin (n + 1))) Function.injective_id).2
  simp only [id_eq, decide_eq_true_eq]
  have hj := (Finset.min'_eq_iff
    (Finset.univ.filter fun i => ∀ l, x l ≤ x i)
    (by
      obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
      exact ⟨i, by simpa using hi⟩)
    (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex x)).mp rfl
  have hj1 : ∀ l, x l ≤ x (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex x) := by
    simpa using hj.1
  refine ⟨hj1, fun k hk hmax => ?_⟩
  exact (not_le_of_gt hk) (hj.2 k (by simpa using hmax))

private lemma swapFirstMaxDrop_eq_alSwapDrop (n : ℕ) :
    swapFirstMaxDrop n = BGW.Probability.OneLargeJump.ArmendarizLoulakis.alSwapDrop n := by
  funext x
  cases n with
  | zero => funext i; exact i.elim0
  | succ n =>
      funext i
      change Fin n at i
      simp only [swapFirstMaxDrop,
        BGW.Probability.OneLargeJump.ArmendarizLoulakis.alSwapDrop]
      rw [find_firstMaxIndex x]
      simp only [Option.map_some, Option.some.injEq]
      rw [Equiv.swap_apply_def]
      by_cases hi : i.castSucc = BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex x
      · have hval : (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex x).val =
            i.val := by
          rw [← hi]
          rfl
        simp only [hval, hi, ↓reduceIte, Nat.add_sub_cancel]
        congr 1
      · have hj : (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex x).val ≠
            i.val := by
          intro h
          exact hi (Fin.ext h.symm)
        rw [ite_eq_right hi, ite_eq_right (Fin.castSucc_ne_last i)]
        simp only [hj, ↓reduceIte]
        congr 1

private lemma abs_measureReal_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set α}
    (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ tvDist P Q := by
  have h := (P.toSignedMeasure - Q.toSignedMeasure).le_variation MeasurableSet.univ
    (P := {A}) (by simp) (by simp)
  simp only [Finset.sum_singleton, sub_apply,
    Measure.toSignedMeasure_apply, hA, ↓reduceIte] at h
  change ‖P.real A - Q.real A‖ₑ ≤
    VectorMeasure.etvDist P.toSignedMeasure Q.toSignedMeasure at h
  rw [← MeasureTheory.etvDist_eq_etvDist_toSignedMeasure] at h
  have hr := (ENNReal.toReal_le_toReal (by simp) (etvDist_ne_top P Q)).2 h
  simpa [MeasureTheory.tvDist, Real.norm_eq_abs] using hr

private lemma centeredIncrementLaw_eq (μ : Measure ℕ) :
    BGW.LocallyFinite.centeredIncrementLaw μ (1 - offspringMean μ) =
      μ.map fun k : ℕ => (k : ℝ) - offspringMean μ := by
  unfold BGW.LocallyFinite.centeredIncrementLaw
  congr 1
  funext k
  ring

theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x → ∀ A : Set (Fin (n - 1) → ℝ), MeasurableSet A →
      |(((Measure.pi fun _ : Fin n => μ.map fun k : ℕ => (k : ℝ) - offspringMean μ)[|
            {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc x (x + 1)}]).map (swapFirstMaxDrop n)).real A -
        (Measure.pi fun _ : Fin (n - 1) => μ.map fun k : ℕ => (k : ℝ) - offspringMean μ).real A|
        ≤ δ := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - (1 - offspringMean μ) := by
    rw [offspringMean]
    ring
  have htv := hL.tvDist_swapDrop_linear hγ ε hε δ hδ
  rw [centeredIncrementLaw_eq] at htv
  filter_upwards [htv] with n hn
  intro x hx A hA
  rw [swapFirstMaxDrop_eq_alSwapDrop]
  exact (abs_measureReal_sub_le_tvDist _ _ hA).trans (hn x hx)

end NongenericBGWTrees.Proofs.Theorem2_1
