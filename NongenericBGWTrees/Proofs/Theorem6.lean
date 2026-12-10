/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import NongenericBGWTrees.Bridge

/-! Helper lemmas for the proof of Theorem 6. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal BigOperators

namespace NongenericBGWTrees.Proofs.Theorem6

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

open NongenericBGWTrees

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

private theorem integral_sharedGeometricHeightLaw (p : unitInterval) (hp : p ≠ 0)
    {k : ℕ} (f : (Fin k → ℕ) →ᵇ ℝ) :
    ∫ x, f x ∂BGW.LocallyFinite.nongenericSharedGeometricHeightLaw p k =
      ∑' e : Fin (k + 1) → ℕ,
        (∏ i, (p : ℝ) * (1 - (p : ℝ)) ^ e i) * f (fun j => 1 + e 0 + e j.succ) := by
  rw [BGW.LocallyFinite.nongenericSharedGeometricHeightLaw,
    integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable]
  have hint : Integrable
      (fun e : Fin (k + 1) → ℕ => f (fun j => 1 + e 0 + e j.succ))
      (Measure.pi fun _ : Fin (k + 1) => geometricMeasure p) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  rw [integral_countable hint]
  apply tsum_congr
  intro e
  simp only [smul_eq_mul]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, geometricMeasure_real_singleton hp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem main (hμ : HTheta μ θ) {k : ℕ} (hk : 1 ≤ k) {s : Fin k → ℝ}
    (hs0 : ∀ j, 0 < s j) (hs1 : ∀ j, s j < 1) (hs : StrictMono s)
    (f : (Fin k → ℕ) →ᵇ ℝ) :
    Tendsto (fun n => condExpect μ n fun t => f fun j => heightAt t ⌊(n : ℝ) * s j⌋₊) atTop
      (𝓝 (∑' e : Fin (k + 1) → ℕ,
        (∏ i, (1 - offspringMean μ) * offspringMean μ ^ e i) *
          f fun j => 1 + e 0 + e j.succ)) := by
  have _hk : 0 < k := hk
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let p : unitInterval := ⟨1 - offspringMean μ, by constructor <;> linarith [hμ.mean_pos, hμ.mean_lt_one]⟩
  have hp : p ≠ 0 := by
    intro h
    have : (1 : ℝ) - offspringMean μ = 0 := congrArg Subtype.val h
    linarith [hμ.mean_lt_one]
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ) := by
    simp [p, offspringMean]
  have hlim := BGW.LocallyFinite.nongeneric_height_fdd p hL hγ hs0 hs1 hs f
  have hsource : (fun n => condExpect μ n fun t => f fun j =>
      heightAt t ⌊(n : ℝ) * s j⌋₊) =
      (fun n => ∫ x, f x ∂BGW.LocallyFinite.nongenericHeightVectorLaw μ s n) := by
    funext n
    rw [Bridge.condExpect_eq_integral_of_bounded]
    · rw [BGW.LocallyFinite.nongenericHeightVectorLaw,
        integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    · exact ⟨‖f‖, fun _ => f.norm_coe_le_norm _⟩
  have htarget : ∫ x, f x ∂BGW.LocallyFinite.nongenericSharedGeometricHeightLaw p k =
      ∑' e : Fin (k + 1) → ℕ,
        (∏ i, (1 - offspringMean μ) * offspringMean μ ^ e i) *
          f (fun j => 1 + e 0 + e j.succ) := by
    rw [integral_sharedGeometricHeightLaw p hp]
    apply tsum_congr
    intro e
    simp only [p, sub_sub_cancel]
  rw [hsource, ← htarget]
  exact hlim

end NongenericBGWTrees.Proofs.Theorem6
