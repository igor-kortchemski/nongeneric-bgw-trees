/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericFluctuations

/-! Helper lemmas for the proof of Theorem 1. -/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction ProbabilityTheory

namespace NongenericBGWTrees.Proofs.Theorem1

open BGW.LocallyFinite
open BGW.StableTrees
open BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

private lemma eventually_sizeEvent_ne_zero {L : ℝ → ℝ}
    (h : IsNongenericLaw μ θ L) :
    ∀ᶠ n : ℕ in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0 := by
  have hnat : ∀ᶠ k : ℕ in atTop, 0 < L (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h.eventually_pos
  have hprev : ∀ᶠ n : ℕ in atTop, 0 < L ((n - 1 : ℕ) : ℝ) :=
    (tendsto_sub_atTop_nat 1).eventually hnat
  filter_upwards [hprev, eventually_gt_atTop 1] with n hnL hn
  have hn1 : 1 ≤ n - 1 := by omega
  have hnpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast hn1
  have hden : 0 < ((n - 1 : ℕ) : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hnpos _
  have hreal : 0 < μ.real {n - 1} := by rw [h.atom (n - 1) hn1]; positivity
  have hμn : μ {n - 1} ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hreal
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  let t : PlaneTree := .node (List.replicate (n - 1) .leaf)
  refine ⟨t, ?_, ?_⟩
  · simp only [t, PlaneTree.size_node, List.map_replicate, List.sum_replicate,
      PlaneTree.leaf, List.map_nil, List.sum_nil, add_zero, nsmul_eq_mul, mul_one]
    exact Nat.add_sub_cancel' (by omega)
  · simp only [t, PlaneTree.weight_node, List.length_replicate, List.map_replicate,
      List.prod_replicate, PlaneTree.weight_leaf]
    have hzero : μ {0} ≠ 0 := by
      intro hzero
      have hint := Bridge.integrable_natCast (Bridge.hTheta_of_isNongenericLaw h)
      have hle : (1 : ℝ) ≤ ∫ k, (k : ℝ) ∂μ := by
        calc
          (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂μ := by simp
          _ ≤ ∫ k, (k : ℝ) ∂μ := by
            apply integral_mono_ae (integrable_const 1) hint
            have hae : ∀ᵐ k : ℕ ∂μ, k ≠ 0 := by simp [ae_iff, hzero]
            filter_upwards [hae] with k hk
            have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
            exact_mod_cast hk'
      exact (not_le_of_gt h.mean_lt_one) hle
    exact mul_ne_zero hμn (pow_ne_zero _ hzero)

private lemma weak_of_cdf_tendsto {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun n => (P n : Measure ℝ).real (Set.Iic x)) atTop
      (𝓝 ((Q : Measure ℝ).real (Set.Iic x)))) : Tendsto P atTop (𝓝 Q) := by
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)) ?_ ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨b', hxb, hbb⟩ := exists_between hb
    exact ⟨Set.Ioc a b', ⟨a, b', ha.trans hxb, rfl⟩,
      Filter.mem_of_superset (Ioo_mem_nhds ha hxb)
      Set.Ioo_subset_Ioc_self, fun _ ⟨hy, hy'⟩ => hsub ⟨hy, hy'.trans_lt hbb⟩⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    have he (M : ProbabilityMeasure ℝ) :
        (M : Measure ℝ).real (Set.Ioc a b) =
          (M : Measure ℝ).real (Set.Iic b) - (M : Measure ℝ).real (Set.Iic a) := by
      rw [← Set.Iic_sdiff_Iic]
      exact measureReal_sdiff (μ := (M : Measure ℝ))
        (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic (measure_ne_top _ _)
    apply NNReal.tendsto_coe.1
    change Tendsto (fun n => (P n : Measure ℝ).real (Set.Ioc a b)) atTop
      (𝓝 ((Q : Measure ℝ).real (Set.Ioc a b)))
    simpa only [he] using (h b).sub (h a)

private lemma integral_tendsto_of_cdf {S : ℕ → Measure ℝ} {Q : ProbabilityMeasure ℝ}
    (hprob : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (S n))
    (h : ∀ x, Tendsto (fun n => (S n).real (Set.Iic x)) atTop
      (𝓝 ((Q : Measure ℝ).real (Set.Iic x)))) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, f y ∂S n) atTop (𝓝 (∫ y, f y ∂(Q : Measure ℝ))) := by
  classical
  let P (n : ℕ) : ProbabilityMeasure ℝ :=
    if hn : IsProbabilityMeasure (S n) then ⟨S n, hn⟩ else Q
  have hP : ∀ᶠ n : ℕ in atTop, (P n : Measure ℝ) = S n :=
    hprob.mono fun _ hn => by simp [P, hn]
  have hweak : Tendsto P atTop (𝓝 Q) := by
    apply weak_of_cdf_tendsto
    intro x
    apply (h x).congr'
    filter_upwards [hP] with n hn
    rw [hn]
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak f).congr'
  filter_upwards [hP] with n hn
  rw [hn]

theorem main (hμ : HTheta μ θ) :
    ∃ L : ℝ → ℝ, IsSlowlyVarying L ∧
      IsNorming μ θ (fun n => L n * (n : ℝ) ^ (1 / min θ 2)) ∧
      -- (i)
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => condProb μ n fun t =>
          ε < |(maxDegree t : ℝ) / ((1 - offspringMean μ) * n) - 1|) atTop (𝓝 0)) ∧
      -- (ii), θ ≥ 2
      (2 ≤ θ → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => condProb μ n fun t =>
          ε < (secondMaxDegree t : ℝ) / (L n * (n : ℝ) ^ (1 / min θ 2))) atTop (𝓝 0)) ∧
      -- (ii), θ < 2
      (θ < 2 → (∀ u : ℝ, 0 < u → Tendsto (fun n => condProb μ n fun t =>
          (secondMaxDegree t : ℝ) / (L n * (n : ℝ) ^ (1 / min θ 2)) ≤ u) atTop
          (𝓝 (Real.exp (u ^ (-θ) / Real.Gamma (1 - θ))))) ∧
        Tendsto (fun n => condProb μ n fun t =>
          (secondMaxDegree t : ℝ) / (L n * (n : ℝ) ^ (1 / min θ 2)) ≤ 0) atTop (𝓝 0)) ∧
      -- (iii)
      ∃ X : Measure ℝ, IsProbabilityMeasure X ∧
        (∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂X = Real.exp (lam ^ min θ 2)) ∧
        ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => condExpect μ n fun t =>
          f (((maxDegree t : ℝ) - (1 - offspringMean μ) * n) / (L n * (n : ℝ) ^ (1 / min θ 2))))
          atTop (𝓝 (∫ y, f (-y) ∂X)) := by
  obtain ⟨L₀, h₀⟩ := Bridge.exists_isNongenericLaw hμ
  obtain ⟨L, hLmeas, hLslow, hLnonneg, hLpos, hLnorm⟩ := h₀.exists_slowlyVarying_norming
  let B : ℕ → ℝ := fun n => L n * (n : ℝ) ^ (1 / min θ 2)
  have hmean : ∫ k, (k : ℝ) ∂μ = 1 - (1 - offspringMean μ) := by
    rw [offspringMean]
    ring
  have hB₀ : IsStableAttracted (BGW.Probability.WordStatistics.incrementLaw μ) (min θ 2)
      (-(1 - offspringMean μ))
      (norming (BGW.Probability.WordStatistics.incrementLaw μ) (min θ 2)) :=
    h₀.isStableAttracted_norming hmean
  have hcanon : ∀ᶠ n : ℕ in atTop,
      norming (BGW.Probability.WordStatistics.incrementLaw μ) (min θ 2) n = B n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hLnorm n hn
  have hB : IsStableAttracted (BGW.Probability.WordStatistics.incrementLaw μ) (min θ 2)
      (-(1 - offspringMean μ)) B := by
    refine ⟨hB₀.alpha_mem, ?_, ?_⟩
    · obtain ⟨N, hN⟩ := hB₀.pos
      refine ⟨max N 1, fun n hn => ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      change 0 < L (n : ℝ) * (n : ℝ) ^ (1 / min θ 2)
      rw [← hLnorm n hn1]
      exact hN n hnN
    · obtain ⟨X, hX, hLap, hconv⟩ := hB₀.converges
      refine ⟨X, hX, hLap, fun f => ?_⟩
      apply (hconv f).congr'
      filter_upwards [hcanon] with n hn
      rw [hn]
  have hBnorm : IsNorming μ θ B :=
    (Bridge.isNorming_iff_isStableAttracted μ hμ B).2 hB
  refine ⟨L, ⟨hLmeas, hLnonneg, hLpos, hLslow⟩, hBnorm, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    simpa only [Bridge.condProb_eq, Bridge.maxDegree_eq] using
      nongeneric_maxDegree_div_tendsto h₀ hmean hε
  · intro hθ ε hε
    simpa only [Bridge.condProb_eq, Bridge.secondMaxDegree_eq] using
      nongeneric_secondMaxDegree_tendsto_zero h₀ hθ hB hε
  · intro hθ
    constructor
    · intro u hu
      have h := nongeneric_secondMaxDegree_frechet h₀ hθ hB u
      rw [stableMaxJumpCDF_of_pos hu] at h
      simpa only [Bridge.condProb_eq, Bridge.secondMaxDegree_eq] using h
    · have h := nongeneric_secondMaxDegree_frechet h₀ hθ hB 0
      rw [stableMaxJumpCDF_of_nonpos le_rfl] at h
      simpa only [Bridge.condProb_eq, Bridge.secondMaxDegree_eq] using h
  · refine ⟨(stableLaw (min θ 2) : Measure ℝ), inferInstance, ?_, ?_⟩
    · intro lam hlam
      exact integral_exp_neg_mul_stableLaw hB.alpha_mem hlam.le
    · intro f
      let Z (n : ℕ) (t : PlaneTree) : ℝ :=
        ((maxDegree t : ℝ) - (1 - offspringMean μ) * n) / B n
      let S (n : ℕ) : Measure ℝ := (sizeConditionedPlaneTreeLaw μ n).map (Z n)
      let Q : ProbabilityMeasure ℝ := (stableLaw (min θ 2)).map (fun y => -y)
      have hprob : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (S n) := by
        filter_upwards [eventually_sizeEvent_ne_zero h₀] with n hn
        let _ : IsProbabilityMeasure (bienaymeLaw μ)[|sizeEvent n] :=
          isProbabilityMeasure_cond_sizeEvent μ hn
        dsimp [S]
        rw [sizeConditionedPlaneTreeLaw_eq_map]
        infer_instance
      have hSreal (n : ℕ) (x : ℝ) : (S n).real (Set.Iic x) =
          (bienaymeLaw μ)[|sizeEvent n].real (finiteTreeEvent fun t : PlaneTree =>
            ((PlaneTree.maxDegree t : ℝ) - (1 - offspringMean μ) * n) / B n ≤ x) := by
        dsimp [S, Z]
        rw [sizeConditionedPlaneTreeLaw_eq_map,
          Measure.map_map (measurable_of_countable _) BGW.Looptrees.measurable_finiteTreeOrLeaf,
          map_measureReal_apply ((measurable_of_countable _).comp
            BGW.Looptrees.measurable_finiteTreeOrLeaf) measurableSet_Iic]
        apply congrArg ENNReal.toReal
        apply measure_congr
        filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_sizeEvent n)] with T hT
        obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
        simp only [Set.mem_preimage, Set.mem_Iic, Function.comp_apply, Bridge.maxDegree_eq,
          BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite,
          toLocallyFinite_mem_finiteTreeEvent_iff]
      have hcdf : ∀ x, Tendsto (fun n => (S n).real (Set.Iic x)) atTop
          (𝓝 ((Q : Measure ℝ).real (Set.Iic x))) := by
        intro x
        apply (nongeneric_maxDegree_centered_tendsto h₀ hB x).congr'
        filter_upwards [] with n
        exact (hSreal n x).symm
      have hInt := integral_tendsto_of_cdf hprob hcdf f
      have hQint : (∫ y, f y ∂(Q : Measure ℝ)) =
          ∫ y, f (-y) ∂(stableLaw (min θ 2) : Measure ℝ) := by
        exact integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable
      rw [hQint] at hInt
      apply hInt.congr'
      filter_upwards [] with n
      rw [Bridge.condExpect_eq_integral_of_bounded μ n (fun t => f (Z n t))
        ⟨‖f‖, fun t => f.norm_coe_le_norm _⟩]
      change (∫ y, f y ∂((sizeConditionedPlaneTreeLaw μ n).map (Z n))) = _
      exact integral_map (measurable_of_countable (Z n)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable

end NongenericBGWTrees.Proofs.Theorem1
