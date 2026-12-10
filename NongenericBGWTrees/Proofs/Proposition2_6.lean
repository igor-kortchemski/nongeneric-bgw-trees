/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxCyclic
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxTransfer

/-! Helper lemmas for the proof of Proposition 2.6. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction Classical

namespace NongenericBGWTrees.Proofs.Proposition2_6

open BGW.LocallyFinite
open BGW.LocallyFinite.NongenericAttachedIndependence
open BGW.Probability.WordStatistics

private def residualIncrements (m : ℕ) (ds : List ℕ) : Fin m → ℤ :=
  fun j => ((ds.getD j 0 : ℕ) : ℤ) - 1

private theorem ofFn_residualIncrements (m : ℕ) (ds : List ℕ) (hds : ds.length = m) :
    List.ofFn (residualIncrements m ds) = ds.map (fun d : ℕ => (d : ℤ) - 1) := by
  apply List.ext_getElem (by simp [hds])
  intro j hj₁ hj₂
  rw [List.getElem_ofFn, List.getElem_map, residualIncrements,
    List.getD_eq_getElem _ 0 (by simpa using hj₂)]

private theorem ofFn_tildeXVec {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    List.ofFn (tildeXVec n t) = (alignedCounts t.degrees).map (fun d : ℕ => (d : ℤ) - 1) := by
  have htilde : tildeXVec n t = fun i : Fin (n - 1) =>
      ((t.degrees.getD
        ((BGW.LocallyFinite.firstMaxIndex t.degrees + ((i : ℕ) + 1)) % t.size) 0 : ℕ) : ℤ) - 1 := by
    funext i
    simp only [tildeXVec, tildeX, Bridge.firstMaxIndex_eq]
  rw [htilde]
  have hlen : (alignedCounts t.degrees).length = n - 1 := by
    rw [alignedCounts, List.length_tail, List.length_rotate, PlaneTree.length_degrees, ht]
  apply List.ext_getElem (by simp [hlen])
  intro j hj₁ hj₂
  rw [List.getElem_ofFn, List.getElem_map]
  have hj : j < n - 1 := by simpa using hj₁
  have hjs : j < t.size := by omega
  unfold alignedCounts
  rw [List.getElem_tail]
  have hjs1 : j + 1 < t.size := by omega
  have hjr : j + 1 <
      (t.degrees.rotate (BGW.LocallyFinite.firstMaxIndex t.degrees)).length := by
    simp [PlaneTree.length_degrees, hjs1]
  rw [List.getElem_rotate _ _ _ hjr]
  have hmod : (BGW.LocallyFinite.firstMaxIndex t.degrees + (j + 1)) % t.size <
      t.degrees.length := by
    rw [PlaneTree.length_degrees]
    exact Nat.mod_lt _ (PlaneTree.size_pos t)
  rw [List.getD_eq_getElem _ 0 hmod]
  simp only [PlaneTree.length_degrees, ht]
  rw [Nat.add_comm (j + 1)]

private theorem residualIncrements_tildeXVec {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    residualIncrements (n - 1) (alignedCounts t.degrees) = tildeXVec n t := by
  apply List.ofFn_injective
  rw [ofFn_residualIncrements _ _ (by
    rw [alignedCounts, List.length_tail, List.length_rotate, PlaneTree.length_degrees, ht]),
    ofFn_tildeXVec t ht]

private theorem residualIncrements_deleteMaxCounts {m : ℕ} (ω : Fin (m + 1) → ℕ) :
    residualIncrements m (deleteMaxCounts (List.ofFn ω)) = deletedIncrements (m + 1) ω := by
  apply List.ofFn_injective
  rw [ofFn_residualIncrements _ _ (by
      rw [length_deleteMaxCounts (by simp), List.length_ofFn, Nat.add_sub_cancel]),
    ofFn_deletedIncrements]
  rfl

private theorem abs_measureReal_sub_le_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] (A : Set Ω)
    (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'

/-- **Proposition 2.6.** Under `(H_θ)`, the cyclically aligned increments after the first maximum
are asymptotically independent in total variation. -/
theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Set (Fin (n - 1) → ℤ),
      |condProb μ n (fun t => tildeXVec n t ∈ A) -
        (Measure.pi fun _ : Fin (n - 1) => jumpLaw μ).real A| ≤ δ := by
  classical
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let T (n : ℕ) := (bienaymeLaw μ)[|sizeEvent n]
  let R (n : ℕ) := (bridgeCountsLaw μ n).map (deletedIncrements n)
  let I (n : ℕ) := Measure.pi fun _ : Fin (n - 1) => jumpLaw μ
  let U (n : ℕ) := BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t : PlaneTree => t.maximalVertices.card = 1)
  have htv : Tendsto (fun n => tvDist (R n) (I n)) atTop (𝓝 0) := by
    simpa only [R, I, jumpLaw, incrementLaw] using hL.tendsto_tvDist_deletedIncrements
  have hu : Tendsto (fun n => 1 - (T n).real (U n)) atTop (𝓝 0) := by
    simpa only [T, U, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree hL)
  have herr : Tendsto (fun n => (1 - (T n).real (U n)) + tvDist (R n) (I n))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hu.add htv
  filter_upwards [herr.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro A
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  let n := m + 1
  let Q := bridgeCountsLaw μ n
  let V : Set (Fin n → ℕ) := {ω | uniqueDegree (List.ofFn ω)}
  let D₀ := BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t : PlaneTree => tildeXVec n t ∈ A)
  let D := D₀ ∩ sizeEvent n
  let E : Set (Fin n → ℕ) := deletedIncrements n ⁻¹' A
  let _ : IsZeroOrProbabilityMeasure Q := by
    unfold Q bridgeCountsLaw
    infer_instance
  let _ : IsZeroOrProbabilityMeasure (R n) := by
    unfold R bridgeCountsLaw
    infer_instance
  let _ : IsProbabilityMeasure (I n) := by
    unfold I jumpLaw
    infer_instance
  have hU : MeasurableSet (U n) :=
    BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
  have hV : MeasurableSet V := (Set.to_countable V).measurableSet
  have huV : (T n).real (U n) = Q.real V := by
    have he : finiteDegreeEvent uniqueDegree = U n := by
      unfold finiteDegreeEvent U
      congr 1
      funext t
      exact propext (uniqueDegree_tree t)
    rw [← he]
    exact congrArg ENNReal.toReal
      (bridge_degree_permutation_event μ uniqueDegree
        (fun _ _ hp => uniqueDegree_perm hp)).symm
  have hD : (T n).real D₀ = (T n).real D := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ProbabilityTheory.ae_cond_mem (μ := bienaymeLaw μ)
      (measurableSet_sizeEvent n)] with X hX
    change (X ∈ D₀) = (X ∈ D₀ ∩ sizeEvent n)
    simp only [Set.mem_inter_iff, hX, and_true]
  have hR : (R n).real A = Q.real E := by
    rw [Measure.real, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable A).measurableSet]
    rfl
  have heq : (T n).real (D ∩ U n) = Q.real (E ∩ V) := by
    apply congrArg ENNReal.toReal
    have hset : D ∩ U n = finiteDegreeEvent (fun ds => ds.length = n ∧ uniqueDegree ds ∧
        residualIncrements m (alignedCounts ds) ∈ A) := by
      ext X
      constructor
      · rintro ⟨⟨⟨s, hsX, hsA⟩, hsize⟩, ⟨r, hr, hu⟩⟩
        subst X
        have hrs : r = s := PlaneTree.toLocallyFinite_injective hr
        subst r
        have hsn : s.size = n := (toLocallyFinite_mem_sizeEvent_iff s n).mp hsize
        refine ⟨s, rfl, ?_⟩
        change s.degrees.length = n ∧ uniqueDegree s.degrees ∧
          residualIncrements m (alignedCounts s.degrees) ∈ A
        rw [PlaneTree.length_degrees]
        refine ⟨hsn, (uniqueDegree_tree s).mpr hu, ?_⟩
        have hvec : residualIncrements m (alignedCounts s.degrees) = tildeXVec n s :=
          residualIncrements_tildeXVec s hsn
        rw [hvec]
        exact hsA
      · rintro ⟨s, rfl, hlen, hu, ha⟩
        have hsn : s.size = n := by simpa only [PlaneTree.length_degrees] using hlen
        have hvec : residualIncrements m (alignedCounts s.degrees) = tildeXVec n s :=
          residualIncrements_tildeXVec s hsn
        have ha' : tildeXVec n s ∈ A := by
          rwa [← hvec]
        exact ⟨⟨⟨s, rfl, ha'⟩, (toLocallyFinite_mem_sizeEvent_iff s n).mpr hsn⟩,
          ⟨s, rfl, (uniqueDegree_tree s).mp hu⟩⟩
    have hrot (ds : List ℕ) (i : ℕ) :
        ((ds.rotate i).length = n ∧ uniqueDegree (ds.rotate i) ∧
          residualIncrements m (alignedCounts (ds.rotate i)) ∈ A) ↔
        (ds.length = n ∧ uniqueDegree ds ∧ residualIncrements m (alignedCounts ds) ∈ A) := by
      have hue := uniqueDegree_perm (List.rotate_perm ds i)
      simp only [List.length_rotate]
      constructor
      · rintro ⟨hl, hus, ha⟩
        exact ⟨hl, hue.mp hus, alignedCounts_rotate (hue.mp hus) i ▸ ha⟩
      · rintro ⟨hl, hus, ha⟩
        exact ⟨hl, hue.mpr hus, (alignedCounts_rotate hus i).symm ▸ ha⟩
    rw [hset, ← bridge_degree_rotation_event μ _ hrot]
    change Q {ω | (List.ofFn ω).length = n ∧ uniqueDegree (List.ofFn ω) ∧
      residualIncrements m (alignedCounts (List.ofFn ω)) ∈ A} = Q (E ∩ V)
    simp only [List.length_ofFn, true_and]
    rw [bridge_alignedCounts_event μ (m := m)
      (fun ds => residualIncrements m ds ∈ A)]
    change Q {ω | uniqueDegree (List.ofFn ω) ∧
      residualIncrements m (deleteMaxCounts (List.ofFn ω)) ∈ A} = Q (E ∩ V)
    congr 1
    ext ω
    change (uniqueDegree (List.ofFn ω) ∧
      residualIncrements m (deleteMaxCounts (List.ofFn ω)) ∈ A) ↔
        (deletedIncrements n ω ∈ A ∧ uniqueDegree (List.ofFn ω))
    rw [show residualIncrements m (deleteMaxCounts (List.ofFn ω)) =
      deletedIncrements n ω from residualIncrements_deleteMaxCounts ω, and_comm]
  have hTR : |(T n).real D - (R n).real A| ≤ 1 - (T n).real (U n) := by
    rw [hR]
    exact abs_measureReal_sub_le (T n) Q hU hV heq huV
  have hRI : |(R n).real A - (I n).real A| ≤ tvDist (R n) (I n) :=
    abs_measureReal_sub_le_tvDist (R n) (I n) A (Set.to_countable A).measurableSet
  have hfinal : |(T n).real D - (I n).real A| ≤
      (1 - (T n).real (U n)) + tvDist (R n) (I n) := by
    calc
      |(T n).real D - (I n).real A| ≤
          |(T n).real D - (R n).real A| + |(R n).real A - (I n).real A| :=
        abs_sub_le _ _ _
      _ ≤ (1 - (T n).real (U n)) + tvDist (R n) (I n) := add_le_add hTR hRI
  rw [Bridge.condProb_eq]
  change |(T n).real D₀ - (I n).real A| ≤ δ
  rw [hD]
  exact hfinal.trans hn.le

end NongenericBGWTrees.Proofs.Proposition2_6
