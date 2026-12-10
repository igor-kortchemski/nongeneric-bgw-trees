/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW

/-! Helper lemmas for the càdlàg property of the path of Theorem 3 (`isCadlag_attachedPathFun`). -/

@[expose] public section

open Filter Set Topology
open scoped Topology

namespace NongenericBGWTrees.Proofs.AttachedPath

private theorem tendsto_natFloor_right (x : ℝ) :
    Tendsto (fun y : ℝ => ⌊y⌋₊) (𝓝[≥] x) (pure ⌊x⌋₊) := by
  rw [← Int.floor_toNat]
  exact (tendsto_pure_pure (fun z : ℤ => z.toNat) _).comp
    (tendsto_floor_right_pure_floor x)

private theorem isCadlag_realStep (n : ℕ) (g : ℕ → ℝ) (hn : 0 < n) :
    IsCadlag (fun t : ℝ => g ⌊(n : ℝ) * t⌋₊) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro x
    have hx : Tendsto (fun y : ℝ => (n : ℝ) * y) (𝓝[>] x)
        (𝓝[≥] ((n : ℝ) * x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change (n : ℝ) * x ≤ (n : ℝ) * y
        exact mul_le_mul_of_nonneg_left hy.le hn'.le
    have h := (tendsto_natFloor_right ((n : ℝ) * x)).comp hx
    exact (tendsto_pure_nhds g _).comp h
  · intro x
    have hx : Tendsto (fun y : ℝ => (n : ℝ) * y) (𝓝[<] x)
        (𝓝[<] ((n : ℝ) * x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change (n : ℝ) * y < (n : ℝ) * x
        exact mul_lt_mul_of_pos_left hy hn'
    have hf := (tendsto_floor_left_pure_ceil_sub_one ((n : ℝ) * x)).comp hx
    have hf' := (tendsto_pure_pure (fun z : ℤ => g z.toNat) _).comp hf
    exact ⟨g (⌈(n : ℝ) * x⌉ - 1).toNat, hf'.mono_right (pure_le_nhds _)⟩

/-- `s ↦ g ⌊n s⌋` is càdlàg on `[0,1]`. -/
theorem isCadlag_step (n : ℕ) (g : ℕ → ℝ) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) 1 => g ⌊(n : ℝ) * s⌋₊) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_mul, Nat.floor_zero]
    exact (IsCadlag.const : IsCadlag (fun _ : Set.Icc (0 : ℝ) 1 => g 0))
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    constructor
    · intro x
      have h := (isCadlag_realStep n g hpos).isRightContinuous (x : ℝ)
      have hc : Tendsto (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ))
          (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact continuous_subtype_val.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact hy
      change Tendsto ((fun t : ℝ => g ⌊(n : ℝ) * t⌋₊) ∘
        (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ))) (𝓝[>] x)
        (𝓝 (g ⌊(n : ℝ) * (x : ℝ)⌋₊))
      exact Filter.Tendsto.comp h hc
    · intro x
      obtain ⟨l, hl⟩ := (isCadlag_realStep n g hpos).tendsto_nhdsLT (x : ℝ)
      refine ⟨l, hl.comp ?_⟩
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_subtype_val.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy

/-- `s ↦ (g ⌊D s⌋ − a s) / c` is càdlàg on `[0,1]`. -/
theorem isCadlag_step_sub_linear (D : ℕ) (g : ℕ → ℝ) (a c : ℝ) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) 1 => (g ⌊(D : ℝ) * s⌋₊ - a * s) / c) := by
  have hlin : IsCadlag (fun s : Set.Icc (0 : ℝ) 1 => a * (s : ℝ)) :=
    (continuous_const.mul continuous_subtype_val).isCadlag
  have h := ((isCadlag_step D g).sub hlin).continuous_comp (continuous_id.div_const c)
  change IsCadlag ((fun x : ℝ => x / c) ∘
    ((fun s : Set.Icc (0 : ℝ) 1 => g ⌊(D : ℝ) * s⌋₊) - fun s : Set.Icc (0 : ℝ) 1 => a * (s : ℝ)))
  exact h

/-- `s ↦ −γ s + (if r ≤ s then γ else 0)` is càdlàg on `[0,1]`. -/
theorem isCadlag_oneJump (γ r : ℝ) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) 1 => -γ * s + if r ≤ s then γ else 0) := by
  have hreal : IsCadlag (fun t : ℝ => -γ * t + if r ≤ t then γ else 0) := by
    constructor
    · intro x
      have hval : ∀ᶠ y in 𝓝[>] x, (if r ≤ y then γ else 0) =
          (if r ≤ x then γ else 0) := by
        by_cases hx : r ≤ x
        · filter_upwards [self_mem_nhdsWithin] with y hy
          simp [hx, hx.trans (show x < y from hy).le]
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hx))]
            with y hy
          simp [hx, not_le.mpr (show y < r from hy)]
      exact ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).add (tendsto_const_nhds.congr' (hval.mono fun _ h => h.symm))
    · intro x
      refine ⟨-γ * x + if r < x then γ else 0, ?_⟩
      have hval : ∀ᶠ y in 𝓝[<] x, (if r ≤ y then γ else 0) =
          (if r < x then γ else 0) := by
        by_cases hx : r < x
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy
          simp [hx, (show r < y from hy).le]
        · filter_upwards [self_mem_nhdsWithin] with y hy
          simp [hx, not_le.mpr ((show y < x from hy).trans_le (le_of_not_gt hx))]
      exact ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).add (tendsto_const_nhds.congr' (hval.mono fun _ h => h.symm))
  constructor
  · intro x
    have h := hreal.isRightContinuous (x : ℝ)
    have hc : Tendsto (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ))
        (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_subtype_val.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy
    change Tendsto ((fun t : ℝ => -γ * t + if r ≤ t then γ else 0) ∘
      (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ))) (𝓝[>] x)
      (𝓝 (-γ * (x : ℝ) + if r ≤ (x : ℝ) then γ else 0))
    exact Filter.Tendsto.comp h hc
  · intro x
    obtain ⟨l, hl⟩ := hreal.tendsto_nhdsLT (x : ℝ)
    refine ⟨l, ?_⟩
    apply hl.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_subtype_val.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy

/-- `s ↦ γ (1 − s)` is càdlàg on `[0,1]`. -/
theorem isCadlag_linear (γ : ℝ) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) 1 => γ * (1 - s)) :=
  (continuous_const.mul (continuous_const.sub continuous_subtype_val)).isCadlag

end NongenericBGWTrees.Proofs.AttachedPath
