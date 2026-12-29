import ParabolicCurvature.CurvatureCompact

/-! # Upper curvature estimate from the vanishing boundary values of the inverse -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ} {c C : ℝ}

theorem Assumption31ii.compact_inverse_superlevel (h : Assumption31ii F)
    {r t : ℝ} (ht : 0 < t) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ gammaPlus n ∧
      ∀ x ∈ gammaPlus n, (∀ i, x i ≤ r) → t ≤ inverseCurvature F x → x ∈ K := by
  let S := {x ∈ gammaPlus n | (∀ i, x i ≤ r) ∧ t ≤ inverseCurvature F x}
  have hs : S ⊆ gammaPlus n := fun _ hx ↦ hx.1
  have hb : S ⊆ Set.Icc (fun _ ↦ 0) (fun _ ↦ r) :=
    fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le,hx.2.1⟩
  refine ⟨closure S,isCompact_Icc.closure_of_subset hb,?_,
    fun _ hx h₁ h₂ ↦ subset_closure ⟨hx,h₁,h₂⟩⟩
  intro x hx
  by_contra he
  have hf : x ∈ frontier (gammaPlus n) :=
    ⟨closure_mono hs hx,fun hi ↦ he (interior_subset hi)⟩
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply ht.not_ge
  apply ge_of_tendsto ((h.inverse_boundary x hf).mono_left (nhdsWithin_mono x hs))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hy.2.2

/-- After Lemma 5.2, all reciprocal curvatures lie in a bounded box.
The upper bound on F keeps them away from its coordinate faces. -/
theorem Assumption31ii.upper_curvature (h : Assumption31ii F) (hi : Assumption31i F)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ κ : Fin n → ℝ, (∀ i, c ≤ κ i) → F κ ≤ C → ∀ i, κ i ≤ B := by
  obtain ⟨K,hK,hΓ,hk⟩ := h.compact_inverse_superlevel (r:=c⁻¹) (inv_pos.mpr hC)
  obtain ⟨a,b,ha,_,hw⟩ := compact_positive_weights (w:=fun x i ↦ x i)
    hK (fun x hx ↦ hΓ hx) (fun x _ i ↦ (continuous_apply i).continuousAt)
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  intro κ hκ hF i
  have hp : κ ∈ gammaPlus n := fun j ↦ hc.trans_le (hκ j)
  have he : (fun j ↦ (κ j)⁻¹) ∈ K := by
    refine hk _ (gammaPlus_inv hp) (fun j ↦ (inv_le_inv₀ (hp j) hc).mpr (hκ j)) ?_
    simpa [inverseCurvature] using (inv_le_inv₀ hC (hi.positive _ hp)).mpr hF
  simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (hp i)) ha).mpr ((hw _ he i).1)

theorem Assumption31ii.compact_curvatures (h : Assumption31ii F) (hi : Assumption31i F)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ gammaPlus n ∧
      ∀ κ : Fin n → ℝ, (∀ i, c ≤ κ i) → F κ ≤ C → κ ∈ K := by
  obtain ⟨B,_,hB⟩ := h.upper_curvature hi hc hC
  exact ⟨Set.Icc (fun _ ↦ c) (fun _ ↦ B),isCompact_Icc,
    fun _ hx i ↦ hc.trans_le (hx.1 i),fun κ hκ hF ↦ ⟨hκ,hB κ hκ hF⟩⟩

end ParabolicCurvature
