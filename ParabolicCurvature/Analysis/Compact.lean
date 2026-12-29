module

public import ChristoffelMinkowski.Compactness
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Limits of spatial jets from uniform bounds and pointwise convergence

The continuity argument follows RadiiFlow.EndpointJets.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology ChristoffelMinkowski
open scoped ContDiff

namespace ParabolicCurvature.Analysis

theorem continuous_jets {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E → V → ℝ} {K : Set E} {U : Set V} {M : ℕ → ℝ}
    (hu : IsOpen U)
    (hp : ∀ w ∈ U, ContinuousOn (fun y => f y w) K)
    (hd : ∀ y ∈ K, ContDiffOn ℝ ∞ (f y) U)
    (hb : ∀ m y, y ∈ K → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (f y) w‖ ≤ M m)
    (m : ℕ) :
    ContinuousOn (fun p : E × V => iteratedFDeriv ℝ m (f p.1) p.2)
      (K ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro p
  obtain ⟨A,ha,hsa,hau⟩ := exists_compact_between (isCompact_singleton (x := p.val.2)) hu
    (singleton_subset_iff.mpr p.prop.2)
  have hi := isOpen_interior.mem_nhds (singleton_subset_iff.mp hsa)
  apply tendsto_of_subseq_tendsto
  intro r hr
  let y (j : ℕ) := (r j).val.1
  let w (j : ℕ) := (r j).val.2
  have hy : Tendsto y atTop (𝓝[K] p.val.1) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hr,
      Eventually.of_forall fun j => (r j).prop.1⟩
  have hw' : Tendsto w atTop (𝓝 p.val.2) :=
    (continuous_snd.comp continuous_subtypeVal).continuousAt.tendsto.comp hr
  have hw : Tendsto w atTop (𝓝[interior A] p.val.2) := tendsto_nhdsWithin_iff.mpr
    ⟨hw',hw'.eventually hi⟩
  obtain ⟨σ, g, hσ, hg, hlim⟩ := Compactness.smooth_subseq (f := fun j => f (y j))
    hu ha hau (fun j => hd _ (r j).prop.1) (fun l j => hb l _ (r j).prop.1)
  have he : g =ᶠ[𝓝 p.val.2] f p.val.1 := by
    filter_upwards [hi] with x hx
    have H := (hlim 0).tendsto_at hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
    have hxg : Tendsto (fun j => f (y (σ j)) x) atTop (𝓝 (g x)) := by
      simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp H
    exact tendsto_nhds_unique hxg
      (((hp x (hau (interior_subset hx))) _ p.prop.1).tendsto.comp (hy.comp hσ.tendsto_atTop))
  have hc := (hg.contDiffAt (hi)).continuousAt_iteratedFDeriv
    (k := m) (by simp)
  have ht := (hlim m).tendsto_comp hc.continuousWithinAt (hw.comp hσ.tendsto_atTop)
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds] at ht
  exact ⟨σ, ht⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : ℝ → V → ℝ} {D : Set ℝ} {K U : Set V} {M : ℕ → ℝ}

theorem continuous_at_end (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hp : ∀ w ∈ U, Continuous (fun t => f t w))
    (hd : ∀ y ∈ D, ContDiffOn ℝ ∞ (f y) U)
    (hb : ∀ m y, y ∈ D → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (f y) w‖ ≤ M m) :
    (∀ y ∈ closure D, ContDiffOn ℝ ∞ (f y) (interior K)) ∧
    ∀ m : ℕ, ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ m (f p.1) p.2)
      (closure D ×ˢ interior K) := by
  have he (y) (hy : y ∈ closure D) : ContDiffOn ℝ ∞ (f y) (interior K) ∧
      ∀ m w, w ∈ interior K → ‖iteratedFDeriv ℝ m (f y) w‖ ≤ M m := by
    obtain ⟨r,hr,h⟩ := mem_closure_iff_seq_limit.mp hy
    obtain ⟨σ,g,hσ,hg,hlim⟩ := Compactness.smooth_subseq (f:=fun i => f (r i))
      hu hk hku (fun i => hd _ (hr i)) (fun l i => hb l _ (hr i))
    have hh : EqOn (f y) g (interior K) := by
      intro x hx
      have H := (hlim 0).tendsto_at hx
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at H
      have hxg : Tendsto (fun j => f (r (σ j)) x) atTop (𝓝 (g x)) := by
        simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
          ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp H
      exact tendsto_nhds_unique
        (((hp x (hku (interior_subset hx))).tendsto y).comp (h.comp hσ.tendsto_atTop)) hxg
    refine ⟨hg.congr hh,fun m w hw => ?_⟩
    have e : f y =ᶠ[𝓝 w] g := Filter.mem_of_superset (isOpen_interior.mem_nhds hw)
      (fun _ hx => hh hx)
    rw [(e.iteratedFDeriv ℝ m).eq_of_nhds]
    exact le_of_tendsto ((hlim m).tendsto_at hw).norm (Eventually.of_forall fun i =>
      hb m _ (hr _) _ (hku (interior_subset hw)))
  exact ⟨fun y hy => (he y hy).1,continuous_jets isOpen_interior
    (fun x hx => (hp x (hku (interior_subset hx))).continuousOn)
    (fun y hy => (he y hy).1) (fun m y hy => (he y hy).2 m)⟩

end ParabolicCurvature.Analysis
