module

public import ParabolicCurvature.Analysis.Compact
public import ParabolicCurvature.Analysis.Rotated
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Smooth convergence of spatial jets

The passage from iterated derivatives to the full spherical jet follows
the argument in ChristoffelMinkowski.RadiusLimit.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


section Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → E → V} {g : E → V} {x : E} (m : ℕ)
    (h : Tendsto (fun j => iteratedFDeriv ℝ (m + 1) (f j) x) atTop
      (𝓝 (iteratedFDeriv ℝ (m + 1) g x))) :
    Tendsto (fun j => iteratedFDeriv ℝ m (fderiv ℝ (f j)) x) atTop
      (𝓝 (iteratedFDeriv ℝ m (fderiv ℝ g) x)) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at h
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryRightEquiv' ℝ m E V).continuous.tendsto _).comp h

private lemma tendsto_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → E → V} {g : E → V} {x : E}
    (h : Tendsto (fun j => iteratedFDeriv ℝ 1 (f j) x) atTop
      (𝓝 (iteratedFDeriv ℝ 1 g x))) :
    Tendsto (fun j => fderiv ℝ (f j) x) atTop (𝓝 (fderiv ℝ g x)) := by
  have H := tendsto_derivatives (f := f) (g := g) (x := x) 0 h
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] V)).continuous.tendsto _).comp H

theorem smooth_limit_of_pointwise [FiniteDimensional ℝ E] {U : Set E} {C : ℕ → ℝ}
    {f : ℝ → E → ℝ} {g : E → ℝ}
    (ho : IsOpen U) (hu : sphere (0:E) 1 ⊆ U)
    (hs : ∀ t ∈ Ici 0, ContDiffOn ℝ ∞ (f t) U)
    (hb : ∀ m t, t ∈ Ici 0 → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (f t) w‖ ≤ C m)
    (hp : ∀ x ∈ U, Tendsto (fun t => f t x) atTop (𝓝 (g x))) :
    (∀ x ∈ sphere (0:E) 1, ContDiffAt ℝ ∞ g x) ∧
    ∀ m, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (f t))
      (iteratedFDeriv ℝ m g) atTop (sphere (0:E) 1) := by
  obtain ⟨K,hK,hS,hU⟩ := exists_compact_between (isCompact_sphere _ _) ho hu
  have hh (r : ℕ → ℝ) (hr : ∀ i, r i ∈ Ici 0) (ht : Tendsto r atTop atTop) :
      ∃ σ : ℕ → ℕ, ContDiffOn ℝ ∞ g (interior K) ∧
      ∀ m, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f (r (σ i))))
        (iteratedFDeriv ℝ m g) atTop (sphere (0:E) 1) := by
    obtain ⟨σ,v,hσ,hv,hlim⟩ := Compactness.smooth_subseq (f:=fun i => f (r i))
      ho hK hU (fun i => hs _ (hr i)) (fun l i => hb l _ (hr i))
    have he : EqOn g v (interior K) := by
      intro x hx
      have H := (hlim 0).tendsto_at hx
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at H
      have hxg : Tendsto (fun j => f (r (σ j)) x) atTop (𝓝 (v x)) := by
        simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
          ((continuousMultilinearCurryFin0 ℝ E ℝ).continuous.tendsto _).comp H
      exact tendsto_nhds_unique
        ((hp x (hU (interior_subset hx))).comp (ht.comp hσ.tendsto_atTop)) hxg
    refine ⟨σ,hv.congr he,fun m => ((hlim m).mono hS).congr_right ?_⟩
    intro x hx
    have e : g =ᶠ[𝓝 x] v := Filter.mem_of_superset (isOpen_interior.mem_nhds (hS hx))
      (fun _ hx => he hx)
    exact (e.iteratedFDeriv ℝ m).eq_of_nhds.symm
  obtain ⟨_,hg,_⟩ := hh Nat.cast (fun i => Nat.cast_nonneg _) tendsto_natCast_atTop_atTop
  refine ⟨fun _ hx => hg.contDiffAt (isOpen_interior.mem_nhds (hS hx)),?_⟩
  intro m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose r hr x hx hx' using fun i : ℕ => hn (i:ℝ)
  obtain ⟨σ,_,hσ⟩ := hh r (fun i => (Nat.cast_nonneg i).trans (hr i))
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (hσ m) ε hε).exists
  exact (hx' (σ i)).not_gt (hi _ (hx (σ i)))

end Limits

theorem data_tendsto {f : ℝ → Ambient n → ℝ} {g : Ambient n → ℝ} {x : Ambient n}
    (h : ∀ m, Tendsto (fun t => iteratedFDeriv ℝ m (f t) x) atTop
      (𝓝 (iteratedFDeriv ℝ m g x))) :
    Tendsto (fun t => data (f t) x) atTop (𝓝 (data g x)) := by
  have h₀ : Tendsto (fun t => f t x) atTop (𝓝 (g x)) := by
    have H := h 0
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at H
    simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ (Ambient n) ℝ).continuous.tendsto _).comp H
  have h₁ := tendsto_first (f:=f) (g:=g) (x:=x) (h 1)
  have h₂ := tendsto_derivatives (f:=f) (g:=g) (x:=x) 1 (h 2)
  have h₃ := tendsto_first (f:=fun t => fderiv ℝ (f t)) (g:=fderiv ℝ g) (x:=x) h₂
  have hj : Tendsto (fun t => jet (f t) x) atTop (𝓝 (jet g x)) :=
    h₀.prodMk_nhds (h₁.prodMk_nhds h₃)
  have hd : Tendsto (fun t => delta (f t) x) atTop (𝓝 (delta g x)) :=
    ((lift x).continuous.tendsto _).comp hj
  simp_rw [data_eq]
  exact tendsto_const_nhds.add hd

open MeasureTheory

theorem stationary {d : ℝ → ℝ} {b : ℝ} (hd : IntegrableOn d (Ioi 0))
    (hu : Tendsto d atTop (𝓝 b)) : b = 0 := by
  have hi : IntegrableAtFilter d atTop := ⟨Ioi 0,Ioi_mem_atTop _,hd⟩
  apply hi.eq_zero_of_tendsto _ hu
  intro s hs
  obtain ⟨a,ha⟩ := mem_atTop_sets.mp hs
  rw [← top_le_iff,← Real.volume_Ici (a:=a)]
  exact measure_mono ha

end ParabolicCurvature.Analysis
