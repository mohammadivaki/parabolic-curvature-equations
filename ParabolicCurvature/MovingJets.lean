import ParabolicCurvature.ParabolicConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The limit of the support jet in a varying normal direction -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open LabelFlow Continuation

variable {n : ℕ} {u : ℝ → Ambient n → ℝ} {x : Directions n}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 350000

open ChristoffelMinkowski.Short

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Ray

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → E → V} {g : E → V} {x : E} {z : ℝ → E} {l : Filter ℝ} (m : ℕ)
    (h : Tendsto (fun j => iteratedFDeriv ℝ (m + 1) (f j) (z j)) l
      (𝓝 (iteratedFDeriv ℝ (m + 1) g x))) :
    Tendsto (fun j => iteratedFDeriv ℝ m (fderiv ℝ (f j)) (z j)) l
      (𝓝 (iteratedFDeriv ℝ m (fderiv ℝ g) x)) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at h
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryRightEquiv' ℝ m E V).continuous.tendsto _).comp h

private lemma tendsto_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → E → V} {g : E → V} {x : E} {z : ℝ → E} {l : Filter ℝ}
    (h : Tendsto (fun j => iteratedFDeriv ℝ 1 (f j) (z j)) l
      (𝓝 (iteratedFDeriv ℝ 1 g x))) :
    Tendsto (fun j => fderiv ℝ (f j) (z j)) l (𝓝 (fderiv ℝ g x)) := by
  have H := tendsto_derivatives (f := f) (g := g) (x := x) (z:=z) 0 h
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] V)).continuous.tendsto _).comp H

end

theorem moving_derivatives {g : Ambient n → ℝ} (hg : Newton.Smooth g) (hc : Converges u g)
    {l : Filter ℝ} (hl : l ≤ atTop) {z : ℝ → Directions n} (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun t => jet (u t) (z t).val) l (𝓝 (jet g x.val)) := by
  let v : ℝ → Ambient n := fun t => (z t).val
  have hv : Tendsto v l (𝓝 x.val) := (continuous_subtypeVal.tendsto x).comp hz
  have h (m : ℕ) : Tendsto (fun t => iteratedFDeriv ℝ m (u t) (v t)) l
      (𝓝 (iteratedFDeriv ℝ m g x.val)) := by
    have hu : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (u t))
        (iteratedFDeriv ℝ m g) l (sphere 0 1) := fun _ h => ((hc m) _ h).filter_mono hl
    exact hu.tendsto_comp ((hg x).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
      (tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun t => (z t).prop⟩)
  have h₀ : Tendsto (fun t => u t (v t)) l (𝓝 (g x.val)) := by
    have H := h 0
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at H
    simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ (Ambient n) ℝ).continuous.tendsto _).comp H
  have h₁ := tendsto_first (f:=u) (g:=g) (x:=x.val) (z:=v) (h 1)
  have h₂ := tendsto_derivatives (f:=u) (g:=g) (x:=x.val) (z:=v) 1 (h 2)
  have h₃ := tendsto_first (f:=fun t => fderiv ℝ (u t)) (g:=fderiv ℝ g) (x:=x.val) (z:=v) h₂
  have hj : Tendsto (fun t => jet (u t) (v t)) l (𝓝 (jet g x.val)) :=
    h₀.prodMk_nhds (h₁.prodMk_nhds h₃)
  exact hj

theorem moving_apply {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℝ} {M : ℝ → E →L[ℝ] V} {A : E →L[ℝ] V}
    {d : ℝ → E} {b : E} (hv : Tendsto M l (𝓝 A)) (hj : Tendsto d l (𝓝 b)) :
    Tendsto (fun t => M t (d t)) l (𝓝 (A b)) := by
  have ha : Continuous (fun p : (E →L[ℝ] V) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (ha.tendsto (A,b)).comp (hv.prodMk_nhds hj)

theorem moving_jet {g : Ambient n → ℝ} (hg : Newton.Smooth g) (hc : Converges u g)
    {l : Filter ℝ} (hl : l ≤ atTop) {z : ℝ → Directions n} (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun t => data (u t) (z t).val) l (𝓝 (data g x.val)) := by
  let v : ℝ → Ambient n := fun t => (z t).val
  have hv : Tendsto v l (𝓝 x.val) := (continuous_subtypeVal.tendsto x).comp hz
  have hj := moving_derivatives hg hc hl hz
  have hd : Tendsto (fun t => delta (u t) (v t)) l (𝓝 (delta g x.val)) :=
    moving_apply (((lift_cd n).continuous.tendsto x.val).comp hv) hj
  simp_rw [data_eq]
  have hb : Continuous (fun w : Ambient n => (((w,0,0),0) : Point n)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hc' : Tendsto (fun t => (((v t,0,0),0) : Point n)) l (𝓝 ((x.val,0,0),0)) :=
    (hb.tendsto x.val).comp hv
  exact hc'.add hd

end Ray
end ParabolicCurvature.Analysis
