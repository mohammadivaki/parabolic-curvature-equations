module

public import ParabolicCurvature.ParabolicFlow
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The speed satisfies the linearized parabolic equation -/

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

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

theorem derivative_of_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : ℝ → Ambient n → F}
    (hf : Mixed 0 T (offZero n) f) (hg : Mixed 0 T (offZero n) g)
    (he : ∀ t ∈ Icc 0 T, ∀ x ∈ offZero n, HasDerivWithinAt
      (fun r => f r x) (g t x) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Ambient n} (hx : x ∈ offZero n) :
    HasDerivAt (fun r => fderiv ℝ (f r) x) (fderiv ℝ (g t) x) t := by
  let L := (continuousMultilinearCurryRightEquiv' ℝ 0 (Ambient n) F).toContinuousLinearEquiv.toContinuousLinearMap
  let M := (continuousMultilinearCurryFin0 ℝ (Ambient n) (Ambient n →L[ℝ] F)).toContinuousLinearEquiv.toContinuousLinearMap
  have heq (v : Ambient n → F) : M (L (iteratedFDeriv ℝ 1 v x)) = fderiv ℝ v x := by
    change continuousMultilinearCurryFin0 ℝ (Ambient n) (Ambient n →L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ 0 (Ambient n) F (iteratedFDeriv ℝ (0+1) v x)) = _
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply,iteratedFDeriv_zero_eq_comp]
  have h := M.hasFDerivAt.comp_hasDerivAt t (L.hasFDerivAt.comp_hasDerivAt t
    (hf.time_jet hg he ht hx 1))
  simpa only [Function.comp_def,heq] using! h

def radialSpeed (G : Point n → ℝ) (u : ℝ → Ambient n → ℝ) (t : ℝ) (x : Ambient n) :=
  G (data (u t) (unit x))

namespace Flow
variable (H : Flow G Ω (Icc 0 T) u)
include H

theorem derivative_radial (t : ℝ) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
    HasDerivWithinAt (fun r => u r x) (radialSpeed G u t x) (Icc 0 T) t := by
  have hu : unit x = (directionOf x).val := by simp [directionOf,show x ≠ 0 from hx]
  rw [radialSpeed,hu]
  exact ((H.eqn t ht (directionOf x)).2).congr
    (fun r hr => H.radial r hr x) (H.radial t ht x)

theorem speed_eqn (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Directions n) :
    HasDerivAt (fun r => radialSpeed G u r x.val)
      (rate G (u t) x.val (delta (radialSpeed G u t) x.val)) t := by
  let V := radialSpeed G u
  have hv : Mixed 0 T (offZero n) V :=
    mixed_speed H.base ho hg (fun t ht x => (H.eqn t ht x).1)
  have he := H.derivative_radial
  have he' (r) (hr : r ∈ Icc 0 T) (y) (hy : y ∈ offZero n) :
      HasDerivWithinAt (fun t => fderiv ℝ (u t) y) (fderiv ℝ (V r) y) (Icc 0 T) r := by
    have hh := H.base.derivative.continuous_time hy
    have hc := hv.derivative.continuous_time hy
    have hd (q) (hq : q ∈ Ioo 0 T) :=
      derivative_of_spatial H.base hv he hq hy
    rcases hr.1.eq_or_lt with h0|hl
    · subst r
      have hlim : Tendsto (fun s => deriv (fun t => fderiv ℝ (u t) y) s) (𝓝[>] 0)
          (𝓝 (fderiv ℝ (V 0) y)) := by
        apply ((hc 0 hr).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (ht.1.trans ht.2)))).congr'
        filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with s hs
        exact (hd s hs).deriv.symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
        ((hh 0 hr).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT (ht.1.trans ht.2)) hlim).mono
          Icc_subset_Ici_self
    rcases hr.2.eq_or_lt with hT|hl'
    · subst r
      have hlim : Tendsto (fun s => deriv (fun t => fderiv ℝ (u t) y) s) (𝓝[<] T)
          (𝓝 (fderiv ℝ (V T) y)) := by
        apply ((hc T hr).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (ht.1.trans ht.2)))).congr'
        filter_upwards [Ioo_mem_nhdsLT (ht.1.trans ht.2)] with s hs
        exact (hd s hs).deriv.symm
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
        ((hh T hr).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT (ht.1.trans ht.2)) hlim).mono
          Icc_subset_Iic_self
    exact (hd r ⟨hl,hl'⟩).hasDerivWithinAt
  have h₀ := (he t (Ioo_subset_Icc_self ht) x.val (offZero_dir x)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have h₁ := derivative_of_spatial H.base hv he ht (offZero_dir x)
  have h₂ := derivative_of_spatial H.base.derivative hv.derivative he' ht (offZero_dir x)
  have hj : HasDerivAt (fun r => jet (u r) x.val) (jet (V t) x.val) t :=
    h₀.prodMk (h₁.prodMk h₂)
  have hh : HasDerivAt (fun r => data (u r) x.val) (delta (V t) x.val) t := by
    simp_rw [data_eq]
    exact ((lift x.val).hasFDerivAt.comp_hasDerivAt t hj).const_add _
  have hc := (hg.contDiffAt (ho.mem_nhds (H.eqn t (Ioo_subset_Icc_self ht) x).1)).differentiableAt
    (by simp)
  simp_rw [radialSpeed,show unit x.val = x.val by simp [unit]]
  exact hc.hasFDerivAt.comp_hasDerivAt t hh

end Flow

end ParabolicCurvature.Analysis
