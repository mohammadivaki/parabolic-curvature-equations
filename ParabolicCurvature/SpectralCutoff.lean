import ParabolicCurvature.SpectralCauchy
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! # Cutoffs near arbitrary sets with derivative bounds -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}

def mollify (s : Set E) (f : E → F) : E → F :=
  convolution (s.indicator (fun _ ↦ (1:ℝ))) f (ContinuousLinearMap.lsmul ℝ ℝ) Measure.addHaar

theorem mollify_eq (x : E) :
    mollify s f x = ∫ y, s.indicator (fun _ ↦ (1:ℝ)) (x-y) • f y ∂Measure.addHaar :=
  convolution_eq_swap _

theorem mollify_smooth (hs : MeasurableSet s) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (mollify s f) :=
  hc.contDiff_convolution_right _ ((locallyIntegrable_const _).indicator hs) hf

theorem mollify_bound (hs : MeasurableSet s) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (mollify s f) x‖ ≤
      ∫ y, ‖iteratedFDeriv ℝ k f y‖ ∂Measure.addHaar := by
  induction k generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,mollify_eq]
    refine norm_integral_le_of_norm_le (hf.continuous.integrable_of_hasCompactSupport hc).norm ?_
    filter_upwards with y
    by_cases h : x-y ∈ s <;> simp [h]
  | succ k ih =>
    have hd : fderiv ℝ (mollify s f) = mollify s (fderiv ℝ f) := by
      funext y
      exact (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        ((locallyIntegrable_const _).indicator hs) (hf.of_le (by simp)) y).fderiv
    simp_rw [← norm_iteratedFDeriv_fderiv,hd]
    exact ih (hf.fderiv_right (by simp)) (hc.fderiv ℝ)

def bump (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0:E) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def cutoff (s : Set E) (r : ℝ) (x : E) : ℝ :=
  mollify (thickening 1 ((fun y ↦ r⁻¹ • y) '' s)) ((bump E).normed Measure.addHaar) (r⁻¹ • x)

def bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (k : ℕ) : ℝ :=
  ∫ y, ‖iteratedFDeriv ℝ k ((bump E).normed Measure.addHaar) y‖ ∂Measure.addHaar

variable {r : ℝ} {x : E}

theorem cutoff_smooth (s : Set E) (r : ℝ) : ContDiff ℝ ∞ (cutoff s r) :=
  (mollify_smooth isOpen_thickening.measurableSet (bump E).contDiff_normed
    (bump E).hasCompactSupport_normed).comp (contDiff_const.smul contDiff_id)

theorem cutoff_bound (s : Set E) (hr : 0 < r) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (cutoff s r) x‖ ≤ (r⁻¹)^k * bound E k := by
  have hh : ContDiff ℝ ∞ (mollify (thickening 1 ((fun y ↦ r⁻¹ • y) '' s))
      ((bump E).normed Measure.addHaar)) :=
    mollify_smooth isOpen_thickening.measurableSet (bump E).contDiff_normed
      (bump E).hasCompactSupport_normed
  unfold cutoff
  rw [iteratedFDeriv_comp_const_smul _ (hh.of_le (by simp)),norm_smul,norm_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact mul_le_mul_of_nonneg_left (mollify_bound isOpen_thickening.measurableSet
    (bump E).contDiff_normed (bump E).hasCompactSupport_normed k _) (by positivity)

theorem cutoff_one (hx : x ∈ s) (r : ℝ) : cutoff s r x = 1 := by
  rw [cutoff,mollify_eq]
  refine Eq.trans ?_ ((bump E).integral_normed (μ:=Measure.addHaar))
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (bump E).normed Measure.addHaar y = 0
  · simp [hy]
  have h : ‖y‖ < 1 := by
    have hh : y ∈ Function.support ((bump E).normed Measure.addHaar) := hy
    rwa [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hh
  have hm : r⁻¹ • x - y ∈ thickening 1 ((fun z ↦ r⁻¹ • z) '' s) :=
    mem_thickening_iff.mpr ⟨_,⟨x,hx,rfl⟩,by simpa [dist_eq_norm] using h⟩
  rw [Set.indicator_of_mem hm,one_smul]

theorem cutoff_support (hr : 0 < r) (x : E) (s : Set E) :
    (cutoff s r =ᶠ[𝓝 x] fun _ ↦ 0) ∨ ∃ z ∈ s, dist x z < 3*r := by
  by_cases he : ∃ z ∈ s, dist x z < 3*r
  · exact Or.inr he
  left
  filter_upwards [ball_mem_nhds x hr] with u hu
  rw [cutoff,mollify_eq]
  convert integral_zero E ℝ (μ:=Measure.addHaar) using 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (bump E).normed Measure.addHaar y = 0
  · simp [hy]
  have h : ‖y‖ < 1 := by
    have hh : y ∈ Function.support ((bump E).normed Measure.addHaar) := hy
    rwa [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hh
  rw [Set.indicator_of_notMem,zero_smul]
  intro hm
  obtain ⟨_,⟨z,hz,rfl⟩,hd⟩ := mem_thickening_iff.mp hm
  have ha : dist (r⁻¹ • u) (r⁻¹ • z) < 2 := by
    have h₀ : dist (r⁻¹ • u) (r⁻¹ • u - y) < 1 := by simpa [dist_eq_norm] using h
    linarith [dist_triangle (r⁻¹ • u) (r⁻¹ • u - y) (r⁻¹ • z)]
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    ← dist_eq_norm,inv_mul_lt_iff₀ hr] at ha
  exact he ⟨z,hz,by linarith [dist_triangle x u z,mem_ball.mp hu,dist_comm u x]⟩

end ParabolicCurvature.Invariants
