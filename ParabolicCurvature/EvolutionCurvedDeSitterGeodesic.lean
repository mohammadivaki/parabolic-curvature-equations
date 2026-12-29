import ParabolicCurvature.EvolutionCurvedDeSitterCompact
import ParabolicCurvature.EvolutionCurvedSphere

/-! # The spatial Hessian in de Sitter space

For the trace estimate one tests (3.1) only in unit spacelike directions.
The second derivative is taken along a spacelike geodesic. -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace DeSitterMotion

open Real
open HyperbolicMotion (project project_eq project_smul project_smooth)
variable {f : SphericalDatum n} {v x : Ambient (n+1)} {r : ℝ}

def geodesic (x v : Ambient (n+1)) (t : ℝ) := cos t • x + sin t • v

theorem geodesic_unit (hx : quad (-1) x x = 1) (hv : quad (-1) v v = 1)
    (ho : quad (-1) v x = 0) (t : ℝ) :
    quad (-1) (geodesic x v t) (geodesic x v t) = 1 := by
  simp only [quad,geodesic,axial,inner_add_left,inner_add_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm x v] at *
  linear_combination cos t ^ 2 * hx + sin t ^ 2 * hv +
    2 * cos t * sin t * ho + cos_sq_add_sin_sq t

def prescribed (f : SphericalDatum n) (p : Args (Ambient (n+1))) :=
  -(f (p.1,project 1 p.2.1,project (-1) p.2.2))⁻¹

theorem prescribed_eq (s : ℝ) (hx : quad (-1) x x = 1) (hv : quad (-1) v v = -1) :
    prescribed f (s,x,v) = -(f (s,x,v))⁻¹ := by
  have he : 1 * quad (-1) x x = 1 := by rw [hx,one_mul]
  have hu : -1 * quad (-1) v v = 1 := by rw [hv]; norm_num
  simp only [prescribed,project_eq he,project_eq hu]

theorem geodesic_hessian {g : Ambient (n+1) → ℝ} (hg : ContDiffAt ℝ ∞ g x)
    (hz : fderiv ℝ g x x = 0) (v : Ambient (n+1)) :
    deriv (deriv (fun t => g (geodesic x v t))) 0 = fderiv ℝ (fderiv ℝ g) x v v := by
  let c := geodesic x v
  let d (t : ℝ) := -sin t • x + cos t • v
  have hc (t : ℝ) : HasDerivAt c (d t) t :=
    ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const v)
  have hc₀ : c 0 = x := by simp [c,geodesic]
  have hd₀ : d 0 = v := by simp [d]
  have hd : HasDerivAt d (-x) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.smul_const x).add
      ((Real.hasDerivAt_cos 0).smul_const v))
  have he : deriv (g ∘ c) =ᶠ[𝓝 0] fun t => fderiv ℝ g (c t) (d t) := by
    have ht : Tendsto c (𝓝 0) (𝓝 x) := hc₀ ▸ (hc 0).continuousAt
    filter_upwards [ht.eventually (nearby hg)] with t h
    exact (h.hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  have hD : DifferentiableAt ℝ (fderiv ℝ g) (c 0) := by
    rw [hc₀]
    exact diff (hg.fderiv_right (m:=∞) (by simp))
  change deriv (deriv (g ∘ c)) 0 = _
  rw [he.deriv_eq]
  have hh := ((hD.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).clm_apply hd).deriv
  simpa only [Function.comp_apply,hc₀,hd₀,map_neg,hz,neg_zero,zero_add,add_zero] using hh


theorem slice_weingarten (r : ℝ) (u v : Ambient n) :
    fderiv ℝ (HyperbolicMotion.point r) u v =
      (tanh r) • fderiv ℝ (HyperbolicMotion.normal r) u v := by
  have hh := (((equator n).toContinuousLinearMap.hasFDerivAt (x:=u)).fun_const_smul
    (sinh r)).add_const (cosh r • (pole n).val)
  have he := (((equator n).toContinuousLinearMap.hasFDerivAt (x:=u)).fun_const_smul
    (cosh r)).add_const (sinh r • (pole n).val)
  have h₁ : fderiv ℝ (HyperbolicMotion.point r) u v = sinh r • equator n v :=
    congrArg (fun L : Ambient n →L[ℝ] Ambient (n+1) => L v) hh.fderiv
  have h₂ : fderiv ℝ (HyperbolicMotion.normal r) u v = cosh r • equator n v :=
    congrArg (fun L : Ambient n →L[ℝ] Ambient (n+1) => L v) he.fderiv
  rw [h₁,h₂,tanh_eq_sinh_div_cosh,smul_smul,div_mul_cancel₀ _ (cosh_pos r).ne']

end DeSitterMotion

end ParabolicCurvature.Evolution
