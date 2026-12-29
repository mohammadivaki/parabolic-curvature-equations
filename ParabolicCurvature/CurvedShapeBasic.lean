import ParabolicCurvature.CurvedQuadrics
import ParabolicCurvature.DeSitterGraph

/-! # The polar metric and spherical Hessian of a radial graph -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

/-- The radial coordinates of a quadric and its ambient signature. -/
structure Quadric (Z : Geometry n m a b) where
  β : ℝ → ℝ
  μ : ℝ
  chart : Z.chart = surface Z.θ β
  metric : Z.metric = quad μ
  smooth : ContDiff ℝ ∞ Z.θ
  smoothβ : ContDiff ℝ ∞ β
  speed : ∀ r, deriv Z.θ r ^ 2 + μ * deriv β r ^ 2 = m.σ
  tangent : ∀ r, Z.θ r * deriv Z.θ r + μ * β r * deriv β r = 0

def spherical_quadric (ha : 0 < a) (hb : b < π / 2) : Quadric (spherical n ha hb) where
  β := cos
  μ := 1
  chart := rfl
  metric := rfl
  smooth := contDiff_sin
  smoothβ := contDiff_cos
  speed r := by
    change deriv sin r ^ 2 + 1 * deriv cos r ^ 2 = 1
    simp [Real.deriv_sin, Real.deriv_cos]
  tangent r := by
    change sin r * deriv sin r + 1 * cos r * deriv cos r = 0
    rw [Real.deriv_sin, Real.deriv_cos]
    ring

def hyperbolic_quadric (ha : 0 < a) (b : ℝ) : Quadric (hyperbolic n ha b) where
  β := cosh
  μ := -1
  chart := rfl
  metric := rfl
  smooth := contDiff_sinh
  smoothβ := contDiff_cosh
  speed r := by
    change deriv sinh r ^ 2 + -1 * deriv cosh r ^ 2 = 1
    rw [Real.deriv_sinh, Real.deriv_cosh, neg_one_mul, ← sub_eq_add_neg, cosh_sq_sub_sinh_sq]
  tangent r := by
    change sinh r * deriv sinh r + -1 * cosh r * deriv cosh r = 0
    rw [Real.deriv_sinh, Real.deriv_cosh]
    ring

def lorentzian_quadric (hm : m.σ = -1) (a b : ℝ) : Quadric (lorentzian n m hm a b) where
  β := sinh
  μ := -1
  chart := rfl
  metric := rfl
  smooth := contDiff_cosh
  smoothβ := contDiff_sinh
  speed r := by
    change deriv cosh r ^ 2 + -1 * deriv sinh r ^ 2 = m.σ
    rw [Real.deriv_sinh, Real.deriv_cosh, hm]
    linarith only [cosh_sq_sub_sinh_sq r]
  tangent r := by
    change cosh r * deriv cosh r + -1 * sinh r * deriv sinh r = 0
    rw [Real.deriv_sinh, Real.deriv_cosh]
    ring

theorem smooth_radial_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (hf.of_le (show ∞ + 1 ≤ ∞ from by simp)).deriv'

theorem Quadric.acceleration (Q : Quadric Z) (r : ℝ) :
    deriv (deriv Z.θ) r * deriv Z.θ r +
    Q.μ * deriv (deriv Q.β) r * deriv Q.β r = 0 := by
  have ha := ((smooth_radial_deriv Q.smooth).differentiable (by simp) r).hasDerivAt
  have hb := ((smooth_radial_deriv Q.smoothβ).differentiable (by simp) r).hasDerivAt
  have he := ((ha.fun_mul ha).add ((hb.fun_mul hb).const_mul Q.μ)).unique
    ((hasDerivAt_const r m.σ).congr_of_eventuallyEq
      (Eventually.of_forall (fun t => by simpa [sq] using Q.speed t)))
  linarith only [he]

namespace Geometry.At

theorem first_form (A : Z.At s x) (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    Z.metric (fderiv ℝ (Z.graph s) x.val h) (fderiv ℝ (Z.graph s) x.val k) =
      m.σ * ⟪grad s x.val,h⟫ * ⟪grad s x.val,k⟫ + Z.θ (s x.val) ^ 2 * ⟪h,k⟫ := by
  rw [A.derivative, A.derivative, Z.pull _ A.height x _ _ _ hh _ hk,
    grad_apply _ _ hh, grad_apply _ _ hk]

theorem regularGrad (A : Z.At s x) : ContDiffAt ℝ ∞ (grad s) x.val := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := A.smooth.fderiv_right (m:=∞) (by simp)
  exact ((contDiffAt_id.inner ℝ contDiffAt_id).smul (L.contDiff.contDiffAt.comp _ hd)).sub
    ((hd.clm_apply contDiffAt_id).smul contDiffAt_id)

theorem regularDenom (A : Z.At s x) : ContDiffAt ℝ ∞ (Z.denom s) x.val := by
  have hθ := (Z.smoothθ _ A.height).comp x.val A.smooth
  exact (hθ.pow 2).add (contDiffAt_const.mul (A.regularGrad.inner ℝ A.regularGrad))

theorem regularTilt (A : Z.At s x) : ContDiffAt ℝ ∞ (Z.tilt s) x.val := by
  have hθ := (Z.smoothθ _ A.height).comp x.val A.smooth
  exact (A.regularDenom.sqrt A.spacelike.ne').div hθ (Z.positive _ A.height).ne'

theorem regularNormal (A : Z.At s x) : ContDiffAt ℝ ∞ (Z.normal s) x.val := by
  have hc := ((Z.smooth _ A.height x).fderiv_right (m:=∞) (by simp)).comp
    (f:=fun y => (s y,y)) x.val (A.smooth.prodMk contDiffAt_id)
  have hθ := (Z.smoothθ _ A.height).comp x.val A.smooth
  exact hc.clm_apply ((A.regularTilt.inv A.pos.ne').prodMk
    ((contDiffAt_const.div (A.regularTilt.mul (hθ.pow 2))
      (mul_ne_zero A.pos.ne' (pow_ne_zero 2 (Z.positive _ A.height).ne'))).smul A.regularGrad))

theorem line_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient n → E} {y : Ambient n} (hf : ContDiffAt ℝ ∞ f y) (h : Ambient n) :
    HasDerivAt (fun t : ℝ => f (y + t • h)) (fderiv ℝ f y h) 0 := by
  have he : HasDerivAt (fun t : ℝ => y + t • h) h 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add y)
  have he' : HasFDerivAt f (fderiv ℝ f y) (y + (0:ℝ) • h) := by
    simpa using (hf.differentiableAt (by simp)).hasFDerivAt
  exact he'.comp_hasDerivAt 0 he

theorem grad_radial_derivative (A : Z.At s x) (h : Ambient n) :
    ⟪fderiv ℝ (grad s) x.val h,x.val⟫ = -⟪grad s x.val,h⟫ := by
  have hi : HasDerivAt (fun t : ℝ => x.val + t • h) h 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x.val)
  have he := ((line_derivative A.regularGrad h).inner ℝ hi).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall (fun t => by dsimp only; rw [real_inner_comm, grad_normal])))
  simp only [zero_smul,add_zero] at he
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

theorem grad_tangent_derivative (A : Z.At s x) (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    ⟪fderiv ℝ (grad s) x.val h,k⟫ =
      ⟪h,(data s x.val).1.2.2 k⟫ - s x.val * ⟪h,k⟫ := by
  have hi : HasDerivAt (fun t : ℝ => x.val + t • h) h 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x.val)
  have hd := line_derivative (A.smooth.fderiv_right (m:=∞) (by simp)) h
  have hc := hasDerivAt_const (0:ℝ) k
  have hr := ((hi.inner ℝ hi).fun_mul (hd.clm_apply hc)).sub
    ((hd.clm_apply hi).fun_mul (hi.inner ℝ hc))
  have he := ((line_derivative A.regularGrad h).inner ℝ hc).unique
    (hr.congr_of_eventuallyEq (Eventually.of_forall (fun t => by
      simp only [Pi.sub_apply,grad,inner_sub_left,real_inner_smul_left,toDual_symm_apply])))
  have hh' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh
  have hk' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk
  have hs : ⟪h,x.val⟫ = 0 := by rw [real_inner_comm,hh']
  simp only [zero_smul,add_zero,zero_add,inner_zero_right,map_zero,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,one_mul,hs,hh',hk',mul_zero,zero_mul] at he
  rw [he, data, Short.state_form s x.val h k hh' hk', Newton.form,
    A.smooth.isSymmSndFDerivAt (by simp) h k]
  ring

end Geometry.At

end ParabolicCurvature.Analysis.Polar
