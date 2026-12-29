import ParabolicCurvature.CurvedShapeBasic

/-! # The second fundamental form of a radial graph in a quadric -/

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

namespace Quadric

open Geometry.At

theorem scaled_normal (Q : Quadric Z) {y : Ambient n}
    (hθ : Z.θ (s y) ≠ 0) (hv : Z.tilt s y ≠ 0) :
    Z.tilt s y • Z.normal s y =
      equator n (deriv Z.θ (s y) • y - (m.σ / Z.θ (s y)) • grad s y) +
        deriv Q.β (s y) • (pole n).val := by
  rw [Geometry.normal, Q.chart, surface_derivative Q.smooth Q.smoothβ,
    smul_add, ← map_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ hv, one_mul, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
  have hs : Z.tilt s y * (Z.θ (s y) * (-m.σ / (Z.tilt s y * Z.θ (s y) ^ 2))) =
      -(m.σ / Z.θ (s y)) := by field_simp
  rw [mul_assoc,hs,neg_smul,sub_eq_add_neg]

theorem scaled_normal_derivative (Q : Quadric Z) (A : Z.At s x) (h : Ambient n) :
    let r := s x.val
    let p := fderiv ℝ s x.val h
    Z.tilt s x.val • fderiv ℝ (Z.normal s) x.val h +
        fderiv ℝ (Z.tilt s) x.val h • Z.normal s x.val =
      equator n (deriv Z.θ r • h + (deriv (deriv Z.θ) r * p) • x.val -
        ((m.σ / Z.θ r) • fderiv ℝ (grad s) x.val h +
          (-(m.σ * (deriv Z.θ r * p)) / Z.θ r ^ 2) • grad s x.val)) +
      (deriv (deriv Q.β) r * p) • (pole n).val := by
  have hi : HasDerivAt (fun t : ℝ => x.val + t • h) h 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x.val)
  have hs := line_derivative A.smooth h
  have hp := line_derivative A.regularTilt h
  have hn := line_derivative A.regularNormal h
  have hg := line_derivative A.regularGrad h
  have hd := ((Q.smooth.differentiable (by simp) _).hasDerivAt.comp 0 hs)
  have ha := (((smooth_radial_deriv Q.smooth).differentiable (by simp) _).hasDerivAt.comp 0 hs)
  have hb := (((smooth_radial_deriv Q.smoothβ).differentiable (by simp) _).hasDerivAt.comp 0 hs)
  have hθ : Z.θ (s (x.val + (0:ℝ) • h)) ≠ 0 := by simpa using (Z.positive _ A.height).ne'
  have hv : Z.tilt s (x.val + (0:ℝ) • h) ≠ 0 := by simpa using A.pos.ne'
  have hc := (hasDerivAt_const (0:ℝ) m.σ).div hd hθ
  have he := (equator n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((ha.fun_smul hi).sub (hc.fun_smul hg))
  have hr := he.add (hb.smul_const (pole n).val)
  have hh := (hp.fun_smul hn).unique (hr.congr_of_eventuallyEq (by
    filter_upwards [hd.continuousAt.eventually_ne hθ,
      hp.continuousAt.eventually_ne hv] with t ht ht'
    exact Q.scaled_normal ht ht'))
  simpa only [Function.comp_apply,Pi.div_apply,zero_smul,add_zero,zero_mul,zero_sub,
    LinearIsometry.coe_toContinuousLinearMap] using hh

theorem metric_pair (Q : Quadric Z) (c d : ℝ) (u v w : Ambient (n+1)) :
    Z.metric (c • u + d • v) w = c * Z.metric u w + d * Z.metric v w := by
  simp only [Q.metric,quad,axial,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem metric_symm (Q : Quadric Z) (u v : Ambient (n+1)) :
    Z.metric u v = Z.metric v u := by
  rw [Q.metric,quad,quad,real_inner_comm u v]
  ring

/-- The factor 2 comes from the derivative of θ⁻¹ and the radial
component of the derivative of the spherical gradient. -/
theorem second_form (Q : Quadric Z) (A : Z.At s x)
    (hh : h ∈ Tangent x) (hk : k ∈ Tangent x) :
    Z.tilt s x.val * Z.metric (fderiv ℝ (Z.normal s) x.val h)
      (fderiv ℝ (Z.graph s) x.val k) =
        Z.θ (s x.val) * deriv Z.θ (s x.val) * ⟪h,k⟫ +
        2 * m.σ * deriv Z.θ (s x.val) / Z.θ (s x.val) *
          ⟪grad s x.val,h⟫ * ⟪grad s x.val,k⟫ -
        m.σ * (⟪h,(data s x.val).1.2.2 k⟫ - s x.val * ⟪h,k⟫) := by
  have he := Q.metric_pair (Z.tilt s x.val) (fderiv ℝ (Z.tilt s) x.val h)
    (fderiv ℝ (Z.normal s) x.val h) (Z.normal s x.val) (fderiv ℝ (Z.graph s) x.val k)
  rw [A.orthogonal hk,mul_zero,add_zero] at he
  rw [← he,Q.scaled_normal_derivative A h,A.derivative,Q.metric,Q.chart,
    surface_derivative Q.smooth Q.smoothβ,split_quad]
  have hx : ⟪h,x.val⟫ = 0 := by
    rw [real_inner_comm,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh]
  have hg : ⟪grad s x.val,x.val⟫ = 0 := by rw [real_inner_comm,grad_normal]
  simp only [inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,hx,hg,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,A.grad_radial_derivative,
    A.grad_tangent_derivative hh hk,← grad_apply _ _ hh,← grad_apply _ _ hk]
  have hθ := (Z.positive _ A.height).ne'
  field_simp
  linear_combination Z.θ (s x.val) ^ 2 * ⟪grad s x.val,h⟫ * ⟪grad s x.val,k⟫ *
    Q.acceleration (s x.val)

end Quadric

end ParabolicCurvature.Analysis.Polar
