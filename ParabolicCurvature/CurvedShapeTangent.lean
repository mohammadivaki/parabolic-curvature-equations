import ParabolicCurvature.CurvedShape

/-! # The tangent space and normal derivative of a radial graph -/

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

theorem graph_perp (Q : Quadric Z) (s : Ambient n → ℝ) (x : Directions n) :
    Z.metric (Z.graph s x.val) (Z.normal s x.val) = 0 := by
  rw [Q.metric,graph_normal Q.chart Q.smooth Q.smoothβ,Q.tangent,mul_zero]

theorem graph_derivative_perp (Q : Quadric Z) (A : Z.At s x) (hh : h ∈ Tangent x) :
    Z.metric (Z.graph s x.val) (fderiv ℝ (Z.graph s) x.val h) = 0 := by
  rw [A.derivative,Geometry.graph,Q.chart,surface_derivative Q.smooth Q.smoothβ,
    surface,← map_smul,Q.metric,split_quad]
  simp only [inner_add_right,real_inner_smul_left,real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]
  linear_combination fderiv ℝ s x.val h * Q.tangent (s x.val)

/-- At the ends of the radial interval the ambient extension of the height
can leave that interval. The unit normal identity only needs the signs of θ
and the spacelike denominator. -/
theorem normal_unit_of_pos (Q : Quadric Z) (x : Directions n)
    (hθ : 0 < Z.θ (s x.val)) (hd : 0 < Z.denom s x.val) :
    Z.metric (Z.normal s x.val) (Z.normal s x.val) = m.σ := by
  have hp : 0 < Z.tilt s x.val := div_pos (Real.sqrt_pos.mpr hd) hθ
  have hv := hp.ne'
  have he : Z.θ (s x.val)^2 * Z.tilt s x.val ^ 2 = Z.denom s x.val := by
    rw [Geometry.tilt,div_pow,Real.sq_sqrt hd.le,
      mul_div_cancel₀ _ (pow_ne_zero 2 hθ.ne')]
  have hg : ⟪grad s x.val,x.val⟫ = 0 := by rw [real_inner_comm,grad_normal]
  rw [Geometry.normal,Q.chart,surface_derivative Q.smooth Q.smoothβ,Q.metric,split_quad]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hg,grad_normal]
  simp only [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  simp only [Geometry.denom,real_inner_self_eq_norm_sq] at he
  field_simp
  linear_combination Z.θ (s x.val)^2 * Q.speed (s x.val) - m.σ * he

theorem metric_derivative (Q : Quadric Z) {u v : ℝ → Ambient (n+1)}
    {u' v' : Ambient (n+1)} (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun t => Z.metric (u t) (v t))
      (Z.metric (u 0) v' + Z.metric u' (v 0)) 0 := by
  rw [Q.metric]
  have hp := hasDerivAt_const (0:ℝ) (pole n).val
  have he := (hu.inner ℝ hv).add (((hp.inner ℝ hu).const_mul (Q.μ-1)).fun_mul (hp.inner ℝ hv))
  convert he using 1
  · rfl
  simp only [quad,axial,inner_zero_left]
  ring

private theorem spherical_path (hh : h ∈ Tangent x) :
    ∃ z : ℝ → Ambient n, z 0 = x.val ∧ HasDerivAt z h 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), z t ∈ sphere (0:Ambient n) 1 := by
  let f := fun t : ℝ => x.val + t • h
  have hf : HasDerivAt f h 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x.val)
  have he : f 0 = x.val := by simp [f]
  have hn : ‖f 0‖ = 1 := by rw [he,norm_eq_of_mem_sphere]
  have hn' : ‖f 0‖ ≠ 0 := hn.symm ▸ one_ne_zero
  have hq := (hf.norm (norm_ne_zero_iff.mp hn')).inv hn'
  refine ⟨fun t => ‖f t‖⁻¹ • f t,by dsimp only; rw [hn,he,inv_one,one_smul],?_,?_⟩
  · simpa only [Pi.inv_apply,he,norm_eq_of_mem_sphere,inv_one,one_smul,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh,
      zero_div,neg_zero,zero_smul,add_zero] using hq.fun_smul hf
  · filter_upwards [hf.continuousAt.norm.eventually_ne hn'] with t ht
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ ht]

theorem normal_tangent (Q : Quadric Z) (A : Z.At s x) (hh : h ∈ Tangent x) :
    Z.metric (Z.graph s x.val) (fderiv ℝ (Z.normal s) x.val h) = 0 ∧
    Z.metric (Z.normal s x.val) (fderiv ℝ (Z.normal s) x.val h) = 0 := by
  obtain ⟨z,he,hz,hz'⟩ := spherical_path hh
  have hN : ContDiffAt ℝ ∞ (Z.normal s) (z 0) := by rw [he]; exact A.regularNormal
  have hX : ContDiffAt ℝ ∞ (Z.graph s) (z 0) := by rw [he]; exact A.smooth_graph
  have hn := (hN.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hz
  have hg := (hX.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hz
  constructor
  · have hh' := (Q.metric_derivative hg hn).unique
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hz'] with t ht
        exact Q.graph_perp s ⟨_,ht⟩))
    simp only [Function.comp_apply,he] at hh'
    rw [Q.metric_symm _ (Z.normal s x.val),A.orthogonal hh,add_zero] at hh'
    exact hh'
  · have hθ : ∀ᶠ y in 𝓝 x.val, 0 < Z.θ (s y) :=
      ((Z.smoothθ _ A.height).comp x.val A.smooth).continuousAt.eventually
        (lt_mem_nhds (Z.positive _ A.height))
    have hd := A.regularDenom.continuousAt.eventually (lt_mem_nhds A.spacelike)
    have ht : Tendsto z (𝓝 0) (𝓝 x.val) := he ▸ hz.continuousAt
    have hh' := (Q.metric_derivative hn hn).unique
      ((hasDerivAt_const (0:ℝ) m.σ).congr_of_eventuallyEq (by
        filter_upwards [hz',ht.eventually hθ,ht.eventually hd] with t hz₁ ht₁ hd₁
        exact Q.normal_unit_of_pos (s:=s) ⟨_,hz₁⟩ ht₁ hd₁))
    simp only [Function.comp_apply,he] at hh'
    rw [Q.metric_symm _ (Z.normal s x.val)] at hh'
    linarith only [hh']

end Quadric

end ParabolicCurvature.Analysis.Polar
