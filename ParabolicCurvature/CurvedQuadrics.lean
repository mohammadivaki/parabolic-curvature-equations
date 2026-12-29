import ParabolicCurvature.CurvedForms

/-! # The tangent normal and support of the three radial embeddings -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Polar

open InnerProductSpace

variable {m : CurvedLaw} {I : Set ℝ} {w : ℝ → Ambient n → ℝ}
    {R : RadialEquation F m} {x : Directions n} {v : ℝ}


open Real RoundSphere ParabolicCurvature.Evolution

section General

variable {θ β : ℝ → ℝ} {μ : ℝ} {Z : Geometry n m a b}

theorem graph_normal (hc : Z.chart = surface θ β)
    (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β)
    (μ : ℝ) (s : Ambient n → ℝ) (x : Directions n) :
    quad μ (Z.graph s x.val) (Z.normal s x.val) =
      (Z.tilt s x.val)⁻¹ * (θ (s x.val) * deriv θ (s x.val) +
        μ * β (s x.val) * deriv β (s x.val)) := by
  rw [Geometry.graph,Geometry.normal,hc,surface_derivative hθ hβ]
  unfold surface
  rw [← map_smul,split_quad]
  simp only [inner_add_right,real_inner_smul_left,real_inner_smul_right,
    grad_normal,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  ring

theorem normal_axial (hc : Z.chart = surface θ β)
    (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β)
    (s : Ambient n → ℝ) (x : Directions n) :
    axial (Z.normal s x.val) = (Z.tilt s x.val)⁻¹ * deriv β (s x.val) := by
  rw [Geometry.normal,hc,surface_derivative hθ hβ]
  simp [axial,inner_add_right,real_inner_smul_right,orthogonal]

theorem support_from_tangent {X N : Ambient (n+1)} (ho : quad μ X N = 0) :
    quad μ (RoundSphere.radial X) N = -μ * axial N := by
  rw [quad] at ho
  simp [quad,axial,RoundSphere.radial,inner_sub_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left] at *
  linear_combination ⟪(pole n).val,X⟫ * ho

end General

section Sphere

variable (ha : 0 < a) (hb : b < π/2)

theorem spherical_annulus (s : Ambient n → ℝ) (x : Directions n) (hr : s x.val ∈ Icc a b) :
    (spherical n ha hb).graph s x.val ∈ RoundSphere.annulus n a b :=
  point_mem_annulus ha.le (hb.trans_le (by linarith [Real.pi_pos])).le hr x

theorem spherical_tangent (s : Ambient n → ℝ) (x : Directions n) :
    ⟪(spherical n ha hb).graph s x.val,(spherical n ha hb).normal s x.val⟫ = 0 := by
  have hh := graph_normal (Z:=spherical n ha hb) rfl contDiff_sin contDiff_cos 1 s x
  simp [quad,Real.deriv_sin,Real.deriv_cos,mul_comm] at hh
  exact hh

theorem spherical_support (s : Ambient n → ℝ) (x : Directions n) :
    ⟪RoundSphere.radial ((spherical n ha hb).graph s x.val),
      (spherical n ha hb).normal s x.val⟫ =
      sin (s x.val) * ((spherical n ha hb).tilt s x.val)⁻¹ := by
  rw [RoundSphere.radial,inner_sub_left,real_inner_smul_left,spherical_tangent,
    mul_zero,zero_sub]
  rw [← axial,normal_axial (Z:=spherical n ha hb) rfl contDiff_sin contDiff_cos,
    Real.deriv_cos]
  ring

theorem spherical_unit (h : (spherical n ha hb).At s x) :
    ‖(spherical n ha hb).normal s x.val‖ = 1 := by
  have hh : quad 1 ((spherical n ha hb).normal s x.val)
      ((spherical n ha hb).normal s x.val) = 1 := h.unit
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simpa [quad,real_inner_self_eq_norm_sq] using hh

end Sphere

section Hyperbolic

variable (ha : 0 < a) (b : ℝ)

theorem hyperbolic_annulus (s : Ambient n → ℝ) (x : Directions n) (hr : s x.val ∈ Icc a b) :
    (hyperbolic n ha b).graph s x.val ∈ HyperbolicMotion.annulus n a b := by
  rw [Geometry.graph,hyperbolic_point]
  refine ⟨HyperbolicMotion.point_unit _ _,?_⟩
  rw [HyperbolicMotion.point_axial,mem_Icc,cosh_le_cosh,cosh_le_cosh,abs_of_pos ha,
    abs_of_pos (ha.trans_le hr.1),abs_of_pos ((ha.trans_le hr.1).trans_le hr.2)]
  exact hr

theorem hyperbolic_tangent (s : Ambient n → ℝ) (x : Directions n) :
    quad (-1) ((hyperbolic n ha b).graph s x.val) ((hyperbolic n ha b).normal s x.val) = 0 := by
  rw [graph_normal (Z:=hyperbolic n ha b) rfl contDiff_sinh contDiff_cosh,
    Real.deriv_sinh,Real.deriv_cosh]
  ring

theorem hyperbolic_support (s : Ambient n → ℝ) (x : Directions n) :
    quad (-1) (RoundSphere.radial ((hyperbolic n ha b).graph s x.val))
      ((hyperbolic n ha b).normal s x.val) =
      sinh (s x.val) * ((hyperbolic n ha b).tilt s x.val)⁻¹ := by
  rw [support_from_tangent (hyperbolic_tangent ha b s x),
    normal_axial (Z:=hyperbolic n ha b) rfl contDiff_sinh contDiff_cosh,Real.deriv_cosh]
  ring

end Hyperbolic

section DeSitter

variable (hm : m.σ = -1) (a b : ℝ)

theorem lorentzian_annulus (s : Ambient n → ℝ) (x : Directions n) (hr : s x.val ∈ Icc a b) :
    (lorentzian n m hm a b).graph s x.val ∈ DeSitterMotion.annulus n a b := by
  rw [Geometry.graph,lorentzian_point]
  refine ⟨HyperbolicMotion.normal_unit _ _,?_⟩
  rw [HyperbolicMotion.normal_axial,mem_Icc,sinh_le_sinh,sinh_le_sinh]
  exact hr

theorem lorentzian_tangent (s : Ambient n → ℝ) (x : Directions n) :
    quad (-1) ((lorentzian n m hm a b).graph s x.val)
      ((lorentzian n m hm a b).normal s x.val) = 0 := by
  rw [graph_normal (Z:=lorentzian n m hm a b) rfl contDiff_cosh contDiff_sinh,
    Real.deriv_cosh,Real.deriv_sinh]
  ring

theorem lorentzian_support (s : Ambient n → ℝ) (x : Directions n) :
    axial ((lorentzian n m hm a b).normal s x.val) =
      cosh (s x.val) * ((lorentzian n m hm a b).tilt s x.val)⁻¹ := by
  rw [normal_axial (Z:=lorentzian n m hm a b) rfl contDiff_cosh contDiff_sinh,
    Real.deriv_sinh,mul_comm]

theorem lorentzian_support_radial (s : Ambient n → ℝ) (x : Directions n) :
    let Z := lorentzian n m hm a b;
    -quad (-1) (axial (Z.graph s x.val) • Z.graph s x.val + (pole n).val)
      (Z.normal s x.val) = cosh (s x.val) * (Z.tilt s x.val)⁻¹ := by
  dsimp only
  rw [← lorentzian_support hm a b s x]
  have ho := lorentzian_tangent hm a b s x
  simp [quad,axial,inner_add_left,inner_add_right,
    real_inner_smul_right,real_inner_smul_left] at *
  linear_combination -⟪(pole n).val,(lorentzian n m hm a b).graph s x.val⟫ * ho

end DeSitter

end Polar

end ParabolicCurvature.Analysis
