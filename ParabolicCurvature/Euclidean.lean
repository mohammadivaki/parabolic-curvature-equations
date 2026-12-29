import ChristoffelMinkowski.Sphere
import ParabolicCurvature.Structure
import ParabolicCurvature.RadialHessian
import ParabolicCurvature.Barriers

/-! # Euclidean prescribed curvature equations in Gauss map coordinates -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
open Real

variable {n k : ℕ}

/-- A smooth, closed, strictly convex hypersurface in Gauss map coordinates.
The differential of X on the tangent space is the inverse Weingarten operator.
No smooth choice of principal frame is made. -/
structure EuclideanSurface (n : ℕ) where
  X : Ambient n → Ambient n
  κ : Directions n → Fin n → ℝ
  regular : ∀ u : Directions n, ContDiffAt ℝ ∞ X u.val
  embedded : InjOn X (Metric.sphere 0 1)
  pos : ∀ u : Directions n, 0 < ⟪X u.val,u.val⟫
  strictlyConvex : ∀ u, κ u ∈ gammaPlus n
  principal : ∀ u : Directions n, ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u),
    ∀ i, fderiv ℝ X u.val (e i).val = (κ u i)⁻¹ • (e i).val

namespace EuclideanSurface

def s (M : EuclideanSurface n) (u : Directions n) := ⟪M.X u.val,u.val⟫

theorem ne_zero (M : EuclideanSurface n) (u : Directions n) : M.X u.val ≠ 0 := by
  intro h
  have hp := M.pos u
  simp [h] at hp

end EuclideanSurface

abbrev PrescribedData (n : ℕ) := ℝ × Ambient n × Ambient n → ℝ

/-- We write P = 1/f. Thus (3.1) is positivity of the spatial Hessian
of P. The value of the support in the spatial derivative is fixed. -/
structure EuclideanData (P : PrescribedData n) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  positive : ∀ (s : ℝ), 0 < s → ∀ (x : Ambient n), ‖x‖ ∈ Icc a b →
    ∀ u : Directions n, 0 < P (s,x,u.val)
  smooth : ∀ (s : ℝ), 0 < s → ∀ (x : Ambient n), ‖x‖ ∈ Icc a b →
    ∀ u : Directions n, ContDiffAt ℝ ∞ P (s,x,u.val)
  hessian : ∀ (s : ℝ), 0 < s → ∀ (x : Ambient n), ‖x‖ ∈ Icc a b →
    ∀ u : Directions n, ∀ v : Ambient n, v ≠ 0 →
    0 < lineHessian (fun y => P (s,y,u.val)) x v
  lower : ∀ u : Directions n, n / a ≤ (P (a,a • u.val,u.val))⁻¹
  upper : ∀ u : Directions n, (P (b,b • u.val,u.val))⁻¹ ≤ n / b

/-- The Euclidean stationary conclusion of Theorem 3.2, kept explicit
as the input of the deductions in Section 3.1. -/
def EuclideanExistence (n : ℕ) : Prop :=
  ∀ (F : (Fin n → ℝ) → ℝ), Assumption31i F → Assumption31ii F →
    ∀ (P : PrescribedData n) (a b : ℝ), EuclideanData P a b →
      ∃ M : EuclideanSurface n, ∀ u, F (M.κ u) = (P (M.s u,M.X u.val,u.val))⁻¹

/-- Positive smooth data on the sphere, represented by smooth extensions
at all unit vectors. -/
structure PositiveSmooth (φ : Ambient n → ℝ) : Prop where
  positive : ∀ u : Directions n, 0 < φ u.val
  smooth : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val

theorem PositiveSmooth.continuous {φ : Ambient n → ℝ} (h : PositiveSmooth φ) :
    Continuous (fun u : Directions n => φ u.val) := continuous_iff_continuousAt.mpr fun u =>
  (h.smooth u).continuousAt.comp continuous_subtypeVal.continuousAt

theorem unit_norm (u : Directions n) : ‖u.val‖ = 1 := by simp

def angle (x : Ambient n) := ‖x‖⁻¹ • x

theorem angle_unit {x : Ambient n} (hx : x ≠ 0) : angle x ∈ Metric.sphere (0 : Ambient n) 1 := by
  simp [angle, norm_smul, hx]

theorem angle_smooth {x : Ambient n} (hx : x ≠ 0) : ContDiffAt ℝ ∞ angle x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem angle_smul (u : Directions n) {t : ℝ} (ht : 0 < t) : angle (t • u.val) = u.val := by
  rw [angle,norm_smul,unit_norm,Real.norm_eq_abs,abs_of_pos ht,mul_one,inv_smul_smul₀ ht.ne']

end ParabolicCurvature
