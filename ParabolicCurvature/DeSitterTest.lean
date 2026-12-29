import ParabolicCurvature.EvolutionCurvedHyperboloid
import ParabolicCurvature.DeSitterBarriers
import ParabolicCurvature.EvolutionGlobalPower

/-! # Condition (3.10) and the barriers in Theorem 3.16 -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere (pole equator)
open Real HyperbolicMotion

variable {n : ℕ} {a b c q R : ℝ} {F : (Fin n → ℝ) → ℝ}
    {ψ : Ambient (n+1) → ℝ} {x v : Ambient (n+1)}

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024

def futureUnit (n : ℕ) : Set (Ambient (n+1)) :=
  {z | quad (-1) z z = -1 ∧ 0 < axial z}

/-- The Hessian inequality is tested along unit speed hyperbolic geodesics. -/
structure HyperbolicTest (ψ : Ambient (n+1) → ℝ) (q : ℝ) : Prop where
  positive : ∀ x ∈ futureUnit n, 0 < ψ x
  smooth : ∀ x ∈ futureUnit n, ContDiffAt ℝ ∞ ψ x
  bounded : ∃ C : ℝ, ∀ x ∈ futureUnit n, ψ x ≤ C
  hessian : ∀ x ∈ futureUnit n, ∀ v, quad (-1) v v = 1 → quad (-1) v x = 0 →
    deriv (deriv (fun t => ψ (geodesic x v t) ^ (1/q))) 0 < ψ x ^ (1/q)

namespace HyperbolicTest

theorem point_mem (t : ℝ) (u : Directions n) : point t u.val ∈ futureUnit n :=
  ⟨point_unit _ u,by rw [point_axial]; exact cosh_pos _⟩

theorem point_shift (t r : ℝ) (u : Ambient n) :
    point (t+r) u = geodesic (point t u) (normal t u) r := by
  simp only [point,normal,geodesic,sinh_add,cosh_add,smul_add,smul_smul]
  module

theorem smooth_point (u : Ambient n) : ContDiff ℝ ∞ (fun t => point t u) :=
  Real.contDiff_sinh.smul contDiff_const |>.add (Real.contDiff_cosh.smul contDiff_const)

theorem shift_second (f : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun r => f (t+r))) 0 = deriv (deriv f) t := by
  have he (f : ℝ → ℝ) : deriv (fun r => f (t+r)) = fun r => deriv f (t+r) := by
    funext r
    exact deriv_comp_const_add f t r
  rw [he,he]
  simp

variable (h : HyperbolicTest ψ q)
include h

theorem radial_bound (u : Directions n) (t : ℝ) :
    deriv (deriv (fun r => ψ (point r u.val) ^ (1/q))) t ≤ ψ (point t u.val) ^ (1/q) := by
  rw [← shift_second]
  simp only [point_shift t]
  have ho : quad (-1) (normal t u.val) (point t u.val) = 0 := by
    rw [quad,real_inner_comm,mul_right_comm,← quad]
    exact point_orthogonal t u
  exact (h.hessian _ (point_mem t u) _ (normal_unit t u) ho).le

theorem power_smooth (hx : x ∈ futureUnit n) :
    ContDiffAt ℝ ∞ (fun w => ψ w ^ (1/q)) x :=
  (h.smooth _ hx).rpow_const_of_ne (h.positive _ hx).ne'

theorem initial_slope (u : Directions n) :
    deriv (fun r => ψ (point r u.val) ^ (1/q)) 0 =
      fderiv ℝ (fun w => ψ w ^ (1/q)) (pole n).val (equator n u.val) := by
  have hd : HasDerivAt (fun r => point r u.val) (equator n u.val) 0 := by
    simpa only [sinh_zero,cosh_zero,zero_smul,add_zero,one_smul] using!
      (((hasDerivAt_sinh 0).smul_const (equator n u.val)).add
        ((hasDerivAt_cosh 0).smul_const (pole n).val))
  have hr := ((diff (h.power_smooth (point_mem 0 u))).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  simpa only [Function.comp_def,point,sinh_zero,cosh_zero,zero_smul,zero_add,one_smul] using hr

theorem barriers (hn : 0 < n) (ha : 0 < a) (hq : q < 0) :
    ∃ b c : ℝ, a < b ∧ 0 < c ∧
      (∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a) ∧
      (∀ u : Directions n, ∀ t ≥ b, n * tanh t < c * cosh t ^ (1-q) * ψ (point t u.val)) := by
  obtain ⟨M,hM⟩ := h.bounded
  refine deSitter_barriers (φ:=fun (u : Directions n) t => ψ (point t u.val)) n hn ha hq
    (fun u t => h.positive _ (point_mem t u)) ⟨M,fun u t => hM _ (point_mem t u)⟩ ?_ ?_ ?_
    (fun u t _ => h.radial_bound u t)
  · intro u
    exact contDiff_iff_contDiffAt.mpr fun t =>
      ((h.power_smooth (point_mem t u)).comp t (smooth_point u.val).contDiffAt).of_le (by simp)
  · simp only [point,sinh_zero,cosh_zero,zero_smul,zero_add,one_smul]
    exact continuous_const
  · simp_rw [h.initial_slope]
    exact (ContinuousLinearMap.continuous _).comp
      ((equator n).continuous.comp continuous_subtypeVal)

end HyperbolicTest
end ParabolicCurvature.Evolution
