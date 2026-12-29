import ParabolicCurvature.PolarRecoveryRay
import ParabolicCurvature.DualSupportPosition

/-! # The angular derivative of the polar parametrization -/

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

namespace Recovery

open LabelFlow Continuation Space DualSupport

variable {u : Ambient n → ℝ} {χ : ℝ → ℝ} {r : ℝ} {y : Directions n}

theorem dual_direction (H : Strict s) (hr : 0 < r) (x : Directions n) :
    direction (input (dual s) (r • (ray s x).val)) = r • x.val := by
  change ‖r • (ray s x).val‖ • angle (position (input (dual s) (r • (ray s x).val))) = _
  rw [position_ray (dual_scale s) H.dual_smooth hr,H.position,
    angle_smul x (inv_pos.mpr (H.pos x)),norm_smul,unit_norm,Real.norm_eq_abs,abs_of_pos hr,mul_one]

theorem dual_composition (H : Strict s)
    (hu : ∀ v, u v = u (directionOf v).val) (hr : 0 < r)
    (hχ : ∀ x : Directions n, χ (s x.val) = u x.val) (y : Directions n) :
    (u ∘ (r • (direction ∘ input (dual s)))) =ᶠ[𝓝 y.val] height χ ∘ input (dual s) := by
  apply composition (dual_scale s) H.dual_smooth hu hr _ y
  intro y
  obtain ⟨x,rfl⟩ := H.bijective.2 y
  rw [H.position,angle_smul x (inv_pos.mpr (H.pos x)),norm_smul,unit_norm,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (H.pos x)),mul_one,inv_inv,hχ]

theorem angular_ray (H : Strict s) (hr : 0 < r) (x : Directions n) :
    angular s (r • x.val) = r • (ray s x).val := by
  rw [angular,angle_smul x hr,H.angle,norm_smul,unit_norm,Real.norm_eq_abs,abs_of_pos hr,mul_one]

theorem inverse_derivative (H : Strict s) (x : Directions n) (v : Ambient n) :
    fderiv ℝ (direction ∘ input (dual s)) (ray s x).val (fderiv ℝ (angular s) x.val v) = v := by
  have he : (direction ∘ input (dual s)) ∘ angular s =ᶠ[𝓝 x.val] id := by
    filter_upwards [(offZero_open n).mem_nhds (offZero_dir x)] with z hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have ha := angular_ray H hp (directionOf z)
    rw [norm_smul_directionOf] at ha
    rw [Function.comp_apply,Function.comp_apply,ha,dual_direction H hp,norm_smul_directionOf,id]
  have ha := angular_smooth H x
  have hc : ContDiffAt ℝ ∞ (direction ∘ input (dual s)) (angular s x.val) := by
    rw [angular_apply H]
    refine (direction_smooth (q:=input (dual s) (ray s x).val)
      (offZero_dir (ray s x)) ?_).comp _ (input_smooth (H.dual_smooth _))
    rw [position_unit (dual_scale s) H.dual_smooth]
    exact H.gauss_ne _
  have hf := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (hc.differentiableAt (by simp)) (ha.differentiableAt (by simp)),
    angular_apply H,fderiv_id] at hf
  exact congrArg (fun L : Short.Endomorphism n => L v) hf

end Recovery

end ParabolicCurvature.Analysis.Polar
