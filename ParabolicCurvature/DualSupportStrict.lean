import ParabolicCurvature.DualSupportPosition
import ParabolicCurvature.DualSupportAngular

/-! # The matrix of radii and strict convexity of the polar -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.DualSupport

open LabelFlow Continuation Space

variable {n : ℕ} {h : Ambient n → ℝ} {x y : Directions n} {u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {t : ℝ} {v : Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000


theorem Strict.derivative_polar (H : Strict h) (x : Directions n) (hv : ⟪x.val,v⟫ = 0) :
    Short.projection x.val ((Short.state (dual h) (ray h x).val).2.2
      (fderiv ℝ (angular h) x.val v)) = (h x.val)⁻¹ • v := by
  let c := fun r : ℝ => (RadialSlice.curve x v r).val
  have hc : HasDerivAt c v 0 := by
    simpa only [RadialSlice.tangent,hv,zero_smul,sub_zero] using RadialSlice.curve_deriv x v
  have h0 : c 0 = x.val := by simp [c]
  have hs : DifferentiableAt ℝ h (c 0) := by
    rw [h0]
    exact (H.smooth x).differentiableAt (by simp)
  have hy : DifferentiableAt ℝ (angular h) (c 0) := by
    rw [h0]
    exact (angular_smooth H x).differentiableAt (by simp)
  have hz : DifferentiableAt ℝ (inverseGauss (dual h)) (angular h (c 0)) := by
    rw [h0,angular_apply H]
    exact (smooth_gauss H.dual_smooth _).differentiableAt (by simp)
  have hp := hz.hasFDerivAt.comp_hasDerivAt 0 (hy.hasFDerivAt.comp_hasDerivAt 0 hc)
  have hr := ((hs.hasFDerivAt.comp_hasDerivAt 0 hc).inv (show h (c 0) ≠ 0 by
    rw [h0]; exact (H.pos x).ne')).smul hc
  have he : inverseGauss (dual h) ∘ angular h ∘ c =
      (fun r => (h (c r))⁻¹ • c r) := by
    funext r
    simp only [Function.comp_apply,c,angular_apply H,H.position]
  rw [he] at hp
  have hb := hp.unique hr
  have hw := (H.radial_component x v).trans hv
  simp only [Pi.inv_apply,Function.comp_apply,h0,angular_apply H,derivative_gauss H.dual_smooth _ hw] at hb
  rw [hb,map_add,map_smul,map_smul,Short.projection_apply x.val x.val,
    Newton.project,real_inner_self_eq_norm_sq,unit_norm,one_pow,one_smul,sub_self,smul_zero,
    add_zero,Short.projection_apply,Newton.project,hv,zero_smul,sub_zero]

theorem Strict.composition (H : Strict h) (x : Directions n) (hv : ⟪x.val,v⟫ = 0) :
    (h x.val * dual h (ray h x).val) •
      Short.projection x.val ((Short.state (dual h) (ray h x).val).2.2
        (Short.projection (ray h x).val ((Short.state h x.val).2.2 v))) = v := by
  have he := H.derivative_polar x hv
  rw [H.derivative_tangent x hv,map_smul,map_smul] at he
  rw [← smul_smul,he,smul_inv_smul₀ (H.pos x).ne']

theorem projection_pair (x : Directions n) {v : Ambient n} (hv : ⟪x.val,v⟫ = 0)
    (w : Ambient n) : ⟪v,Short.projection x.val w⟫ = ⟪v,w⟫ := by
  rw [Short.projection_apply,Newton.project,inner_sub_right,real_inner_smul_right,
    real_inner_comm x.val v,hv,mul_zero,sub_zero]

theorem Strict.dual_strict (H : Strict h) : Strict (dual h) := by
  refine ⟨H.dual_smooth,fun y => ⟨H.dual_pos y,?_⟩⟩
  intro w hw
  obtain ⟨x,rfl⟩ := H.bijective.2 y
  obtain ⟨v,hv⟩ := (H.bijective_derivative x).2 w.val
  have hz : ⟪x.val,v⟫ = 0 := (H.radial_component x v).symm.trans (by rw [hv]; exact hw)
  have hn : v ≠ 0 := by
    intro he
    rw [he,map_zero] at hv
    exact tube_ne (tube_sphere n w.prop) hv.symm
  let A := (Short.state h x.val).2.2
  let B := (Short.state (dual h) (ray h x).val).2.2
  have hr : Short.projection x.val (B w.val) = (h x.val)⁻¹ • v := by
    rw [← hv]
    exact H.derivative_polar x hz
  have he : w.val = dual h (ray h x).val • Short.projection (ray h x).val (A v) :=
    hv.symm.trans (H.derivative_tangent x hz)
  change 0 < ⟪w.val,B w.val⟫
  calc
    _ < dual h (ray h x).val * ((h x.val)⁻¹ * ⟪v,A v⟫) :=
      mul_pos (H.dual_pos _) (mul_pos (inv_pos.mpr (H.pos x)) (H.quadratic x hz hn))
    _ = ⟪w.val,B w.val⟫ := by
      conv_rhs => lhs; rw [he]
      rw [real_inner_smul_left,real_inner_comm (B w.val) (Short.projection (ray h x).val (A v)),
        projection_pair _ (tangent_state (dual h) _ _),real_inner_comm (A v) (B w.val),
        ← projection_pair x (tangent_state h x v) (B w.val),hr,real_inner_smul_right,
        real_inner_comm v (A v)]


end ParabolicCurvature.Analysis.DualSupport
