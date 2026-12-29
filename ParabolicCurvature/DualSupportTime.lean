import ParabolicCurvature.DualSupportPosition

/-! # The speed of the polar support on the full time interval -/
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
set_option maxHeartbeats 650000


theorem Strict.cone (H : Strict h) (x : Directions n) {c : ℝ} (hc : 0 < c) :
    ‖c • inverseGauss h x.val‖ * dual h (c • inverseGauss h x.val) = c := by
  have hn := norm_pos_iff.mpr (H.ne x)
  have he : dual h (inverseGauss h x.val) = dual h (ray h x).val :=
    (congrArg (dual h) (ray_smul h x)).symm.trans (dual_scale h hn (ray h x).val)
  rw [dual_scale h hc,he,H.value,norm_smul,Real.norm_eq_abs,abs_of_pos hc,
    mul_inv_cancel_right₀ hn.ne']

theorem dt_dual (hs : SmoothAlong u I) (hj : ∀ t ∈ I, Strict (u t))
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) (x : Directions n) :
    dt (fun r => dual (u r)) t (ray (u t) x).val =
      -(dual (u t) (ray (u t) x).val / u t x.val) * dt u t x.val := by
  have H := hj t ht
  have P : SupportPath I u := ⟨hs, fun {r} hr => (hj r hr).model⟩
  let y := ray (u t) x
  let c := dual (u t) y.val
  let V := fun r => c • G u r x.val
  let v := c • dt (G u) t x.val
  let U := fun r => dual (u r)
  have hc : 0 < c := H.dual_pos y
  have hy : V t = y.val := by
    change dual (u t) (ray (u t) x).val • inverseGauss (u t) x.val = (ray (u t) x).val
    rw [H.value,H.angle,ParabolicCurvature.angle]
  have hv : HasDerivAt V v t :=
    (has_dt ((P.smooth_G ht x).differentiableAt (by simp))).const_smul c
  have hm : DifferentiableAt ℝ U.uncurry (t,y.val) :=
    (smooth_along hs hj t ht y).differentiableAt (by simp)
  have hh : HasDerivAt (fun r => U r (V r)) (dt U t y.val + dx U t y.val v) t := by
    rw [has_dx hm,dt,← map_add,show ((1,0) : ℝ × Ambient n) + (0,v) = (1,v) by simp,← hy]
    rw [← hy] at hm
    exact hm.hasFDerivAt.comp_hasDerivAt (f:=fun r => (r,V r)) t
      ((hasDerivAt_id' t).prodMk hv)
  have hn : HasDerivAt (fun r => ‖V r‖) ⟪y.val,v⟫ t := by
    have hz : V t ≠ 0 := hy.trans_ne (tube_ne (tube_sphere n y.prop))
    rw [← derivative_norm y,← hy]
    exact ((contDiffAt_norm ℝ (n:=∞) hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv
  have hd := (hn.mul hh).hasDerivWithinAt.congr (f₁:=fun _ => c)
    (fun r hr => ((hj r hr).cone x hc).symm) (H.cone x hc).symm
  have he := (hd.derivWithin hu).symm.trans ((hasDerivAt_const t c).hasDerivWithinAt.derivWithin hu)
  have hw : ⟪x.val,v⟫ = c * dt u t x.val := by
    rw [show v = c • dt (G u) t x.val from rfl,real_inner_smul_right,P.dt_inner ht x]
  simp only [hy,unit_norm,one_mul,dx,U,y,H.derivative,hw] at he
  change dt U t y.val = -(c / u t x.val) * dt u t x.val
  change ⟪y.val,v⟫ * c + (dt U t y.val + ((u t x.val)⁻¹ * (c * dt u t x.val) -
    c * ⟪y.val,v⟫)) = 0 at he
  rw [div_eq_mul_inv]
  linear_combination he

theorem time_derivative (hs : SmoothAlong u I) (hj : ∀ t ∈ I, Strict (u t))
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) (x : Directions n) {w : ℝ}
    (hw : HasDerivWithinAt (fun r => u r x.val) w I t) :
    HasDerivWithinAt (fun r => dual (u r) (ray (u t) x).val)
      (-(dual (u t) (ray (u t) x).val / u t x.val) * w) I t := by
  have he := (has_dt ((hs t ht x).differentiableAt (by simp))).hasDerivWithinAt (s:=I)
  have hd := (has_dt ((smooth_along hs hj t ht (ray (u t) x)).differentiableAt
    (by simp))).hasDerivWithinAt (s:=I)
  rw [dt_dual hs hj ht hu x,(he.derivWithin hu).symm.trans (hw.derivWithin hu)] at hd
  exact hd


end ParabolicCurvature.Analysis.DualSupport
