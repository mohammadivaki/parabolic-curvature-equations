import ParabolicCurvature.CurvedPolar

/-! # Immersion and oriented unit normal of a spacelike radial graph -/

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


namespace Geometry

variable {Z : Geometry n m a b}

def graph (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Ambient n) :=
  Z.chart (s x,x)

def tilt (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Ambient n) :=
  Real.sqrt (Z.denom s x) / Z.θ (s x)

def normal (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Ambient n) :=
  fderiv ℝ Z.chart (s x,x) ((Z.tilt s x)⁻¹,
    (-m.σ / (Z.tilt s x * Z.θ (s x)^2)) • grad s x)

def radial (Z : Geometry n m a b) (r : ℝ) (x : Ambient n) :=
  fderiv ℝ Z.chart (r,x) (1,0)

structure At (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Directions n) : Prop where
  height : s x.val ∈ Icc a b
  smooth : ContDiffAt ℝ ∞ s x.val
  spacelike : 0 < Z.denom s x.val

theorem At.pos (h : Z.At s x) : 0 < Z.tilt s x.val :=
  div_pos (Real.sqrt_pos.mpr h.spacelike) (Z.positive _ h.height)

theorem At.tilt_sq (h : Z.At s x) :
    Z.θ (s x.val)^2 * Z.tilt s x.val ^ 2 = Z.denom s x.val := by
  rw [tilt,div_pow,Real.sq_sqrt h.spacelike.le,mul_div_cancel₀ _ (pow_ne_zero 2
    (Z.positive _ h.height).ne')]

theorem At.smooth_graph (h : Z.At s x) : ContDiffAt ℝ ∞ (Z.graph s) x.val :=
  (Z.smooth _ h.height x).comp (f:=fun y => (s y,y)) x.val (h.smooth.prodMk contDiffAt_id)

theorem At.derivative (h : Z.At s x) (k : Ambient n) :
    fderiv ℝ (Z.graph s) x.val k =
      fderiv ℝ Z.chart (s x.val,x.val) (fderiv ℝ s x.val k,k) := by
  have hc := ((Z.smooth _ h.height x).differentiableAt (by simp)).hasFDerivAt
  have hd := (h.smooth.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasFDerivAt_id (𝕜:=ℝ) x.val)
  rw [show fderiv ℝ (Z.graph s) x.val = _ from (hc.comp (f:=fun y => (s y,y)) x.val hd).fderiv]
  rfl

theorem At.orthogonal (h : Z.At s x) {k : Ambient n} (hk : k ∈ Tangent x) :
    Z.metric (Z.normal s x.val) (fderiv ℝ (Z.graph s) x.val k) = 0 := by
  have hθ := (Z.positive _ h.height).ne'
  have hv := h.pos.ne'
  rw [normal,h.derivative,Z.pull _ h.height x _ _ _ ((Tangent x).smul_mem _ (grad_tangent _ _))
    _ hk,real_inner_smul_left,grad_apply _ _ hk]
  field_simp
  ring

theorem At.oriented (h : Z.At s x) :
    m.σ * Z.metric (Z.normal s x.val) (Z.radial (s x.val) x.val) = (Z.tilt s x.val)⁻¹ := by
  rw [normal,radial,Z.pull _ h.height x _ _ _ ((Tangent x).smul_mem _ (grad_tangent _ _))
    _ ((Tangent x).zero_mem),inner_zero_right,mul_zero,add_zero,mul_one,← mul_assoc]
  have hσ : m.σ * m.σ = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  rw [hσ,one_mul]

theorem At.unit (h : Z.At s x) : Z.metric (Z.normal s x.val) (Z.normal s x.val) = m.σ := by
  have hθ := (Z.positive _ h.height).ne'
  have hv := h.pos.ne'
  have hσ : m.σ ^ 2 = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  rw [normal,Z.pull _ h.height x _ _ _ ((Tangent x).smul_mem _ (grad_tangent _ _))
    _ ((Tangent x).smul_mem _ (grad_tangent _ _)),real_inner_smul_left,real_inner_smul_right]
  field_simp
  have he := h.tilt_sq
  unfold denom at he
  linear_combination -m.σ * he

theorem At.positive (h : Z.At s x) {k : Ambient n} (hk : k ∈ Tangent x) (hne : k ≠ 0) :
    0 < Z.metric (fderiv ℝ (Z.graph s) x.val k) (fderiv ℝ (Z.graph s) x.val k) := by
  have hp := h.spacelike
  have hk' : 0 < ⟪k,k⟫ := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hne) _
  have hθ := Z.positive _ h.height
  rw [h.derivative,Z.pull _ h.height x _ _ _ hk _ hk,← grad_apply _ _ hk]
  unfold denom at hp
  rcases (show m.σ = 1 ∨ m.σ = -1 from by cases m <;> simp [CurvedLaw.σ]) with hs | hs
  · rw [hs,one_mul]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (pow_pos hθ 2) hk')
  rw [hs] at hp ⊢
  nlinarith only [mul_pos hp hk',real_inner_mul_inner_self_le (grad s x.val) k]

theorem At.injective (h : Z.At s x) :
    InjOn (fderiv ℝ (Z.graph s) x.val) (Tangent x : Set (Ambient n)) := by
  intro k hk l hl he
  by_contra hn
  have hp := h.positive ((Tangent x).sub_mem hk hl) (sub_ne_zero.mpr hn)
  have hz := Z.pull _ h.height x 0 0 0 (Tangent x).zero_mem 0 (Tangent x).zero_mem
  rw [show ((0:ℝ),(0:Ambient n)) = 0 from rfl,map_zero] at hz
  simp at hz
  rw [map_sub,he,sub_self,hz] at hp
  exact lt_irrefl _ hp

theorem At.smooth_normal (h : Z.At (w t) x) (hw : ContDiffAt ℝ ∞ w.uncurry (t,x.val)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => Z.normal (w p.1) p.2) (t,x.val) := by
  let f := fun p : ℝ × Ambient n => (w.uncurry p,p.2)
  have hc := ((Z.smooth _ h.height x).fderiv_right (m:=∞) (by simp)).comp
    (f:=f) (t,x.val) (hw.prodMk contDiffAt_snd)
  have hθ := (Z.smoothθ _ h.height).comp (f:=w.uncurry) (t,x.val) hw
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => Z.tilt (w p.1) p.2) (t,x.val) :=
    ((smooth_denom (Z:=Z) hw h.height).sqrt h.spacelike.ne').div hθ
      (Z.positive _ h.height).ne'
  exact hc.clm_apply ((ht.inv h.pos.ne').prodMk ((contDiffAt_const.div (ht.mul (hθ.pow 2))
    (mul_ne_zero h.pos.ne' (pow_ne_zero 2 (Z.positive _ h.height).ne'))).smul (smooth_grad hw)))

end Geometry

end Polar

end ParabolicCurvature.Analysis
