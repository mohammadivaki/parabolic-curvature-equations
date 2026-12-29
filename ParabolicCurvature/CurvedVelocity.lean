import ParabolicCurvature.CurvedGraph

/-! # Cancellation of the tangential velocity

Along the angular trajectories the radial velocity is σ (ϕ − Φ) / v.
Together the two components give precisely (1.4).
-/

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


variable {Z : Geometry n m a b}

theorem Geometry.At.cancel (h : Z.At (w t) x) {d : ℝ}
    (hd : dt w t x.val = m.σ * (Z.tilt (w t) x.val * d)) :
    (dt w t x.val + dx w t x.val (Z.angular w t x.val),Z.angular w t x.val) =
      (m.σ * d) • ((Z.tilt (w t) x.val)⁻¹,
        (-m.σ / (Z.tilt (w t) x.val * Z.θ (w t x.val)^2)) • grad (w t) x.val) := by
  have hv := h.pos.ne'
  have hθ := (Z.positive _ h.height).ne'
  apply Prod.ext
  · simp only [Prod.smul_fst,smul_eq_mul,Geometry.angular,dx,map_smul,hd]
    rw [← grad_apply _ _ (grad_tangent _ _),← h.tilt_sq]
    have he := h.tilt_sq
    unfold Geometry.denom at he
    field_simp
    linear_combination m.σ * d * he
  simp only [Prod.smul_snd,Geometry.angular,hd,smul_smul]
  rw [← h.tilt_sq]
  congr 1
  field_simp

theorem Geometry.At.along (h : Z.At (w t) x) {d : ℝ}
    (hs : ContDiffAt ℝ ∞ w.uncurry (t,x.val))
    (hd : dt w t x.val = m.σ * (Z.tilt (w t) x.val * d))
    {γ : ℝ → Ambient n} (he : γ t = x.val)
    (hγ : HasDerivAt γ (Z.angular w t x.val) t) :
    HasDerivAt (fun r => Z.graph (w r) (γ r)) ((m.σ * d) • Z.normal (w t) x.val) t := by
  have hu := hs.differentiableAt (by simp)
  have hf : HasFDerivAt w.uncurry (fderiv ℝ w.uncurry (t,x.val)) (t,γ t) := by
    rw [he]; exact hu.hasFDerivAt
  have hw : HasDerivAt (fun r => w r (γ r))
      (dt w t x.val + dx w t x.val (Z.angular w t x.val)) t := by
    apply (hf.comp_hasDerivAt (f:=fun r => (r,γ r)) t ((hasDerivAt_id' t).prodMk hγ)).congr_deriv
    rw [has_dx hu,dt,← map_add]
    simp
  have hc : HasFDerivAt Z.chart (fderiv ℝ Z.chart (w t x.val,x.val)) (w t (γ t),γ t) := by
    rw [he]
    exact ((Z.smooth _ h.height x).differentiableAt (by simp)).hasFDerivAt
  apply (hc.comp_hasDerivAt (f:=fun r => (w r (γ r),γ r)) t (hw.prodMk hγ)).congr_deriv
  rw [h.cancel hd,map_smul]
  rfl

/-- Smooth extensions at the ends of the interval are used only for the
construction of angular trajectories. -/
structure Path (Z : Geometry n m a b) (R : RadialEquation F m) (I : Set ℝ)
    (u w : ℝ → Ambient n → ℝ) : Prop where
  smooth : SmoothAlong w I
  agrees : EqOn w u I
  height : ∀ t ∈ I, ∀ x : Directions n, u t x.val ∈ Icc a b
  admissible : ∀ t ∈ I, ∀ x : Directions n, data (u t) x.val ∈ R.Ω
  tilt : Z.Tilt R
  speed : ∀ t ∈ I, ∀ x : Directions n, dt w t x.val = R.G (data (u t) x.val)

namespace Path

theorem smooth_slice (H : Path Z R I u w) (ht : t ∈ I) : Newton.Smooth (w t) :=
  fun x => (H.smooth t ht x).comp (f:=fun y => (t,y)) x.val
    (contDiffAt_const.prodMk contDiffAt_id)

theorem denom (H : Path Z R I u w) (ht : t ∈ I) (x : Directions n) :
    Z.denom (w t) x.val = Z.θ (w t x.val) ^ 2 * R.v (data (u t) x.val) ^ 2 := by
  have hc : Newton.Smooth (u t) := (H.agrees ht) ▸ H.smooth_slice ht
  rw [H.agrees ht]
  exact H.tilt _ hc _ (H.admissible t ht x) (H.height t ht x)

theorem regular (H : Path Z R I u w) (ht : t ∈ I) (x : Directions n) :
    Z.At (w t) x := by
  have hh : w t x.val ∈ Icc a b := by rw [H.agrees ht]; exact H.height t ht x
  refine ⟨hh,H.smooth_slice ht x,?_⟩
  rw [H.denom ht x]
  exact mul_pos (pow_pos (Z.positive _ hh) _) (pow_pos (R.tilt _ (H.admissible t ht x)) _)

theorem tilt_eq (H : Path Z R I u w) (ht : t ∈ I) (x : Directions n) :
    Z.tilt (w t) x.val = R.v (data (u t) x.val) := by
  have hh := H.regular ht x
  rw [← sq_eq_sq₀ hh.pos.le (R.tilt _ (H.admissible t ht x)).le]
  exact mul_left_cancel₀ (pow_ne_zero 2 (Z.positive _ hh.height).ne')
    (hh.tilt_sq.trans (H.denom ht x))

theorem tangent (H : Path Z R I u w) : Tangential I (Z.angular w) :=
  angular_tangent Z H.smooth (fun _ ht x => (H.regular ht x).height)
    (fun _ ht x => (H.regular ht x).spacelike)

theorem along (H : Path Z R I u w) (ht : t ∈ I) {γ : ℝ → Ambient n}
    (he : γ t = x.val) (hγ : HasDerivAt γ (Z.angular w t x.val) t) :
    HasDerivAt (fun r => Z.graph (w r) (γ r))
      ((m.σ * R.residual (data (u t) x.val)) • Z.normal (w t) x.val) t := by
  apply (H.regular ht x).along (H.smooth t ht x) _ he hγ
  rw [H.speed t ht,R.equation _ (H.admissible t ht x),H.tilt_eq ht]
  rfl

end Path

end Polar

end ParabolicCurvature.Analysis
