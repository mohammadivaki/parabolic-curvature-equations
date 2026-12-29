import ParabolicCurvature.PolarDualJet
import ParabolicCurvature.PolarProjective
import ParabolicCurvature.DualSupportStrict

/-! # The polar support parametrization of actual graph jets -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism projection)

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b ℓ L : ℝ} {w d : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}
    {κ : Fin n → ℝ} {f g : Ambient n → ℝ} {x y : Directions n}

theorem ratio_strict_support (W : Projective m w d J) (hf : Newton.Smooth f)
    (hz : ∀ x : Directions n, data f x.val ∈ admissible m w d J n) :
    DualSupport.Strict (ratio w d ∘ f) :=
  ⟨fun x => (W.smooth_ratio (hz x).1.2.1).comp x.val (hf x),fun x => ratio_strict W hf (hz x)⟩

theorem supportGauss (g : Ambient n → ℝ) (x : Directions n) :
    g x.val • x.val + (data g x.val).2 = inverseGauss g x.val := by
  rw [Quadric.gradient_of_data,grad,real_inner_self_eq_norm_sq,unit_norm,one_pow,one_smul]
  rfl

theorem ratio_state (W : Projective m w d J) (hf : Newton.Smooth f)
    (hz : data f x.val ∈ admissible m w d J n) (k : Ambient n) (hk : k ∈ Tangent x) :
    (Short.state (ratio w d ∘ f) x.val).2.2 k =
    (tilt m w (data f x.val)/w (f x.val)^2) •
      secondMap m.σ (w (f x.val)) (d (f x.val)) (tilt m w (data f x.val)) (f x.val)
        (data f x.val).2 (data f x.val).1.2.2 k :=
  secondMap_state (ratio_form W hf (x:=x) hz.1.2.1 (tilt_pos W.toWarping hz.1)) hk


theorem inverseShape_ratio (W : Projective m w d J) (hf : Newton.Smooth f)
    (hz : ∀ x : Directions n, data f x.val ∈ admissible m w d J n)
    {e : Fin n → Ambient n} (he : Newton.Frame x.val e)
    (hd : compression (shape m w d (data f x.val)) e = Matrix.diagonal κ)
    (hκ : κ ∈ gammaPlus n) :
    let h := ratio w d ∘ f
    let y := DualSupport.ray h x
    let s := DualSupport.dual h
    compression (inverseShapeJet m.σ (w (f x.val)) (tilt m w (data f x.val))
      (s y.val) (h x.val) x.val y.val (data f x.val).2 (Short.state s y.val).2.2) e =
        Matrix.diagonal (fun i => (κ i)⁻¹) := by
  intro h y s
  have H := ratio_strict_support W hf hz
  have hw : 0 < w (f x.val) := (W.pos _ (hz x).1.2.1).1
  have hv := tilt_pos W.toWarping (hz x).1
  have hv' := tilt_sq W.toWarping (hz x).1
  rw [tangential_data] at hv'
  rw [shape_data] at hd
  exact inverseShape_diagonal (y:=y) (h:=h x.val) (s:=s y.val) (A:=(Short.state s y.val).2.2)
    hw hv hv' (slope_mem f x) (ratio_state W hf (hz x))
    (fun _ ha => H.composition x (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha))
    he hκ (shapeMap_data_eigen hf he hd)

namespace JetParameters

variable (u : JetParameters m w n a b ℓ L)

theorem supportPosition_ratio (W : Projective m w d J) (hf : Newton.Smooth f)
    (hz : data f x.val ∈ admissible m w d J n)
    (hx : u.direction = x) (hr : u.height = f x.val) (hp : u.gradient = (data f x.val).2) :
    u.supportPosition d = inverseGauss (ratio w d ∘ f) x.val := by
  rw [← supportGauss,ratio_gradient W hf (x:=x) hz.1.2.1,supportPosition,supportHeight,
    supportGradient,hx,hr,hp]
  rfl

theorem dualDirection_ray (W : Projective m w d J) (hf : Newton.Smooth f)
    (hz : data f x.val ∈ admissible m w d J n)
    (H : DualSupport.Strict (ratio w d ∘ f))
    (hx : u.direction = x) (hr : u.height = f x.val) (hp : u.gradient = (data f x.val).2) :
    u.dualDirection d = (DualSupport.ray (ratio w d ∘ f) x).val := by
  rw [dualDirection,dualHeight,u.supportPosition_ratio W hf hz hx hr hp,H.angle]
  rfl

theorem dualHeight_value (W : Projective m w d J) (hf : Newton.Smooth f)
    (hz : data f x.val ∈ admissible m w d J n)
    (H : DualSupport.Strict (ratio w d ∘ f))
    (hx : u.direction = x) (hr : u.height = f x.val) (hp : u.gradient = (data f x.val).2) :
    DualSupport.dual (ratio w d ∘ f) (DualSupport.ray (ratio w d ∘ f) x).val =
      u.dualHeight d := by
  rw [dualHeight,u.supportPosition_ratio W hf hz hx hr hp,H.value]

theorem dual_ratio (W : Projective m w d J) (hJ : Icc a b ⊆ J) (hf : Newton.Smooth f)
    (hz : ∀ x : Directions n, data f x.val ∈ admissible m w d J n)
    (hx : u.direction = x) (hr : u.height = f x.val)
    (ht : u.angle = tilt m w (data f x.val)) (hp : u.gradient = (data f x.val).2)
    (he : compression (shape m w d (data f x.val)) u.frame = Matrix.diagonal κ)
    (hκ : κ ∈ gammaPlus n) :
    dual d (u,κ) =
      data (DualSupport.dual (ratio w d ∘ f)) (DualSupport.ray (ratio w d ∘ f) x).val := by
  have H := ratio_strict_support W hf hz
  have h₀ : u.supportHeight d = (ratio w d ∘ f) x.val := by rw [supportHeight,hr]; rfl
  refine u.dual_data W.toWarping hJ hf (hz x) hx hr ht hp he hκ
    (u.dualDirection_ray W hf (hz x) H hx hr hp) (u.dualHeight_value W hf (hz x) H hx hr hp)
    ?_ (ratio_state W hf (hz x)) ?_
  · rw [supportGauss,H.position,h₀]
  · intro a ha
    rw [h₀]
    exact H.composition x (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha)

theorem dual_coordinates (W : Projective m w d J) (hJ : Icc a b ⊆ J) (hf : Newton.Smooth f)
    (hr : ∀ x : Directions n, f x.val ∈ Icc a b)
    (hz : ∀ x : Directions n, data f x.val ∈ admissible m w d J n)
    (ht : ∀ x : Directions n, tilt m w (data f x.val) ∈ Icc ℓ L) (y : Directions n) :
    ∃ (u : JetParameters m w n a b ℓ L) (x : Directions n),
      dual d (u,eigen (shape m w d (data f x.val))) =
        data (DualSupport.dual (ratio w d ∘ f)) y.val := by
  obtain ⟨x,rfl⟩ := (ratio_strict_support W hf hz).bijective.2 y
  obtain ⟨u,hx,hr',ht',hp,he,_⟩ := data_parameters W.toWarping hf (hr x) (hz x) (ht x)
  exact ⟨u,x,u.dual_ratio W hJ hf hz hx hr' ht' hp he (eigen_frame (hz x).2).1⟩

end JetParameters

end ParabolicCurvature.Analysis.Polar
