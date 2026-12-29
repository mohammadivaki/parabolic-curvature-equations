import ParabolicCurvature.PolarRadial
import ParabolicCurvature.CurvedShapePrincipal

/-! # Principal curvatures on graphs and at critical points -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open LabelFlow Continuation Space

variable {a b : ℝ} {Z : Geometry n m a b}

theorem tangential_data (s : Ambient n → ℝ) (x : Directions n) :
    tangential (data s x.val) = (data s x.val).2 :=
  tangential_eq (show ‖x.val‖ = 1 from mem_sphere_zero_iff_norm.mp x.prop)
    (by rw [Quadric.gradient_of_data]; exact grad_normal s x.val)

theorem radial_tilt (h : Assumption31i F) (W : Warping Z.θ d J)
    (H : RadialSource m Z.θ J f) : Z.Tilt (radial h W H) := by
  intro s _ x hz _
  have he := tilt_sq W (show data s x.val ∈ base m Z.θ J n from hz.1)
  rw [tangential_data,Quadric.gradient_of_data] at he
  exact he.symm

theorem radial_principal (h : Assumption31i F) (W : Warping Z.θ d J)
    (H : RadialSource m Z.θ J f) (Q : Quadric Z)
    (hd : ∀ r ∈ Icc a b, deriv Z.θ r = d r) : Z.Principal (radial h W H) := by
  apply Q.principal_of_data (radial_tilt h W H)
  intro s hs x hz hr z S
  have he : shape m Z.θ d z = S := by
    unfold shape
    rw [show tangential z = z.2 from tangential_data s x,Prod.mk.eta]
    dsimp only [S]
    rw [show deriv Z.θ z.1.2.1 = d z.1.2.1 from hd _ hr]
    rfl
  rw [← he]
  exact ⟨hz.2,rfl⟩

theorem flat_tilt (m : CurvedLaw) (W : Warping w d J) (hr : z.1.2.1 ∈ J) (hp : z.2 = 0) :
    tilt m w z = 1 ∧ 0 < den m w z := by
  have hw := (W.pos _ hr).1
  have ht : tangential z = 0 := by simp [tangential,hp]
  simp [tilt,den,ht,Real.sqrt_sq hw.le,hw.ne',sq_pos_of_pos hw]

theorem flat_form (m : CurvedLaw) (W : Warping w d J) (hr : z.1.2.1 ∈ J) (hp : z.2 = 0)
    (y : Directions n) :
    w z.1.2.1 ^ 2 * ⟪y.val,(shape m w d z).1.2.2 y.val⟫ =
      RadialEquation.polarForm m w d z y := by
  have hw := (W.pos _ hr).1
  have ht : tangential z = 0 := by simp [tangential,hp]
  have hy : ⟪y.val,y.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  simp only [shape,shapeJet,ht,(flat_tilt m W hr hp).1,shapeMap_inner,secondMap_inner,
    factor_zero,smul_apply,ContinuousLinearMap.id_apply,map_smul,real_inner_smul_left,
    real_inner_smul_right,inner_zero_left,hy,RadialEquation.polarForm]
  field_simp
  ring

theorem radial_critical (h : Assumption31i F) (W : Warping w d J)
    (H : RadialSource m w J f) (hin : Icc a b ⊆ J) (p : ℝ → Ambient n → ℝ)
    (hf : ∀ z ∈ base m w J n, ‖z.1.1‖ = 1 → z.2 = 0 → z.1.2.1 ∈ Icc a b →
      f z = p z.1.2.1 z.1.1) : (radial h W H).CriticalGeometry a b w d p := by
  refine ⟨⟨J,W.interval,hin,fun _ hz => hz.1.2.1,W.pos,?_⟩,?_,fun z hz => hf z hz.1⟩
  · intro z hx hp hr
    have hh : z.1.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
    have hw := sq_pos_of_pos (W.pos _ hr).1
    constructor
    · intro hz y hy
      rw [← flat_form m W hr hp]
      exact mul_pos hw (hz.2.2.2 y hy)
    · intro hz
      refine ⟨⟨hh,hr,(flat_tilt m W hr hp).2⟩,hh,one_pos,fun y hy => ?_⟩
      exact pos_of_mul_pos_right ((flat_form m W hr hp y).symm ▸ hz y hy) hw.le
  intro z hz hx hp i
  obtain ⟨_,_,e,he,hc⟩ := eigen_frame (show shape m w d z ∈ rootDomain n from hz.2)
  have he' : Newton.Frame z.1.1 e := by
    have hn : unitNormal (shape m w d z) = z.1.1 := by simp [unitNormal,shape,shapeJet,hx]
    rwa [hn] at he
  let y : Directions n := ⟨e i,mem_sphere_zero_iff_norm.mpr (by
    have hi := he.orth i i
    rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hi
    nlinarith [norm_nonneg (e i)])⟩
  refine ⟨y,he'.normal i,?_⟩
  have hi : ⟪e i,(shape m w d z).1.2.2 (e i)⟫ = eigen (shape m w d z) i := by
    have hh := congrArg (fun M => M i i) hc
    simp only [compression,Matrix.of_apply,Matrix.diagonal_apply_eq] at hh
    linarith
  rw [← flat_form m W hz.1.2.1 hp]
  exact congrArg (w z.1.2.1 ^ 2 * ·) hi.symm

end ParabolicCurvature.Analysis.Polar
