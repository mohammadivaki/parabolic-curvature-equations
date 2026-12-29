import ParabolicCurvature.PolarElliptic
import ParabolicCurvature.PolarShape
import ParabolicCurvature.CurvedBarriers

/-! # The radial operator in the three space forms -/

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

/-- Extend the tangent projection away from the unit sphere. -/
def tangential (z : Point n) : Ambient n :=
  ⟪z.1.1,z.1.1⟫ • z.2 - ⟪z.1.1,z.2⟫ • z.1.1

theorem tangential_orthogonal (z : Point n) : ⟪z.1.1,tangential z⟫ = 0 := by
  rw [tangential,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem tangential_eq (hx : ‖z.1.1‖ = 1) (hp : ⟪z.1.1,z.2⟫ = 0) : tangential z = z.2 := by
  simp [tangential,hp,hx]

def den (m : CurvedLaw) (w : ℝ → ℝ) (z : Point n) :=
  w z.1.2.1 ^ 2 + m.σ * ⟪tangential z,tangential z⟫

def tilt (m : CurvedLaw) (w : ℝ → ℝ) (z : Point n) :=
  Real.sqrt (den m w z) / w z.1.2.1

def shape (m : CurvedLaw) (w d : ℝ → ℝ) (z : Point n) :=
  shapeJet m.σ (w z.1.2.1) (d z.1.2.1) (tilt m w z) (z.1,tangential z)

structure Warping (w d : ℝ → ℝ) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  interval : Convex ℝ J
  pos : ∀ r ∈ J, 0 < w r ∧ 0 < d r
  smooth : ∀ r ∈ J, ContDiffAt ℝ ∞ w r ∧ ContDiffAt ℝ ∞ d r

def base (m : CurvedLaw) (w : ℝ → ℝ) (J : Set ℝ) (n : ℕ) : Set (Point n) :=
  {z | z.1.1 ≠ 0 ∧ z.1.2.1 ∈ J ∧ 0 < den m w z}

def admissible (m : CurvedLaw) (w d : ℝ → ℝ) (J : Set ℝ) (n : ℕ) : Set (Point n) :=
  {z | z ∈ base m w J n ∧ shape m w d z ∈ rootDomain n}

structure RadialSource (m : CurvedLaw) (w : ℝ → ℝ) (J : Set ℝ) (f : Point n → ℝ) : Prop where
  pos : ∀ z ∈ base m w J n, 0 < f z
  smooth : ∀ z ∈ base m w J n, ContDiffAt ℝ ∞ f z
  constant : ∀ (x : Ambient n) (r : ℝ) (p : Ambient n) (A B : Endomorphism n),
    f ((x,r,A),p) = f ((x,r,B),p)

theorem tilt_pos (W : Warping w d J) (hz : z ∈ base m w J n) : 0 < tilt m w z :=
  div_pos (Real.sqrt_pos.mpr hz.2.2) (W.pos _ hz.2.1).1

theorem tilt_sq (W : Warping w d J) (hz : z ∈ base m w J n) :
    w z.1.2.1 ^ 2 * tilt m w z ^ 2 =
      w z.1.2.1 ^ 2 + m.σ * ⟪tangential z,tangential z⟫ := by
  rw [tilt,div_pow,Real.sq_sqrt hz.2.2.le,mul_div_cancel₀ _ (pow_ne_zero _ (W.pos _ hz.2.1).1.ne')]
  rfl

theorem tangent_smooth : ContDiff ℝ ∞ (tangential (n:=n)) := by
  have hx : ContDiff ℝ ∞ (fun z : Point n => z.1.1) := by fun_prop
  exact ((hx.inner ℝ hx).smul contDiff_snd).sub ((hx.inner ℝ contDiff_snd).smul hx)

theorem height_smooth (W : Warping w d J) (hr : z.1.2.1 ∈ J) :
    ContDiffAt ℝ ∞ (fun y : Point n => w y.1.2.1) z ∧
    ContDiffAt ℝ ∞ (fun y : Point n => d y.1.2.1) z := by
  have hc : ContDiffAt ℝ ∞ (fun y : Point n => y.1.2.1) z := by fun_prop
  exact ⟨(W.smooth _ hr).1.comp z hc,(W.smooth _ hr).2.comp z hc⟩

theorem den_smooth (W : Warping w d J) (hr : z.1.2.1 ∈ J) :
    ContDiffAt ℝ ∞ (den (n:=n) m w) z :=
  ((height_smooth W hr).1.pow 2).add (contDiffAt_const.mul
    (tangent_smooth.contDiffAt.inner ℝ tangent_smooth.contDiffAt))

theorem tilt_smooth (W : Warping w d J) (hz : z ∈ base m w J n) :
    ContDiffAt ℝ ∞ (tilt m w) z :=
  ((den_smooth W hz.2.1).sqrt hz.2.2.ne').div (height_smooth W hz.2.1).1
    (W.pos _ hz.2.1).1.ne'

theorem shape_smooth (W : Warping w d J) (hz : z ∈ base m w J n) :
    ContDiffAt ℝ ∞ (shape m w d) z := by
  obtain ⟨hw,hd⟩ := height_smooth W hz.2.1
  have hv := tilt_smooth W hz
  have hp := tangent_smooth (n:=n) |>.contDiffAt (x:=z)
  have hw' := (W.pos _ hz.2.1).1
  have hv' := tilt_pos W hz
  have he := factor_smooth m.σ hw hv hp hw' hv'
  have hb : ContDiffAt ℝ ∞ (fun y : Point n => secondMap m.σ (w y.1.2.1) (d y.1.2.1)
      (tilt m w y) y.1.2.1 (tangential y) y.1.2.2) z := by
    refine (hv.inv hv'.ne').smul (((hw.mul hd).smul contDiffAt_const |>.add ?_).sub ?_)
    · exact ((contDiffAt_const.mul hd).div hw hw'.ne').smul (smooth_rank hp)
    · fun_prop
  exact ((show ContDiffAt ℝ ∞ (fun y : Point n => y.1.1) z by fun_prop).prodMk
    (contDiffAt_const.prodMk (he.clm_comp (hb.clm_comp he)))).prodMk contDiffAt_const

theorem admissible_open (W : Warping w d J) : IsOpen (admissible m w d J n) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h₁ := (show Continuous (fun z : Point n => z.1.1) by fun_prop).continuousAt
    (isOpen_ne.mem_nhds hz.1.1)
  have h₂ := (show Continuous (fun z : Point n => z.1.2.1) by fun_prop).continuousAt
    (W.isOpen.mem_nhds hz.1.2.1)
  have h₃ := (den_smooth W (m:=m) hz.1.2.1).continuousAt (lt_mem_nhds hz.1.2.2)
  have h₄ := (shape_smooth W hz.1).continuousAt ((rootDomain_open n).mem_nhds hz.2)
  exact inter_mem (inter_mem (mem_map.mp h₁) (inter_mem (mem_map.mp h₂) (mem_map.mp h₃))) (mem_map.mp h₄)

end ParabolicCurvature.Analysis.Polar
