import ParabolicCurvature.PolarDualMap
import ParabolicCurvature.PolarSupportParameters

/-! # The dual support jet in the compact parameter space -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism projection)

namespace ParabolicCurvature.Analysis.Polar.JetParameters

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b ℓ L : ℝ} {w d : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}
    {κ : Fin n → ℝ} {g : Ambient n → ℝ}

def dual (d : ℝ → ℝ) (z : JetParameters m w n a b ℓ L × (Fin n → ℝ)) : Point n :=
  dualJet m.σ (w z.1.height) z.1.angle (z.1.dualHeight d) (z.1.supportHeight d)
    z.1.direction.val (z.1.dualDirection d) z.1.gradient z.1.frame z.2

variable (u : JetParameters m w n a b ℓ L)

theorem dual_mem (W : Warping w d J) (hJ : Icc a b ⊆ J) (hℓ : 0 < ℓ) (hκ : κ ∈ gammaPlus n) :
    dual d (u,κ) ∈ rootDomain n :=
  dualJet_mem (x:=u.direction) (y:=u.dualPoint W hJ)
    (W.pos _ (hJ u.height_mem)).1 (u.angle_pos hℓ) u.angle_sq
    (u.dualHeight_pos W hJ) (u.supportHeight_pos W hJ) (u.dualDirection_pos W hJ)
    u.gradient_mem u.principal_frame hκ

theorem dual_position (d : ℝ → ℝ) (κ : Fin n → ℝ) :
    (dual d (u,κ)).1.2.1 • (dual d (u,κ)).1.1 + (dual d (u,κ)).2 =
      (u.supportHeight d)⁻¹ • u.direction.val := by
  simp only [dual,dualJet,add_sub_cancel]

theorem continuous_dual (W : Warping w d J) (hJ : Icc a b ⊆ J) (hℓ : 0 < ℓ) :
    ContinuousOn (dual (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d)
      (univ ×ˢ gammaPlus n) := by
  intro z hz
  have hw : Continuous (fun t : JetParameters m w n a b ℓ L => w t.height) :=
    continuous_iff_continuousAt.mpr fun t =>
      (W.smooth _ (hJ t.height_mem)).1.continuousAt.comp continuous_height.continuousAt
  exact (dualJet_cont m.σ (hw.comp continuous_fst).continuousAt
    (continuous_angle.comp continuous_fst).continuousAt
    ((continuous_dualHeight W hJ).comp continuous_fst).continuousAt
    ((continuous_supportHeight W hJ).comp continuous_fst).continuousAt
    (continuous_subtypeVal.comp (continuous_direction.comp continuous_fst)).continuousAt
    ((continuous_dualDirection W hJ).comp continuous_fst).continuousAt
    ((continuous_gradient W hJ).comp continuous_fst).continuousAt
    (continuous_frame.comp continuous_fst).continuousAt continuous_snd.continuousAt
    (W.pos _ (hJ z.1.height_mem)).1 (z.1.angle_pos hℓ) (z.1.dualHeight_pos W hJ)
    (z.1.supportHeight_pos W hJ) (z.1.dualDirection_pos W hJ) hz.2).continuousWithinAt

theorem dual_data {f : Ambient n → ℝ} {x y : Directions n} {H : Endomorphism n}
    (W : Warping w d J) (hJ : Icc a b ⊆ J) (hf : Newton.Smooth f)
    (hz : data f x.val ∈ admissible m w d J n)
    (hx : u.direction = x) (hr : u.height = f x.val)
    (ht : u.angle = tilt m w (data f x.val)) (hp : u.gradient = (data f x.val).2)
    (he : compression (shape m w d (data f x.val)) u.frame = Matrix.diagonal κ)
    (hκ : κ ∈ gammaPlus n)
    (hy : u.dualDirection d = y.val) (hg : g y.val = u.dualHeight d)
    (hg' : g y.val • y.val + (data g y.val).2 = (u.supportHeight d)⁻¹ • x.val)
    (hH : ∀ a ∈ Tangent x, H a = (tilt m w (data f x.val)/w (f x.val)^2) •
      secondMap m.σ (w (f x.val)) (d (f x.val)) (tilt m w (data f x.val)) (f x.val)
        (data f x.val).2 (data f x.val).1.2.2 a)
    (hdual : ∀ a ∈ Tangent x, (u.supportHeight d * g y.val) •
      projection x.val ((Short.state g y.val).2.2 (projection y.val (H a))) = a) :
    dual d (u,κ) = data g y.val := by
  have hw : 0 < w (f x.val) := (W.pos _ hz.1.2.1).1
  have hv := tilt_pos W hz.1
  have hv' := tilt_sq W hz.1
  rw [tangential_data] at hv'
  have hxy := u.dualDirection_pos W hJ
  rw [hx,hy] at hxy
  have hfr := u.principal_frame
  rw [hx] at hfr
  rw [shape_data] at he
  rw [hg] at hg' hdual
  have hn := inverseShape_eigen hw hv hv' (slope_mem f x) hH hdual hfr hκ
    (shapeMap_data_eigen hf hfr he)
  simp only [dual,hx,hr,ht,hp,hy]
  exact dualJet_data hw hv hv' (u.dualHeight_pos W hJ) (u.supportHeight_pos W hJ)
    hxy (slope_mem f x) hfr hn hg hg'

end ParabolicCurvature.Analysis.Polar.JetParameters
