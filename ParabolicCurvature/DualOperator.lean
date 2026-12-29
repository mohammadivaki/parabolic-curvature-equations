import ParabolicCurvature.DualConcave
import ParabolicCurvature.PolarPull

/-! # The speed of the dual flow in projective coordinates -/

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

variable {m : CurvedLaw} {w d χ : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open Short (projection)

def dualShape (m : CurvedLaw) (w χ : ℝ → ℝ) (z : Point n) :=
  let Z := pull m w χ z
  responseJet m.σ (w Z.1.2.1) (tilt m w Z) z.1.2.1 ‖Y z‖⁻¹ Z.1.1 (unitNormal z) Z.2 z.1.2.2

def dualDomain (m : CurvedLaw) (w d χ : ℝ → ℝ) (J : Set ℝ) (n : ℕ) :=
  {z : Point n | z ∈ pullBase m w d χ J n ∧ dualShape m w χ z ∈ rootDomain n}

def multiplier (m : CurvedLaw) (w χ : ℝ → ℝ) (z : Point n) :=
  let Z := pull m w χ z
  z.1.2.1 / (‖Y z‖⁻¹ * w Z.1.2.1 ^ 2) * tilt m w Z

def dualSpeed (F : (Fin n → ℝ) → ℝ) (m : CurvedLaw) (w χ : ℝ → ℝ) (f : Point n → ℝ)
    (z : Point n) :=
  multiplier m w χ z * (evalShape (inverseCurvature F) (dualShape m w χ z) - (f (pull m w χ z))⁻¹)

theorem multiplier_pos (W : Warping w d J) (hz : z ∈ pullBase m w d χ J n) :
    0 < multiplier m w χ z := by
  have ht := hz.2.2.2.2
  exact mul_pos (div_pos hz.2.1 (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hz.2.2.1))
    (sq_pos_of_pos (W.pos _ ht.2.1).1))) (tilt_pos W ht)

theorem proj_smooth {p : Point n → Ambient n} (hp : ContDiffAt ℝ ∞ p z) :
    ContDiffAt ℝ ∞ (fun q => projection (p q)) z :=
  contDiffAt_const.sub (smooth_rank hp)

theorem dualShape_smooth (W : Warping w d J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hz : z ∈ pullBase m w d χ J n) :
    ContDiffAt ℝ ∞ (dualShape m w χ) z ∧ ContDiffAt ℝ ∞ (multiplier m w χ) z := by
  have ht := hz.2.2.2.2
  have hZ := pull_smooth W hχ hz
  have hv := (tilt_smooth W ht).comp z hZ
  have hw := (height_smooth W ht.2.1).1.comp z hZ
  have hw' := (W.pos _ ht.2.1).1
  have hh := ((Y_smooth hz.1).norm ℝ hz.2.2.1).inv (norm_ne_zero_iff.mpr hz.2.2.1)
  have he := unfactor_smooth m.σ hw hv hZ.snd hw' (tilt_pos W ht)
  have hS : ContDiffAt ℝ ∞ (fun z : Point n => z.1.2.1) z := by fun_prop
  have hA : ContDiffAt ℝ ∞ (fun z : Point n => z.1.2.2) z := by fun_prop
  have hx := proj_smooth hZ.fst.fst
  have hy := proj_smooth (normal_smooth hz.1)
  constructor
  · have hc := ((hS.mul hh).mul hv).div (hw.pow 2) (pow_ne_zero _ hw'.ne')
    have hb := hc.smul (he.clm_comp (hx.clm_comp
      (hA.clm_comp (hy.clm_comp (hx.clm_comp he)))))
    exact (hZ.fst.fst.prodMk (contDiffAt_const.prodMk hb)).prodMk contDiffAt_const
  exact (hS.div (hh.mul (hw.pow 2)) (mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr hz.2.2.1)) (pow_ne_zero _ hw'.ne'))).mul hv

theorem dual_open (W : Warping w d J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hOpen : IsOpen (ratio w d '' J)) : IsOpen (dualDomain m w d χ J n) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  exact inter_mem ((pullBase_open W hχ hOpen).mem_nhds hz.1)
    (mem_map.mp ((dualShape_smooth W hχ hz.1).1.continuousAt ((rootDomain_open n).mem_nhds hz.2)))

theorem dual_smooth (hF : Assumption31i F) (W : Warping w d J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (H : RadialSource m w J f) (hz : z ∈ dualDomain m w d χ J n) :
    ContDiffAt ℝ ∞ (dualSpeed F m w χ f) z := by
  obtain ⟨hs,hv⟩ := dualShape_smooth W hχ hz.1
  have ht := hz.1.2.2.2.2
  exact hv.mul (((inverse_regular hF hz.2).1.comp z hs).sub
    (((H.smooth _ ht).comp z (pull_smooth W hχ hz.1)).inv (H.pos _ ht).ne'))

end ParabolicCurvature.Analysis.Polar
