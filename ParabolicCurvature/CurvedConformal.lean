import ParabolicCurvature.CurvedLabelLimit
import ParabolicCurvature.PolarRecoveryRay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Conformal radial coordinates for the angular chord estimate -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space InnerProductSpace

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u w : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open MeasureTheory

namespace Geometry

def conformal (Z : Geometry n m a b) (r : ℝ) :=
  ∫ ρ in a..r, (Z.θ ρ)⁻¹

variable {r : ℝ}

theorem conformal_derivative (Z : Geometry n m a b) (hr : r ∈ Icc a b) :
    ∀ᶠ q in 𝓝 r, HasDerivAt Z.conformal (Z.θ q)⁻¹ q := by
  let f := fun y => (Z.θ y)⁻¹
  have hs (y) (hy : y ∈ Icc a b) : ContDiffAt ℝ ∞ f y :=
    (Z.smoothθ _ hy).inv (Z.positive _ hy).ne'
  have hi : IntervalIntegrable f volume a r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.1]
    exact fun y hy => (hs y ⟨hy.1,hy.2.trans hr.2⟩).continuousAt.continuousWithinAt
  have hh : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 0 f y :=
    ((hs _ hr).of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hh
  have hc : ContinuousOn f (Metric.ball r δ) :=
    fun _ hy => (h hy).continuousAt.continuousWithinAt
  filter_upwards [ball_mem_nhds r hδ] with q hq
  have hq' : ContinuousOn f (uIcc r q) := hc.mono
    ((convex_ball r δ).ordConnected.uIcc_subset (mem_ball_self hδ) hq)
  exact intervalIntegral.integral_hasDerivAt_right (hi.trans hq'.intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_ball hc q hq) (h hq).continuousAt

theorem conformal_smooth (Z : Geometry n m a b) (hr : r ∈ Icc a b) :
    ContDiffAt ℝ ∞ Z.conformal r := by
  refine contDiffAt_infty.mpr ?_
  intro k
  suffices hh : ContDiffAt ℝ ((k : WithTop ℕ∞) + 1) Z.conformal r from
    hh.of_le (le_self_add)
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun y => (Z.θ y)⁻¹ • ContinuousLinearMap.id ℝ ℝ,?_,?_⟩
  · exact ⟨_,Z.conformal_derivative hr,fun y hy => by
      convert hy.hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro z
      simp [mul_comm]⟩
  exact (((Z.smoothθ _ hr).inv (Z.positive _ hr).ne').of_le (by simp)).smul contDiffAt_const

def height (Z : Geometry n m a b) (s : Ambient n → ℝ) :=
  Z.conformal ∘ s

theorem height_smooth (Z : Geometry n m a b) (hs : Newton.Smooth s)
    (hr : s x.val ∈ Icc a b) : ContDiffAt ℝ ∞ (Z.height s) x.val :=
  (Z.conformal_smooth hr).comp x.val (hs x)

theorem height_linear (Z : Geometry n m a b) (hs : Newton.Smooth s)
    (hr : s x.val ∈ Icc a b) :
    fderiv ℝ (Z.height s) x.val = (Z.θ (s x.val))⁻¹ • fderiv ℝ s x.val := by
  rw [height,fderiv_comp _ (Z.conformal_smooth hr |>.differentiableAt (by simp))
    ((hs x).differentiableAt (by simp)),(Z.conformal_derivative hr).self_of_nhds.hasFDerivAt.fderiv]
  ext v
  simp [mul_comm]

end Geometry

end ParabolicCurvature.Analysis.Polar
