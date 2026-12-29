import ParabolicCurvature.QuadLaw

/-! # Agreement of the shape, speed and support on overlapping charts -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Patch
variable {Q : Model Z} (P : Patch Q R u t x)


theorem past_near {J : FrameSpace n → Prop} (ht : t ∈ Ioc 0 T)
    (h : ∀ᶠ y in 𝓝 (t,(0 : Coord n)), y.1 ∈ Icc 0 T → J y) : P.chart.InPast J := by
  let c := P.chart
  have hc (v : FrameSpace n) : Tendsto (fun r : ℝ => c.z + r • v) (𝓝 0) (𝓝 c.z) := by
    have hh : Continuous (fun r : ℝ => c.z + r • v) := by fun_prop
    simpa only [zero_smul,add_zero] using hh.tendsto 0
  have hz : ∀ᶠ y in 𝓝 c.z, y.1 ∈ Icc 0 T → J y := h
  constructor
  · filter_upwards [((hc (-c.t)).eventually hz).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr h₁ h₂
    apply hr
    change t + r * (-(1:ℝ)) ∈ Icc 0 T
    have hpos : 0 < r := h₂
    constructor <;> linarith [ht.2]
  intro i
  filter_upwards [(hc (c.e i)).eventually hz] with r hr
  apply hr
  change t + r * 0 ∈ Icc 0 T
  simpa using Ioc_subset_Icc_self ht

def next (z : Cylinder n t) (P : Patch Q R u z.1 z.2) (y : FrameSpace n) : Cylinder n t :=
  if h : y.1 ∈ Icc 0 t then (⟨y.1,h⟩,P.label y) else z

variable {φ : Args (Ambient (n+1)) → ℝ} {g : Coord n → ℝ}

structure Overlap (hF : Assumption31i F) (ht : Z.Tilt R)
    (hκ : Z.Principal R) (hg : SpectralLift F g) (h : ChartData Q R φ)
    (z : Cylinder n t) (P : Patch Q R u z.1 z.2)
    (w : Cylinder n t) (W : Patch Q R u w.1 w.2) (y : FrameSpace n) : Prop where
  trace : traceB P.inv y = traceB W.inv W.chart.z
  theta : P.radial.theta y = W.radial.theta W.chart.z
  ratio : ∀ i, ∃ j, P.chart.h i i y / P.chart.g i i y ≤ W.chart.κ j
  support : P.radial.s y = W.radial.s W.chart.z
  time : y.1 = w.1
  speed : velocity (P.datum h) (P.curvature hF ht hκ hg) y =
    velocity (W.datum h) (W.curvature hF ht hκ hg) W.chart.z

theorem overlap (hF : Assumption31i F) (ht : Z.Tilt R)
    (hκ : Z.Principal R) (hg : SpectralLift F g) (h : ChartData Q R φ)
    (P : ∀ z : Cylinder n t, Patch Q R u z.1 z.2) (z : Cylinder n t) (hz : 0 < (z.1:ℝ)) :
    (P z).chart.InPast fun y =>
      Overlap hF ht hκ hg h z (P z) (next z (P z) y) (P (next z (P z) y)) y := by
  apply (P z).past_near (T:=t) ⟨hz,z.1.prop.2⟩
  filter_upwards [(P z).law,(P z).change ht hκ,(P z).speed_eq hF ht hκ hg h] with y hy hc hs
  intro hi
  let w := next z (P z) y
  have ht' : y.1 = (w.1:ℝ) := by simp only [w,next,dite_eq_left hi]
  have hx : (P z).label y = w.2 := by simp only [w,next,dite_eq_left hi]
  have he : sliceTime z.1 y.1 = (w.1:ℝ) := (ite_eq_right hz.ne').trans ht'
  have hX : (P z).X y = (P w).X (w.1,0) := by rw [hy.2.1,hx,he,(P w).position]
  have hN : (P z).N y = (P w).N (w.1,0) := by rw [hy.2.2,hx,he,(P w).normal]
  obtain ⟨_,_,_,htr,hr⟩ := hc.2.2
  rw [hx,he] at htr hr hs
  have hθ : (P z).radial.theta y = (P w).radial.theta (w.1,0) := by
    rw [theta,theta,hX]
  refine ⟨htr.trans ((P w).inverse ht |>.trace_eq ((P w).frame ht hκ)).symm,
    hθ,hr,?_,ht',?_⟩
  · change m.σ * Q.B (_ + _ • (P z).X y) ((P z).N y) =
      m.σ * Q.B (_ + _ • (P w).X (w.1,0)) ((P w).N (w.1,0))
    rw [hX,hN,hθ]
    rfl
  have hv := ((P w).speed_eq hF ht hκ hg h).self_of_nhds
  rw [center,GraphPatch.slice_self] at hv
  exact hs.trans hv.symm

end Patch

end ParabolicCurvature.Analysis.Polar
