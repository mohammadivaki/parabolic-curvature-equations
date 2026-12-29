import ParabolicCurvature.QuadChart
import ParabolicCurvature.EuclideanTheorems

/-! # The speed in a principal chart and the speed in polar coordinates -/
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

open RadialEquation

def outer : CurvedLaw → ℝ → ℝ
  | .deSitterPower => id
  | _ => fun r => -r⁻¹

theorem outer_smooth (m : CurvedLaw) (r : ℝ) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (outer m) r := by
  cases m with
  | riemannian | deSitter => exact (contDiffAt_id.inv hr.ne').neg
  | deSitterPower => exact contDiffAt_id

theorem outer_eq (m : CurvedLaw) (f F : ℝ) :
    chartDatum m f - outer m F = m.law.speed F f := by
  cases m <;> simp only [outer,chartDatum,CurvedLaw.law,Law.speed,id_eq] <;> ring

def Model.args (Q : Model Z) (s : Ambient n → ℝ) (x : Directions n) :
    Args (Ambient (n+1)) :=
  (-(Q.μ * axial (Z.normal s x.val)),Z.graph s x.val,Z.normal s x.val)

structure LawAt (φ : Args (Ambient (n+1)) → ℝ) (z : Args (Ambient (n+1))) : Prop where
  smooth : ContDiffAt ℝ ∞ φ z
  degreeX : ∀ᶠ c in 𝓝 (1:ℝ), φ (z.1,c • z.2.1,z.2.2) = φ z
  degreeN : ∀ᶠ c in 𝓝 (1:ℝ), φ (z.1,z.2.1,c • z.2.2) = φ z

def ChartData (Q : Model Z) (R : RadialEquation F m) (φ : Args (Ambient (n+1)) → ℝ) : Prop :=
  ∀ s x, LocalData Z R s x → LawAt φ (Q.args s x) ∧
    φ (Q.args s x) = chartDatum m (R.f (data s x.val))

namespace Patch
variable {Q : Model Z} (P : Patch Q R u t x) {φ : Args (Ambient (n+1)) → ℝ}

theorem args_center : args P.radial P.chart.z = Q.args (u t) x :=
  P.data_eq P.position P.normal

theorem law_at (h : ChartData Q R φ) : LawAt φ (args P.radial P.chart.z) := by
  rw [P.args_center]; exact (h _ _ P.center_data).1

def datum (h : ChartData Q R φ) : Datum P.radial where
  φ := φ
  smooth := (P.law_at h).smooth
  degreeX _ := (P.law_at h).degreeX
  degreeN := (P.law_at h).degreeN

theorem convex : P.chart.κ ∈ gammaPlus n := R.convex _ P.center_data.admissible

variable {g : Coord n → ℝ} (hF : Assumption31i F) (ht : Z.Tilt R)
    (hκ : Z.Principal R) (hg : SpectralLift F g)

def curvature : Curvature P.chart :=
  hg.curvature hF (P.frame ht hκ) P.convex (outer m) (outer_smooth m)

theorem speed_eq (h : ChartData Q R φ) :
    ∀ᶠ y in 𝓝 (t,(0 : Coord n)),
      velocity (P.datum h) (P.curvature hF ht hκ hg) y =
        R.residual (data (u (sliceTime t y.1)) (P.label y).val) := by
  filter_upwards [P.law,P.change ht hκ] with y hy hc
  obtain ⟨U,hU,hA,_⟩ := hc.2.2
  have he : (P.curvature hF ht hκ hg).value y =
      F (R.curvature u (sliceTime t y.1) (P.label y)) :=
    hg.mixed_similarity _ (R.convex _ hy.1.admissible) _ U hU hA
  have ha : args P.radial y = Q.args (u (sliceTime t y.1)) (P.label y) :=
    P.data_eq hy.2.1 hy.2.2
  change φ (args P.radial y) - outer m ((P.curvature hF ht hκ hg).value y) = _
  rw [ha,(h _ _ hy.1).2,he,outer_eq]
  rfl

theorem motion_law (h : ChartData Q R φ) (hp : 0 < t) :
    P.chart.Motion (velocity (P.datum h) (P.curvature hF ht hκ hg)) := by
  have hf := P.frame ht hκ
  refine ⟨hf,((P.datum h).reg hf).sub ((P.curvature hF ht hκ hg).speed_reg hf),?_⟩
  change D (1,0) P.X =ᶠ[𝓝 (t,0)] fun y =>
    m.σ • (velocity (P.datum h) (P.curvature hF ht hκ hg) y • P.N y)
  filter_upwards [P.motion hp,P.speed_eq hF ht hκ hg h] with y hy he
  rw [hy,he,sliceTime,ite_eq_right hp.ne',mul_smul]


end Patch

end ParabolicCurvature.Analysis.Polar
