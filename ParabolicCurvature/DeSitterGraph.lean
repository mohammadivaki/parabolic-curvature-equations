import ParabolicCurvature.CurvedQuadrics
import ParabolicCurvature.DeSitterSurface

/-! # The future normal of a spacelike radial graph -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution
open RoundSphere (pole equator)

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace Analysis

variable {m : CurvedLaw} {R : RadialEquation F m}
    {s : Ambient n → ℝ} {x : Directions n}

namespace Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

/-- The angular parametrization is smooth at the stationary height.
The extension in the auxiliary variable is constant. -/
theorem Geometry.At.smooth_stationary_normal {Z : Geometry n m a b}
    (h : Z.At s x) : ContDiffAt ℝ ∞ (Z.normal s) x.val := by
  have hh : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => Z.normal s p.2) (0,x.val) :=
    Geometry.At.smooth_normal (w:=fun _ => s) h
      (h.smooth.comp (f:=Prod.snd) (0,x.val) contDiffAt_snd)
  exact hh.comp (f:=fun y => ((0:ℝ),y)) x.val (contDiffAt_const.prodMk contDiffAt_id)

theorem Geometry.At.of_jet {Z : Geometry n m a b} (ht : Z.Tilt R)
    (hs : Newton.Smooth s) (hz : data s x.val ∈ R.Ω) (hr : s x.val ∈ Icc a b) :
    Z.At s x := by
  refine ⟨hr,hs x,?_⟩
  rw [ht s hs x hz hr]
  exact mul_pos (pow_pos (Z.positive _ hr) _) (pow_pos (R.tilt _ hz) _)

theorem Geometry.At.tilt_eq {Z : Geometry n m a b} (ht : Z.Tilt R)
    (hs : Newton.Smooth s) (hz : data s x.val ∈ R.Ω) (hr : s x.val ∈ Icc a b) :
    Z.tilt s x.val = R.v (data s x.val) := by
  have hh := Geometry.At.of_jet ht hs hz hr
  rw [← sq_eq_sq₀ hh.pos.le (R.tilt _ hz).le]
  exact mul_left_cancel₀ (pow_ne_zero 2 (Z.positive _ hr).ne')
    (hh.tilt_sq.trans (ht s hs x hz hr))

/-- The interpretation of the principal data in the radial equation.
It applies to any smooth admissible graph in the annulus. -/
def Geometry.Principal (Z : Geometry n m a b) (R : RadialEquation F m) : Prop :=
  ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
    data s x.val ∈ R.Ω → s x.val ∈ Icc a b → ∃ d : Fin n → Tangent x,
    (∀ i j, Z.metric (fderiv ℝ (Z.graph s) x.val (d i).val)
      (fderiv ℝ (Z.graph s) x.val (d j).val) = if i = j then 1 else 0) ∧
    ∀ i, fderiv ℝ (Z.normal s) x.val (d i).val =
      (R.κ (data s x.val) i) • fderiv ℝ (Z.graph s) x.val (d i).val

def deSitterSurface (hm : m.σ = -1) (ha : 0 < a) (H : R.Solution a b s)
    (ht : (lorentzian n m hm a b).Tilt R)
    (hκ : (lorentzian n m hm a b).Principal R) : DeSitterSurface n :=
  let Z := lorentzian n m hm a b
  let h (x : Directions n) : Z.At s x :=
    Geometry.At.of_jet ht H.smooth (H.admissible x) (H.height x)
  { X := Z.graph s
    ν := Z.normal s
    κ := fun x => R.κ (data s x.val)
    regular := fun x => (h x).smooth_graph
    smoothNormal := fun x => (h x).smooth_stationary_normal
    embedded := by
      have hh : Continuous (fun x : Directions n => Z.graph s x.val) :=
        continuous_iff_continuousAt.mpr fun x =>
          (h x).smooth_graph.continuousAt.comp continuous_subtypeVal.continuousAt
      exact hh.isClosedEmbedding fun x y he => Z.injective _ (H.height x) _ (H.height y) x y he
    immersed := fun x => (h x).injective
    spacelike := fun x _ hk hne => (h x).positive hk hne
    hyperquadric := fun x => HyperbolicMotion.normal_unit _ x
    northern := fun x => by
      rw [Geometry.graph,show Z = _ from rfl,lorentzian_point,HyperbolicMotion.normal_axial]
      exact sinh_pos_iff.mpr (ha.trans_le (H.height x).1)
    future := fun x => by
      refine ⟨(h x).unit.trans hm,?_⟩
      rw [show Z = _ from rfl,lorentzian_support]
      exact mul_pos (cosh_pos _) (inv_pos.mpr (h x).pos)
    tangent := fun x => lorentzian_tangent hm a b s x
    normal := fun x _ hk => (h x).orthogonal hk
    strictlyConvex := H.strict
    principal := fun x => hκ s H.smooth x (H.admissible x) (H.height x) }

end Polar
end Analysis
end ParabolicCurvature
