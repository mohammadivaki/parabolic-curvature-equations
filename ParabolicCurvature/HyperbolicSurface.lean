import ParabolicCurvature.CurvedEvolve
import ParabolicCurvature.DeSitterGraph

/-! # The angular graph of a hypersurface in hyperbolic space -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature
open Real Evolution

structure HyperbolicSurface (n : ℕ) where
  X : Ambient n → Ambient (n+1)
  ν : Ambient n → Ambient (n+1)
  κ : Directions n → Fin n → ℝ
  regular : ∀ u : Directions n, ContDiffAt ℝ ∞ X u.val
  smoothNormal : ∀ u : Directions n, ContDiffAt ℝ ∞ ν u.val
  embedded : IsClosedEmbedding (fun u : Directions n => X u.val)
  immersed : ∀ u : Directions n, InjOn (fderiv ℝ X u.val) (Tangent u : Set (Ambient n))
  spacelike : ∀ u : Directions n, ∀ k ∈ Tangent u, k ≠ 0 →
    0 < quad (-1) (fderiv ℝ X u.val k) (fderiv ℝ X u.val k)
  hyperquadric : ∀ u : Directions n, quad (-1) (X u.val) (X u.val) = -1
  northern : ∀ u : Directions n, 0 < axial (X u.val)
  unit : ∀ u : Directions n, quad (-1) (ν u.val) (ν u.val) = 1
  outward : ∀ u : Directions n, 0 < quad (-1) (RoundSphere.radial (X u.val)) (ν u.val)
  tangent : ∀ u : Directions n, quad (-1) (X u.val) (ν u.val) = 0
  normal : ∀ u : Directions n, ∀ k ∈ Tangent u,
    quad (-1) (ν u.val) (fderiv ℝ X u.val k) = 0
  strictlyConvex : ∀ u, κ u ∈ gammaPlus n
  principal : ∀ u : Directions n, ∃ d : Fin n → Tangent u,
    (∀ i j, quad (-1) (fderiv ℝ X u.val (d i).val) (fderiv ℝ X u.val (d j).val) =
      if i = j then 1 else 0) ∧
    ∀ i, fderiv ℝ ν u.val (d i).val = (κ u i) • fderiv ℝ X u.val (d i).val


def HyperbolicSurface.s {n : ℕ} (M : HyperbolicSurface n) (x : Directions n) :=
  quad (-1) (RoundSphere.radial (M.X x.val)) (M.ν x.val)

namespace Analysis.Polar
variable {n : ℕ} {a b q : ℝ} {F : (Fin n → ℝ) → ℝ}
    {s : Ambient n → ℝ} {R : RadialEquation F .riemannian}
    {f : SphericalDatum n} {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

def hyperbolicSurface (ha : 0 < a) (H : R.Solution a b s)
    (ht : (hyperbolic n ha b).Tilt R)
    (hκ : (hyperbolic n ha b).Principal R) : HyperbolicSurface n :=
  let Z := hyperbolic n ha b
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
    hyperquadric := fun x => HyperbolicMotion.point_unit _ x
    northern := fun x => by
      rw [Geometry.graph,show Z = _ from rfl,hyperbolic_point,HyperbolicMotion.point_axial]
      exact cosh_pos _
    unit := fun x => (h x).unit
    outward := fun x => by
      rw [show Z = _ from rfl,hyperbolic_support]
      exact mul_pos (sinh_pos_iff.mpr (ha.trans_le (H.height x).1)) (inv_pos.mpr (h x).pos)
    tangent := fun x => hyperbolic_tangent ha b s x
    normal := fun x _ hk => (h x).orthogonal hk
    strictlyConvex := H.strict
    principal := fun x => hκ s H.smooth x (H.admissible x) (H.height x) }


end Analysis.Polar
end ParabolicCurvature
