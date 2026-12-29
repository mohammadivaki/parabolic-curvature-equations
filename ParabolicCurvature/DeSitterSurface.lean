import ParabolicCurvature.DeSitterTest
import ParabolicCurvature.EvolutionCurvedDeSitterGeodesic

/-! # Smooth strictly convex spacelike hypersurfaces in de Sitter space -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution
open RoundSphere (pole equator)

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

/-- The ambient form has signature (+,…,+,−). The normal is future
timelike. The principal curvatures are defined by the derivative
of the normal in an orthonormal frame of the induced metric. -/
structure DeSitterSurface (n : ℕ) where
  X : Ambient n → Ambient (n+1)
  ν : Ambient n → Ambient (n+1)
  κ : Directions n → Fin n → ℝ
  regular : ∀ u : Directions n, ContDiffAt ℝ ∞ X u.val
  smoothNormal : ∀ u : Directions n, ContDiffAt ℝ ∞ ν u.val
  embedded : IsClosedEmbedding (fun u : Directions n => X u.val)
  immersed : ∀ u : Directions n, InjOn (fderiv ℝ X u.val) (Tangent u : Set (Ambient n))
  spacelike : ∀ u : Directions n, ∀ k ∈ Tangent u, k ≠ 0 →
    0 < quad (-1) (fderiv ℝ X u.val k) (fderiv ℝ X u.val k)
  hyperquadric : ∀ u : Directions n, quad (-1) (X u.val) (X u.val) = 1
  northern : ∀ u : Directions n, 0 < axial (X u.val)
  future : ∀ u : Directions n, ν u.val ∈ futureUnit n
  tangent : ∀ u : Directions n, quad (-1) (X u.val) (ν u.val) = 0
  normal : ∀ u : Directions n, ∀ k ∈ Tangent u,
    quad (-1) (ν u.val) (fderiv ℝ X u.val k) = 0
  strictlyConvex : ∀ u, κ u ∈ gammaPlus n
  principal : ∀ u : Directions n, ∃ d : Fin n → Tangent u,
    (∀ i j, quad (-1) (fderiv ℝ X u.val (d i).val) (fderiv ℝ X u.val (d j).val) =
      if i = j then 1 else 0) ∧
    ∀ i, fderiv ℝ ν u.val (d i).val = (κ u i) • fderiv ℝ X u.val (d i).val

namespace DeSitterSurface

variable (M : DeSitterSurface n)

/-- In these coordinates ϑ ∂ᵣ = pole + sinh(r) X and σ = −1. -/
def s (u : Directions n) :=
  -quad (-1) ((pole n).val + axial (M.X u.val) • M.X u.val) (M.ν u.val)

theorem support (u : Directions n) : M.s u = axial (M.ν u.val) := by
  have he := M.tangent u
  have hp := quad_pole (-1) (M.ν u.val)
  simp only [s,quad,axial,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right] at *
  linear_combination -⟪(pole n).val,M.X u.val⟫ * he - hp

theorem support_pos (u : Directions n) : 0 < M.s u :=
  (M.future u).2.trans_eq (M.support u).symm

end DeSitterSurface
end ParabolicCurvature
