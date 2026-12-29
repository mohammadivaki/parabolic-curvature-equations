import ParabolicCurvature.Euclidean
import ParabolicCurvature.CurvatureDeSitter

/-! # The northern hemisphere and spherical hypersurfaces -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Real

namespace ParabolicCurvature

variable {n : ℕ} {a b c q r : ℝ}

namespace RoundSphere

def pole (n : ℕ) : Directions (n+1) :=
  ⟨EuclideanSpace.single (Fin.last (n+1)) (1:ℝ), by simp⟩

theorem height (x : Ambient (n+1)) :
    ⟪(pole n).val,x⟫ = x (Fin.last (n+1)) := by
  simp [pole,EuclideanSpace.inner_single_left]

theorem tangent_dimension (u : Directions n) : Module.finrank ℝ (Tangent u) = n := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn, finrank_euclideanSpace,Fintype.card_fin] at he
  unfold Tangent
  omega

def frame (u : Directions n) : OrthonormalBasis (Fin n) ℝ (Tangent u) :=
  (stdOrthonormalBasis ℝ (Tangent u)).reindex (finCongr (tangent_dimension u))

/-- The angular variables in the equatorial hyperplane. -/
def equator (n : ℕ) : Ambient n →ₗᵢ[ℝ] Ambient (n+1) :=
  (Tangent (pole n)).subtypeₗᵢ.comp (frame (pole n)).repr.symm.toLinearIsometry

theorem orthogonal (v : Ambient n) : ⟪(pole n).val,equator n v⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((frame (pole n)).repr.symm v).prop

/-- The ambient expression for sin(r) ∂ᵣ. -/
def radial (x : Ambient (n+1)) := ⟪(pole n).val,x⟫ • x - (pole n).val

def annulus (n : ℕ) (a b : ℝ) : Set (Ambient (n+1)) :=
  {x | ‖x‖ = 1 ∧ ⟪(pole n).val,x⟫ ∈ Icc (cos b) (cos a)}

end RoundSphere

/-- Closed smooth hypersurfaces parametrized by the angular sphere. The
normal is the unit normal within the ambient sphere. Principal curvatures
are the eigenvalues of the differential of this normal along the immersion. -/
structure SphericalSurface (n : ℕ) where
  X : Ambient n → Ambient (n+1)
  ν : Ambient n → Ambient (n+1)
  κ : Directions n → Fin n → ℝ
  regular : ∀ u : Directions n, ContDiffAt ℝ ∞ X u.val
  smoothNormal : ∀ u : Directions n, ContDiffAt ℝ ∞ ν u.val
  embedded : InjOn X (Metric.sphere 0 1)
  sphere : ∀ u : Directions n, ‖X u.val‖ = 1
  northern : ∀ u : Directions n, 0 < X u.val (Fin.last (n+1))
  unit : ∀ u : Directions n, ‖ν u.val‖ = 1
  tangent : ∀ u : Directions n, ⟪X u.val,ν u.val⟫ = 0
  normal : ∀ u : Directions n, ∀ v : Tangent u, ⟪ν u.val,fderiv ℝ X u.val v.val⟫ = 0
  orientation : ∀ u : Directions n, 0 < ⟪RoundSphere.radial (X u.val),ν u.val⟫
  strictlyConvex : ∀ u, κ u ∈ gammaPlus n
  principal : ∀ u : Directions n, ∃ d : Fin n → Tangent u,
    Orthonormal ℝ (fun i ↦ fderiv ℝ X u.val (d i).val) ∧
    ∀ i, fderiv ℝ ν u.val (d i).val = κ u i • fderiv ℝ X u.val (d i).val

def SphericalSurface.s (M : SphericalSurface n) (u : Directions n) :=
  ⟪RoundSphere.radial (M.X u.val),M.ν u.val⟫

theorem SphericalSurface.support (M : SphericalSurface n) (u : Directions n) :
    M.s u = -⟪(RoundSphere.pole n).val,M.ν u.val⟫ := by
  simp [s,RoundSphere.radial,inner_sub_left,real_inner_smul_left,M.tangent]

end ParabolicCurvature
