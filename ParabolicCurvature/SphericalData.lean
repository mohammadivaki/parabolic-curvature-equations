import ParabolicCurvature.SphericalGeodesic

/-! # The hypotheses of Theorem 3.2 on the sphere -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Real

namespace ParabolicCurvature

variable {n : ℕ} {a b c q r : ℝ}

open RoundSphere

abbrev SphericalDatum (n : ℕ) := ℝ × Ambient (n+1) × Ambient (n+1) → ℝ

/-- In (3.1), K = 1 and ϕ = −1/f. The second covariant derivative
in the position variable is computed along a unit speed great circle,
with s and the normal kept fixed. -/
def SphericalHessian (f : SphericalDatum n) (a b : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ x : Directions (n+1), x.val ∈ annulus n a b →
    ∀ ν v : Directions (n+1), ∀ ho : ⟪x.val,v.val⟫ = 0, ∃ d : ℝ, d < 0 ∧
      Homotopy.HasRadius x v ho (fun y ↦ -(f (s,y.val,ν.val))⁻¹) d

structure SphericalData (F : (Fin n → ℝ) → ℝ) (f : SphericalDatum n) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  outer : b < π / 2
  positive : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Directions (n+1), 0 < f (s,x,ν.val)
  smooth : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Directions (n+1), ContDiffAt ℝ ∞ f (s,x,ν.val)
  hessian : SphericalHessian f a b
  lower : ∀ u : Directions n,
    let M := geodesicSphere n inner (order.trans outer)
    F (M.κ u) ≤ f (M.s u,M.X u.val,M.ν u.val)
  upper : ∀ u : Directions n,
    let M := geodesicSphere n (inner.trans order) outer
    f (M.s u,M.X u.val,M.ν u.val) ≤ F (M.κ u)

/-- Stationary conclusion of the spherical case of Theorem 3.2. -/
def SphericalExistence (n : ℕ) : Prop :=
  ∀ (F : (Fin n → ℝ) → ℝ), Assumption31i F → Assumption31iii F →
    ∀ (f : SphericalDatum n) (a b : ℝ), SphericalData F f a b →
      ∃ M : SphericalSurface n, (∀ u : Directions n, M.X u.val ∈ annulus n a b) ∧
        ∀ u, F (M.κ u) = f (M.s u,M.X u.val,M.ν u.val)

/-- Independence of the position variable makes the spatial Hessian
zero. The round metric term in (3.1) is then strictly negative. -/
theorem spherical_hessian_independent {g : ℝ → Ambient (n+1) → ℝ}
    (hp : ∀ s : ℝ, 0 < s → ∀ ν : Directions (n+1), 0 < g s ν.val) :
    SphericalHessian (n:=n) (fun z ↦ g z.1 z.2.2) a b := by
  intro s hs x _ ν v ho
  refine ⟨-(g s ν.val)⁻¹,neg_neg_of_pos (inv_pos.mpr (hp s hs ν)),fun _ ↦ 0,?_,?_⟩
  · exact Eventually.of_forall fun t ↦ hasDerivAt_const t (-(g s ν.val)⁻¹)
  dsimp only
  rw [sub_self]
  exact hasDerivAt_const _ _

end ParabolicCurvature
