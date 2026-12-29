import ParabolicCurvature.CurvatureFrame

/-! # The matrix speed on mixed components of the shape operator -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open Matrix
namespace Evolution
variable {n : ℕ}

def MixedSpectral (g : Mat n → ℝ) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ r ∈ gammaPlus n, ∀ A P : SqMat n, IsUnit P.det →
    P * A = diagonal r * P → g (entries A) = F r

def MatrixSpeed (F : (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ (c : Chart n (ℝ × EuclideanSpace ℝ (Fin (n+1))) (EuclideanSpace ℝ (Fin (n+1)))),
    c.Frame → c.κ ∈ gammaPlus n →
    ∃ f : Curvature c, f.Φ = Φ ∧ IsSpectral f.F F ∧ MixedSpectral f.F F

end Evolution
end ParabolicCurvature
