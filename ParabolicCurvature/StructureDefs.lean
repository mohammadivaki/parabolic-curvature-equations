import ParabolicCurvature.QuotientDerivative
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.MeanInequalities

/-! # Assumption 3.1 for the Euclidean and hyperbolic ambient spaces -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

def inverseCurvature (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  (F (fun i ↦ (x i)⁻¹))⁻¹

/-- Part (i). The strict monotonicity of a smooth curvature function
is expressed by positivity of all first partial derivatives. -/
structure Assumption31i (F : (Fin n → ℝ) → ℝ) : Prop where
  smooth : ∀ κ ∈ gammaPlus n, ContDiffAt ℝ ∞ F κ
  positive : ∀ κ ∈ gammaPlus n, 0 < F κ
  elliptic : ∀ κ ∈ gammaPlus n, ∀ i, 0 < partialCurvature F κ i
  homogeneous : ∀ κ ∈ gammaPlus n, ∀ t : ℝ, 0 < t → F (t • κ) = t * F κ
  normalized : F (fun _ ↦ 1) = n
  symmetric : ∀ κ ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), F (κ ∘ σ) = F κ

/-- Part (ii). The vanishing of the inverse at the boundary is a limit
from within the open positive cone. -/
structure Assumption31ii (F : (Fin n → ℝ) → ℝ) : Prop where
  inverse_concave : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)
  inverse_boundary : ∀ x ∈ frontier (gammaPlus n),
    Tendsto (inverseCurvature F) (𝓝[gammaPlus n] x) (𝓝 0)

/-- Normalization of the root of σₖ to have value n at (1,…,1). -/
def normalizedRoot (k : ℕ) (κ : Fin n → ℝ) :=
  (n:ℝ) * (normalizedSigma k κ) ^ ((k:ℝ)⁻¹)

end ParabolicCurvature
