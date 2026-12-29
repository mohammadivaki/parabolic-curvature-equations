import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Definition 3.12 and the elementary symmetric curvature quotients -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

/-- The open positive cone of principal curvatures. -/
def gammaPlus (n : ℕ) : Set (Fin n → ℝ) := {κ | ∀ i, 0 < κ i}

/-- The truncated cone Γε in Definition 3.12. -/
def gammaEps (ε : ℝ) : Set (Fin n → ℝ) := {κ | κ ∈ gammaPlus n ∧ ∀ i, ε ≤ κ i}

def partialCurvature (F : (Fin n → ℝ) → ℝ) (κ : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ F κ (Pi.single i 1)

/-- The growth bound with a fixed exponent γ independent of ε. -/
def LambdaExponent (F : (Fin n → ℝ) → ℝ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ κ ∈ gammaEps ε, ∀ i,
    partialCurvature F κ i * κ i ^ 2 ≤ C * F κ ^ γ

/-- Definition 3.12. -/
def Lambda (F : (Fin n → ℝ) → ℝ) : Prop := ∃ γ : ℝ, LambdaExponent F γ

/-- The unnormalized elementary symmetric polynomial of degree p. -/
def sigma (p : ℕ) (κ : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard p, ∏ i ∈ s, κ i

/-- The polynomial σₚ(κ|i) omits the coordinate with index i. -/
def sigmaOmit (p : ℕ) (κ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ s ∈ (univ.erase i).powersetCard p, ∏ j ∈ s, κ j

def normalizedSigma (p : ℕ) (κ : Fin n → ℝ) : ℝ := sigma p κ / n.choose p

def quotient (k ℓ : ℕ) (κ : Fin n → ℝ) : ℝ :=
  (sigma ℓ κ / sigma k κ) ^ (((ℓ-k:ℕ):ℝ)⁻¹)

def normalizedQuotient (k ℓ : ℕ) (κ : Fin n → ℝ) : ℝ :=
  (normalizedSigma ℓ κ / normalizedSigma k κ) ^ (((ℓ-k:ℕ):ℝ)⁻¹)

/-- The two conventions differ by a positive constant inside the power. -/
def scaledQuotient (k ℓ : ℕ) (c : ℝ) (κ : Fin n → ℝ) : ℝ :=
  (c * (sigma ℓ κ / sigma k κ)) ^ (((ℓ-k:ℕ):ℝ)⁻¹)

theorem quotient_scaled (k ℓ : ℕ) : quotient (n:=n) k ℓ = scaledQuotient k ℓ 1 := by
  ext κ
  simp [quotient,scaledQuotient]

theorem normalizedQuotient_scaled (k ℓ : ℕ) :
    normalizedQuotient (n:=n) k ℓ =
      scaledQuotient k ℓ ((n.choose k:ℝ) / n.choose ℓ) := by
  funext κ
  have he : normalizedSigma ℓ κ / normalizedSigma k κ =
      (n.choose k:ℝ) / n.choose ℓ * (sigma ℓ κ / sigma k κ) := by
    simp only [normalizedSigma,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [normalizedQuotient,he,scaledQuotient]

end ParabolicCurvature
