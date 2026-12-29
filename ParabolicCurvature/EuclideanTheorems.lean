import ParabolicCurvature.PrescribedAnnulus
import ParabolicCurvature.SpectralGlobal
import ParabolicCurvature.SpectralCompact

/-! # The general Euclidean curvature flows in Section 3 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

variable {n : ℕ} {a b q : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {ψ : Ambient n → ℝ}

/-- The smooth invariant theorem for the action of the symmetric group. -/
theorem symmetric_factorization (n : ℕ) : SchwarzFactorization n :=
  Invariants.global_factor Invariants.compact_factor

/-- Smoothness of the spectral function at all positive spectra, with
no restriction on the multiplicities of the principal curvatures. -/
theorem Assumption31i.spectral (hF : Assumption31i F) : HasSpectralLift F :=
  (symmetric_factorization n).spectralLift hF

open Analysis ParabolicCurvature.Evolution

theorem theorem_3_2_euclidean (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : PrescribedAnnulus f a b) : EuclideanConclusion F f a b :=
  theorem_3_2_of_spectral_lift hF.spectral hF hi hp

theorem theorem_3_7 (hF : Assumption31i F) (hi : Assumption31ii F)
    (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_7_of_lift hF.spectral hF hi hq hψ

theorem theorem_3_13 (hF : Assumption39 F)
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_13_of_assumption_3_9 hF.toAssumption31i.spectral hF hq hψ ht

end ParabolicCurvature
