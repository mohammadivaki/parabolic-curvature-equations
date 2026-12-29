import ParabolicCurvature.SpectralSpeed
import ParabolicCurvature.DirectExtension
import ParabolicCurvature.DirectStructure
import ParabolicCurvature.EuclideanLaws

/-! # The general Euclidean power equations under smooth factorization -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T q : ℝ} {F : (Fin n → ℝ) → ℝ} {ψ : Ambient n → ℝ}
    {G : Point n → ℝ} {Ω : Set (Point n)} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


theorem power_extended_of_lift (h : HasSpectralLift F) (hF : Assumption31i F)
    (hψ : PositiveSmooth ψ) (q : ℝ) :
    ∃ G Ω, ExtendedSpeed .direct F (powerDatum ψ q) G Ω :=
  h.extended hF .direct (fun s hs x _ ↦ powerDatum_pos hψ q s hs x)
    (fun s hs x _ ↦ powerDatum_smooth hψ q s hs x)

theorem theorem_3_7_of_lift (h : HasSpectralLift F)
    (hF : Assumption31i F) (hi : Assumption31ii F) (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val := by
  obtain ⟨G,Ω,E⟩ := power_extended_of_lift h hF hψ q
  exact theorem_3_7 E (h.matrixSpeed hF (fun _ _ ↦ contDiffAt_id)) hF hi hq hψ

theorem theorem_3_13_of_lift (h : HasSpectralLift F)
    (hF : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val := by
  obtain ⟨G,Ω,E⟩ := power_extended_of_lift h hF hψ q
  exact theorem_3_13 E (h.matrixSpeed hF (fun _ _ ↦ contDiffAt_id)) hF hc hi hq hψ ht

theorem theorem_3_13_of_assumption_3_9 (h : HasSpectralLift F) (hF : Assumption39 F)
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_13_of_lift h hF.toAssumption31i hF.concave hF.inverse_concave hq hψ ht

end Analysis

end ParabolicCurvature
