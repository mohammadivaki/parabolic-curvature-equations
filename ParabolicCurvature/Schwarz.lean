import ParabolicCurvature.SpectralSchwarz
import ParabolicCurvature.Spectral
import ParabolicCurvature.DatumMotion

/-! # The general Euclidean conclusions with the global invariant theorem as input -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T q : ℝ} {F : (Fin n → ℝ) → ℝ} {P f : PrescribedData n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open LabelFlow Continuation Space

variable {ψ : Ambient n → ℝ}

theorem theorem_3_2_euclidean_of_schwarz (H : SchwarzFactorization n)
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hs : SmoothAnnulus P a b) :
    ∃ S : EuclideanSurface n, ∀ x, ‖S.X x.val‖ ∈ Icc a b ∧
      F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ :=
  theorem_3_2_euclidean_of_lift (H.spectralLift hF) hF hi hp hs

theorem theorem_3_2_motion_of_schwarz (H : SchwarzFactorization n)
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hs : SmoothAnnulus P a b) :
    ∃ W : EuclideanMotion F P⁻¹ a b,
      (∀ Z : EuclideanMotion F P⁻¹ a b, ∀ t ∈ Ici 0,
        W.ν t = Z.ν t ∧ ∀ y : Directions n, W.X t y.val = Z.X t y.val) ∧
      (∀ y : Directions n, IntegrableOn (fun t ↦ dt W.X t y.val) (Ioi 0)) ∧
      ∃ (S : EuclideanSurface n) (v : Ambient n → ℝ) (Y : Directions n → Ambient n),
        Converges W.s v ∧ (∀ x, S.s x = v x.val) ∧
        IsClosedEmbedding Y ∧ range Y = range (fun x : Directions n ↦ S.X x.val) ∧
        TendstoUniformly (fun t (y : Directions n) ↦ W.X t y.val) Y atTop ∧
        ∀ x, S.s x ∈ Icc a b ∧ ‖S.X x.val‖ ∈ Icc a b ∧
          F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ :=
  theorem_3_2_motion_of_lift (H.spectralLift hF) hF hi hp hs

theorem theorem_3_7_of_schwarz (H : SchwarzFactorization n)
    (hF : Assumption31i F) (hi : Assumption31ii F) (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_7_of_lift (H.spectralLift hF) hF hi hq hψ

theorem theorem_3_13_of_schwarz (H : SchwarzFactorization n) (hF : Assumption39 F)
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_13_of_assumption_3_9 (H.spectralLift hF.toAssumption31i) hF hq hψ ht

end Analysis

end ParabolicCurvature
