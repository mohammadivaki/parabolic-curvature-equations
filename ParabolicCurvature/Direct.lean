import ParabolicCurvature.EuclideanLaws
import ParabolicCurvature.DirectStructure
import ParabolicCurvature.DirectMatrix
import ParabolicCurvature.DirectExtension
import ParabolicCurvature.RootMatrix

/-! # The elementary speeds in Theorem 3.7 and the quotients in Remark 3.15 -/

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


variable {k ℓ : ℕ}

theorem theorem_3_7_root (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ S : EuclideanSurface n, ∀ x, normalizedRoot k (S.κ x) = S.s x ^ (1-q) * ψ x.val := by
  obtain ⟨hF,hi⟩ := normalizedRoot_structure hk hkn
  exact theorem_3_7 (power_extended_root hk hkn hψ q) (root_matrixSpeed_direct hk hkn)
    hF hi hq hψ

theorem theorem_3_13_ratio (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hq : 2 < q)
    (hψ : PositiveSmooth ψ) (ht : SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, normalizedRatio k ℓ (S.κ x) = S.s x ^ (1-q) * ψ x.val := by
  have h := normalizedRatio_structure hkl hℓ
  exact theorem_3_13 (power_extended_ratio hkl hℓ hψ q) (ratio_matrixSpeed_direct hkl hℓ)
    h.toAssumption31i h.concave h.inverse_concave hq hψ
    (ht.imp_left fun t ↦ ⟨normalizedRatio_mem_lambda hk hkl hℓ,t⟩)

theorem power_scale {a c : ℝ} (ha : 0 < a) (hψ : PositiveSmooth ψ)
    (ht : SphericalTest ψ q c) : SphericalTest (fun u ↦ a * ψ u) q c := by
  intro u v ho
  obtain ⟨d,hd,hr⟩ := ht u v ho
  have he (x : Directions n) : (a * ψ x.val) ^ (1/q) = a^(1/q) * ψ x.val ^ (1/q) :=
    Real.mul_rpow ha.le (hψ.positive x).le
  refine ⟨a^(1/q) * d,?_,?_⟩
  · rw [he,mul_left_comm (c-1),← mul_add]
    exact mul_pos (Real.rpow_pos_of_pos ha _) hd
  simp only [he]
  exact radius_scale _ hr

/-- The unnormalized quotient in Remark 3.15. -/
theorem remark_3_15 (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hq : 2 < q)
    (hψ : PositiveSmooth ψ) (ht : SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, quotient k ℓ (S.κ x) = S.s x ^ (1-q) * ψ x.val := by
  let c := (ratioScale n k ℓ)^(((ℓ-k:ℕ):ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (ratioScale_pos hkl hℓ) _
  have hs : PositiveSmooth (fun x ↦ c * ψ x) :=
    ⟨fun x ↦ mul_pos hc (hψ.positive x),fun x ↦ contDiffAt_const.mul (hψ.smooth x)⟩
  obtain ⟨S,hS⟩ := theorem_3_13_ratio hk hkl hℓ hq hs
    (ht.imp (power_scale hc hψ) (power_scale hc hψ))
  refine ⟨S,fun x ↦ ?_⟩
  rw [← mul_right_inj' hc.ne',← normalizedRatio_mul hkl hℓ (S.strictlyConvex x),hS,
    mul_left_comm]

theorem theorem_3_7_sigma (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 2 < q)
    (hψ : PositiveSmooth ψ) :
    ∃ S : EuclideanSurface n, ∀ x, (sigma k (S.κ x))^((k:ℝ)⁻¹) = S.s x ^ (1-q) * ψ x.val := by
  have hc := rootScale_positive hk hkn
  have hs : PositiveSmooth (fun x ↦ rootScale n k * ψ x) :=
    ⟨fun x ↦ mul_pos hc (hψ.positive x),fun x ↦ contDiffAt_const.mul (hψ.smooth x)⟩
  obtain ⟨S,hS⟩ := theorem_3_7_root hk hkn hq hs
  refine ⟨S,fun x ↦ ?_⟩
  rw [← mul_right_inj' hc.ne',← normalizedRoot_scale hkn (S.strictlyConvex x),hS,
    mul_left_comm]

end Analysis

end ParabolicCurvature
