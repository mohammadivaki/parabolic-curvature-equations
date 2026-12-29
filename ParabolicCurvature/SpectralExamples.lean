import ParabolicCurvature.SpectralMatrix
import ParabolicCurvature.DirectRatio

/-! # Explicit smooth factorizations for elementary roots and quotients -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff
open ChristoffelMinkowski (pk)
open ChristoffelMinkowski.Pinching (matrixPk PrincipalMatrix matrixPk_smooth pk_prime)
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

variable {n : ℕ} {κ : Fin n → ℝ} {F g : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


variable {k ℓ : ℕ}

theorem normalizedRoot_lift (hk : 1 ≤ k) (hkn : k ≤ n) :
    HasSpectralLift (normalizedRoot (n:=n) k) := by
  let i : Fin n := ⟨k-1,by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  refine ⟨fun v ↦ (n:ℝ) * (v i / n.choose k)^((k:ℝ)⁻¹),fun x hx ↦ ?_⟩
  have he : elementaryInvariants x i = sigma k x := by rw [elementaryInvariants,hi]; rfl
  have hp : 0 < elementaryInvariants x i / n.choose k := by
    rw [he]
    exact normalizedSigma_positive hkn hx
  refine ⟨contDiffAt_const.mul
    (((contDiff_apply ℝ _ i).div_const _).contDiffAt.rpow_const_of_ne hp.ne'),?_⟩
  dsimp only
  rw [he]
  rfl

theorem normalizedRatio_lift (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    HasSpectralLift (normalizedRatio (n:=n) k ℓ) := by
  let i : Fin n := ⟨k-1,by omega⟩
  let j : Fin n := ⟨ℓ-1,by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  have hj : j.val + 1 = ℓ := by dsimp [j]; omega
  refine ⟨fun v ↦ (ratioScale n k ℓ * (v j / v i))^(((ℓ-k:ℕ):ℝ)⁻¹),fun x hx ↦ ?_⟩
  have he : elementaryInvariants x i = sigma k x := by rw [elementaryInvariants,hi]; rfl
  have hf : elementaryInvariants x j = sigma ℓ x := by rw [elementaryInvariants,hj]; rfl
  have hb : 0 < elementaryInvariants x i := by rw [he]; exact sigma_pos (hkl.le.trans hℓ) hx
  have hp := mul_pos (ratioScale_pos hkl hℓ)
    (div_pos (hf.symm ▸ sigma_pos hℓ hx : 0 < elementaryInvariants x j) hb)
  have hu (r : Fin n) : ContDiffAt ℝ ∞ (fun v : Fin n → ℝ ↦ v r) (elementaryInvariants x) :=
    (contDiff_apply ℝ _ r).contDiffAt
  have hd := (hu j).div (hu i) hb.ne'
  refine ⟨((contDiffAt_const (c:=ratioScale n k ℓ)).mul hd).rpow_const_of_ne hp.ne',?_⟩
  dsimp only
  rw [he,hf,normalizedRatio_eq_scaled hkl hℓ hx]
  rfl

end ParabolicCurvature
