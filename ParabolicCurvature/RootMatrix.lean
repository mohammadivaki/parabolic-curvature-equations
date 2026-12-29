import ParabolicCurvature.MatrixSpeed
import ParabolicCurvature.StructureRoot
import ChristoffelMinkowski.BellmanDerivative

/-! # The elementary symmetric speed in a moving basis -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff
open ChristoffelMinkowski (pk)
open ChristoffelMinkowski.Pinching (matrixPk PrincipalMatrix)
open ChristoffelMinkowski.Spherical
namespace ParabolicCurvature

namespace Evolution

variable {n k : ℕ} {κ : Fin n → ℝ}

set_option maxHeartbeats 600000

/-- The extension is defined on mixed components, including nonsymmetric matrices. -/
def mixedRoot (k : ℕ) (A : Mat n) : ℝ :=
  (n:ℝ) * (matrixPk k A / n.choose k) ^ ((k:ℝ)⁻¹)

theorem mixedRoot_rotation {Q : SqMat n} (hq : Q * Qᵀ = 1) (k : ℕ) (A : SqMat n) :
    mixedRoot k (entries (Q * A * Qᵀ)) = mixedRoot k (entries A) := by
  have he : matrixPk k (entries (Q * A * Qᵀ)) = matrixPk k (entries A) :=
    ChristoffelMinkowski.Continuation.Radial.BellmanChart.matrixPk_rotation hq (entries A) k
  rw [mixedRoot,he,mixedRoot]

theorem mixedRoot_mixed (k : ℕ) :
    MixedSpectral (mixedRoot (n:=n) k) (normalizedRoot k) := by
  intro r _ A P hu hp
  have hh : PrincipalMatrix r (entries A) := by
    refine ⟨P⁻¹,P,Matrix.nonsing_inv_mul P hu,?_⟩
    change A * P⁻¹ = P⁻¹ * Matrix.diagonal r
    calc
      _ = P⁻¹ * (P * A) * P⁻¹ := by rw [← mul_assoc,Matrix.nonsing_inv_mul P hu,one_mul]
      _ = _ := by rw [hp,mul_assoc,mul_assoc,Matrix.mul_nonsing_inv P hu,mul_one]
  rw [mixedRoot,hh.matrixPk_eq]
  rfl

theorem mixedRoot_spectral (k : ℕ) :
    IsSpectral (mixedRoot (n:=n) k) (normalizedRoot k) := by
  intro r _ U
  have hh : PrincipalMatrix r (entries (U.val * diagonal r * star U.val)) := by
    refine ⟨U.val,star U.val,U.property.2,?_⟩
    change U.val * diagonal r * star U.val * U.val = _
    rw [mul_assoc _ (star U.val),U.property.1,mul_one]
  rw [mixedRoot,hh.matrixPk_eq]
  rfl

open ChristoffelMinkowski.Pinching (matrixPk_smooth matrixPk_diag pk_prime)

theorem mixedRoot_smooth_of_principal (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n)
    {A : Mat n} (ha : PrincipalMatrix κ A) : ContDiffAt ℝ ∞ (mixedRoot k) A := by
  have he : 0 < matrixPk k A / n.choose k := by
    rw [ha.matrixPk_eq]
    exact normalizedSigma_positive hkn hκ
  exact contDiffAt_const.mul (((matrixPk_smooth k).div_const _).contDiffAt.rpow_const_of_ne he.ne')

theorem mixedRoot_smooth (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n) :
    ContDiffAt ℝ ∞ (mixedRoot k) (entries (diagonal κ)) := by
  apply mixedRoot_smooth_of_principal hkn hκ
  exact ⟨1,1,one_mul _,by rw [mul_one,one_mul]; rfl⟩

theorem mixedRoot_derivative (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n) (Y : Mat n) :
    D Y (mixedRoot k) (entries (diagonal κ)) = ∑ i, partialCurvature (normalizedRoot k) κ i * Y i i := by
  let v := Newton.diagonal Y
  have hl := (((pk_prime κ Y k).div_const (n.choose k:ℝ)).rpow_const (p:=(k:ℝ)⁻¹)
    (Or.inl (by simp only [zero_smul,add_zero,matrixPk_diag]
                exact (normalizedSigma_positive hkn hκ).ne'))).const_mul (n:ℝ)
  have hc : HasDerivAt (fun t : ℝ ↦ pk k (κ + t • v)) (fderiv ℝ (pk k) κ v) 0 :=
    (diff (sigma_smooth n k).contDiffAt).hasFDerivAt.hasLineDerivAt v
  have hr := ((hc.div_const (n.choose k:ℝ)).rpow_const (p:=(k:ℝ)⁻¹)
    (Or.inl (by simp only [zero_smul,add_zero]
                exact (normalizedSigma_positive hkn hκ).ne'))).const_mul (n:ℝ)
  have h₁ := (diff (mixedRoot_smooth hkn hκ)).hasFDerivAt.hasLineDerivAt Y
  have h₂ := (diff (normalizedRoot_smooth hkn hκ)).hasFDerivAt.hasLineDerivAt v
  simp only [zero_smul,add_zero,matrixPk_diag] at hl
  simp only [zero_smul,add_zero] at hr
  exact ((h₁.unique hl).trans (hr.unique h₂)).trans (derivative_partial_sum _ _ _)

theorem mixedRoot_homogeneous (hk : 1 ≤ k) (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n) :
    ∀ᶠ t : ℝ in 𝓝 1, mixedRoot k (t • entries (diagonal κ)) =
      t * mixedRoot k (entries (diagonal κ)) := by
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have he : t • entries (diagonal κ) = entries (diagonal (t • κ)) := by
    ext i j
    simp [entries,diagonal_apply,mul_ite]
  have hp : t • κ ∈ gammaPlus n := fun i ↦ mul_pos ht (hκ i)
  rw [he,(mixedRoot_spectral k).diagonal_eq hp,(mixedRoot_spectral k).diagonal_eq hκ]
  exact (normalizedRoot_structure_i hk hkn).homogeneous _ hκ t ht

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def rootCurvature {c : Chart n U V} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hf : c.Frame) (hκ : c.κ ∈ gammaPlus n) (Φ : ℝ → ℝ)
    (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) : Curvature c where
  F := mixedRoot k
  Φ := Φ
  w := partialCurvature (normalizedRoot k) c.κ
  smooth := by rw [Curvature.frame_entries hf]; exact mixedRoot_smooth hkn hκ
  outer := by
    rw [Curvature.frame_entries hf,(mixedRoot_spectral k).diagonal_eq hκ]
    exact hs _ ((normalizedRoot_structure_i hk hkn).positive _ hκ)
  homogeneous := by
    rw [Curvature.frame_entries hf]
    exact mixedRoot_homogeneous hk hkn hκ
  diagonal := by
    rw [Curvature.frame_entries hf]
    exact mixedRoot_derivative hkn hκ

theorem root_matrixSpeed_outer (hk : 1 ≤ k) (hkn : k ≤ n) {Φ : ℝ → ℝ}
    (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) :
    MatrixSpeed (normalizedRoot (n:=n) k) Φ :=
  fun _ hf hκ ↦ ⟨rootCurvature hk hkn hf hκ Φ hs,rfl,mixedRoot_spectral k,mixedRoot_mixed k⟩

theorem root_matrixSpeed (hk : 1 ≤ k) (hkn : k ≤ n) :
    MatrixSpeed (normalizedRoot (n:=n) k) (fun y ↦ -y⁻¹) :=
  root_matrixSpeed_outer hk hkn fun _ hx ↦ (contDiffAt_id.inv hx.ne').neg

theorem root_matrixSpeed_direct (hk : 1 ≤ k) (hkn : k ≤ n) :
    MatrixSpeed (normalizedRoot (n:=n) k) id :=
  root_matrixSpeed_outer hk hkn fun _ _ ↦ contDiffAt_id

end Evolution

end ParabolicCurvature
