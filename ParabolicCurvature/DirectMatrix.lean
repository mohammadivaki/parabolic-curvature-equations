import ParabolicCurvature.MatrixSpeed
import ParabolicCurvature.DirectRatio
import ChristoffelMinkowski.BellmanDerivative

/-! # The quotient speed in a moving basis -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff
open ChristoffelMinkowski (pk)
open ChristoffelMinkowski.Pinching (matrixPk PrincipalMatrix)
open ChristoffelMinkowski.Spherical
namespace ParabolicCurvature

namespace Evolution

variable {n k ℓ : ℕ} {κ : Fin n → ℝ}

set_option maxHeartbeats 600000

/-- The extension is defined on mixed components, including nonsymmetric matrices. -/
def mixedRatio (k ℓ : ℕ) (A : Mat n) : ℝ :=
  (ratioScale n k ℓ * (matrixPk ℓ A / matrixPk k A)) ^ (((ℓ-k:ℕ):ℝ)⁻¹)

theorem mixedRatio_rotation {Q : SqMat n} (hq : Q * Qᵀ = 1) (k ℓ : ℕ) (A : SqMat n) :
    mixedRatio k ℓ (entries (Q * A * Qᵀ)) = mixedRatio k ℓ (entries A) := by
  have he (m : ℕ) : matrixPk m (entries (Q * A * Qᵀ)) = matrixPk m (entries A) :=
    ChristoffelMinkowski.Continuation.Radial.BellmanChart.matrixPk_rotation hq (entries A) m
  rw [mixedRatio,he,he,mixedRatio]

theorem mixedRatio_mixed (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    MixedSpectral (mixedRatio (n:=n) k ℓ) (normalizedRatio k ℓ) := by
  intro r hr A P hu hp
  have hh : PrincipalMatrix r (entries A) := by
    refine ⟨P⁻¹,P,Matrix.nonsing_inv_mul P hu,?_⟩
    change A * P⁻¹ = P⁻¹ * Matrix.diagonal r
    calc
      _ = P⁻¹ * (P * A) * P⁻¹ := by rw [← mul_assoc,Matrix.nonsing_inv_mul P hu,one_mul]
      _ = _ := by rw [hp,mul_assoc,mul_assoc,Matrix.mul_nonsing_inv P hu,mul_one]
  rw [mixedRatio,hh.matrixPk_eq,hh.matrixPk_eq,normalizedRatio_eq_scaled hkl hℓ hr]
  rfl

theorem mixedRatio_spectral (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    IsSpectral (mixedRatio (n:=n) k ℓ) (normalizedRatio k ℓ) := by
  intro r hr U
  have hh : PrincipalMatrix r (entries (U.val * diagonal r * star U.val)) := by
    refine ⟨U.val,star U.val,U.property.2,?_⟩
    change U.val * diagonal r * star U.val * U.val = _
    rw [mul_assoc _ (star U.val),U.property.1,mul_one]
  rw [mixedRatio,hh.matrixPk_eq,hh.matrixPk_eq,normalizedRatio_eq_scaled hkl hℓ hr]
  rfl

open ChristoffelMinkowski.Pinching (matrixPk_smooth matrixPk_diag pk_prime)

theorem mixedRatio_smooth_of_principal (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n)
    {A : Mat n} (ha : PrincipalMatrix κ A) : ContDiffAt ℝ ∞ (mixedRatio k ℓ) A := by
  have hd : 0 < matrixPk k A := by rw [ha.matrixPk_eq]; exact sigma_pos (hkl.le.trans hℓ) hκ
  have hn : 0 < matrixPk ℓ A := by rw [ha.matrixPk_eq]; exact sigma_pos hℓ hκ
  have he := mul_pos (ratioScale_pos hkl hℓ) (div_pos hn hd)
  exact (contDiffAt_const.mul ((matrixPk_smooth ℓ).contDiffAt.div
    (matrixPk_smooth k).contDiffAt hd.ne')).rpow_const_of_ne he.ne'

theorem mixedRatio_smooth (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    ContDiffAt ℝ ∞ (mixedRatio k ℓ) (entries (diagonal κ)) := by
  apply mixedRatio_smooth_of_principal hkl hℓ hκ
  exact ⟨1,1,one_mul _,by rw [mul_one,one_mul]; rfl⟩

theorem mixedRatio_derivative (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) (Y : Mat n) :
    D Y (mixedRatio k ℓ) (entries (diagonal κ)) = ∑ i, partialCurvature (normalizedRatio k ℓ) κ i * Y i i := by
  let v := Newton.diagonal Y
  have hp := sigma_pos (hkl.le.trans hℓ) hκ
  have hv := mul_pos (ratioScale_pos hkl hℓ) (div_pos (sigma_pos hℓ hκ) hp)
  have hl := (((pk_prime κ Y ℓ).fun_div (pk_prime κ Y k)
    (by simp only [zero_smul,add_zero,matrixPk_diag]; exact hp.ne')).const_mul
      (ratioScale n k ℓ)).rpow_const (p:=((ℓ-k:ℕ):ℝ)⁻¹)
        (Or.inl (by simp only [zero_smul,add_zero,matrixPk_diag]; exact hv.ne'))
  have hc (j : ℕ) : HasDerivAt (fun t : ℝ ↦ pk j (κ + t • v)) (fderiv ℝ (pk j) κ v) 0 :=
    (diff (sigma_smooth n j).contDiffAt).hasFDerivAt.hasLineDerivAt v
  have hr := (((hc ℓ).fun_div (hc k) (by simp only [zero_smul,add_zero]; exact hp.ne')).const_mul
    (ratioScale n k ℓ)).rpow_const (p:=((ℓ-k:ℕ):ℝ)⁻¹)
      (Or.inl (by simp only [zero_smul,add_zero]; exact hv.ne'))
  have h₁ := (diff (mixedRatio_smooth hkl hℓ hκ)).hasFDerivAt.hasLineDerivAt Y
  have h₂ := (diff (scaled_smooth (hkl.le.trans hℓ) hℓ (ratioScale_pos hkl hℓ) hκ)
    ).hasFDerivAt.hasLineDerivAt v
  have he := derivative_partial_sum (normalizedRatio k ℓ) κ v
  rw [(normalizedRatio_near hkl hℓ hκ).fderiv_eq] at he
  simp only [zero_smul,add_zero,matrixPk_diag] at hl
  simp only [zero_smul,add_zero] at hr
  exact ((h₁.unique hl).trans (hr.unique h₂)).trans he

theorem mixedRatio_homogeneous (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hκ : κ ∈ gammaPlus n) :
    ∀ᶠ t : ℝ in 𝓝 1, mixedRatio k ℓ (t • entries (diagonal κ)) =
      t * mixedRatio k ℓ (entries (diagonal κ)) := by
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have he : t • entries (diagonal κ) = entries (diagonal (t • κ)) := by
    ext i j
    simp [entries,diagonal_apply,mul_ite]
  have hp : t • κ ∈ gammaPlus n := fun i ↦ mul_pos ht (hκ i)
  rw [he,(mixedRatio_spectral hkl hℓ).diagonal_eq hp,(mixedRatio_spectral hkl hℓ).diagonal_eq hκ]
  exact normalizedRatio_homogeneous hkl hℓ hκ ht

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def ratioCurvature {c : Chart n U V} (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hf : c.Frame) (hκ : c.κ ∈ gammaPlus n) (Φ : ℝ → ℝ)
    (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) : Curvature c where
  F := mixedRatio k ℓ
  Φ := Φ
  w := partialCurvature (normalizedRatio k ℓ) c.κ
  smooth := by rw [Curvature.frame_entries hf]; exact mixedRatio_smooth hkl hℓ hκ
  outer := by
    rw [Curvature.frame_entries hf,(mixedRatio_spectral hkl hℓ).diagonal_eq hκ]
    exact hs _ (normalizedRatio_pos hkl hℓ hκ)
  homogeneous := by
    rw [Curvature.frame_entries hf]
    exact mixedRatio_homogeneous hkl hℓ hκ
  diagonal := by
    rw [Curvature.frame_entries hf]
    exact mixedRatio_derivative hkl hℓ hκ

theorem ratio_matrixSpeed_outer (hkl : k < ℓ) (hℓ : ℓ ≤ n) {Φ : ℝ → ℝ}
    (hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ Φ x) :
    MatrixSpeed (normalizedRatio (n:=n) k ℓ) Φ :=
  fun _ hf hκ ↦ ⟨ratioCurvature hkl hℓ hf hκ Φ hs,rfl,mixedRatio_spectral hkl hℓ,mixedRatio_mixed hkl hℓ⟩

theorem ratio_matrixSpeed (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    MatrixSpeed (normalizedRatio (n:=n) k ℓ) (fun y ↦ -y⁻¹) :=
  ratio_matrixSpeed_outer hkl hℓ fun _ hx ↦ (contDiffAt_id.inv hx.ne').neg

theorem ratio_matrixSpeed_direct (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    MatrixSpeed (normalizedRatio (n:=n) k ℓ) id :=
  ratio_matrixSpeed_outer hkl hℓ fun _ _ ↦ contDiffAt_id

end Evolution

end ParabolicCurvature
