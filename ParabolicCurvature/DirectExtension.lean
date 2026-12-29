import ParabolicCurvature.DirectRatio
import ParabolicCurvature.DirectCharts
import ParabolicCurvature.RootSpeed

/-! # The smooth operator for the direct power law on the strict cone -/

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


variable {k ℓ : ℕ} {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

theorem powerDatum_pos (hψ : PositiveSmooth ψ) (q : ℝ) (s : ℝ) (hs : 0 < s)
    (x : Ambient n) (v : Ambient n) (hv : v ≠ 0) : 0 < powerDatum ψ q (s,x,v) :=
  mul_pos (Real.rpow_pos_of_pos hs _) (hψ.positive ⟨_,angle_unit hv⟩)

theorem powerDatum_smooth (hψ : PositiveSmooth ψ) (q : ℝ) (s : ℝ) (hs : 0 < s)
    (x : Ambient n) (v : Ambient n) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (powerDatum ψ q) (s,x,v) := by
  have hc : ContDiffAt ℝ ∞ (angular ψ) v :=
    (hψ.smooth ⟨_,angle_unit hv⟩).comp v (f:=angle) (angle_smooth hv)
  exact (contDiffAt_fst.rpow_const_of_ne hs.ne').mul
    (hc.comp (s,x,v) (f:=fun y : Args (Ambient n) ↦ y.2.2) contDiffAt_snd.snd)

theorem power_extended_root (hk : 1 ≤ k) (hkn : k ≤ n) (hψ : PositiveSmooth ψ) (q : ℝ) :
    ExtendedSpeed .direct (normalizedRoot k) (powerDatum ψ q)
      (rootSpeed .direct k (powerDatum ψ q)) (rootDomain n) :=
  rootSpeed_extended _ hk hkn (fun s hs x _ ↦ powerDatum_pos hψ q s hs x)
    (fun s hs x _ ↦ powerDatum_smooth hψ q s hs x)

def ratioCurvature (k ℓ : ℕ) (z : Point n) :=
  (ratioScale n k ℓ * (radiusPolynomial (n-ℓ) z / radiusPolynomial (n-k) z))^(((ℓ-k:ℕ):ℝ)⁻¹)

theorem ratioCurvature_smooth (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ (ratioCurvature k ℓ) z := by
  have ht := radiusPolynomial_pos (Nat.sub_le n k) hz
  have hp := mul_pos (ratioScale_pos hkl hℓ)
    (div_pos (radiusPolynomial_pos (Nat.sub_le n ℓ) hz) ht)
  exact (contDiffAt_const.mul ((radiusPolynomial_smooth (n-ℓ) hz).div
    (radiusPolynomial_smooth (n-k) hz) ht.ne')).rpow_const_of_ne hp.ne'

theorem ratioCurvature_eq (hkl : k < ℓ) (hℓ : ℓ ≤ n) (he : Newton.Frame (unitNormal z) e)
    (hr : r ∈ gammaPlus n) {U : unitary (Evolution.SqMat n)}
    (hd : compression z e = U.val * Matrix.diagonal r * star U.val) :
    ratioCurvature k ℓ z = normalizedRatio k ℓ (fun i ↦ (r i)⁻¹) := by
  have hp {m : ℕ} (hm : m ≤ n) :
      sigma m (fun i ↦ (r i)⁻¹) = pk (n-m) r / pk n r :=
    (eq_div_iff (pk_pos le_rfl hr).ne').mpr (pk_inv_mul_top hm hr)
  rw [ratioCurvature,radiusPolynomial_eq he hd,radiusPolynomial_eq he hd,
    normalizedRatio_eq_scaled hkl hℓ (gammaPlus_inv hr),scaledQuotient,
    hp hℓ,hp (hkl.le.trans hℓ),div_div_div_cancel_right₀ (pk_pos le_rfl hr).ne']

def ratioSpeed (k ℓ : ℕ) (ψ : Ambient n → ℝ) (q : ℝ) (z : Point n) :=
  powerDatum ψ q (z.1.2.1,position z,z.1.1) - ratioCurvature k ℓ z

theorem power_extended_ratio (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hψ : PositiveSmooth ψ) (q : ℝ) :
    ExtendedSpeed .direct (normalizedRatio k ℓ) (powerDatum ψ q)
      (ratioSpeed k ℓ ψ q) (rootDomain n) := by
  refine ⟨rootDomain_contains n,rootDomain_open n,?_,fun _ hz ↦ hz.1,
    fun _ hz ↦ hz.2.1,fun _ hz ↦ root_principal hz,?_⟩
  · intro z hz
    have hf : ContDiffAt ℝ ∞ (fun w : Point n ↦ powerDatum ψ q (w.1.2.1,position w,w.1.1)) z :=
      (powerDatum_smooth hψ q _ hz.2.1 (position z) _ hz.1).comp z
        (f:=fun w : Point n ↦ (w.1.2.1,position w,w.1.1))
        (contDiffAt_fst.snd.fst.prodMk ((root_position_smooth hz).prodMk contDiffAt_fst.fst))
    exact (hf.sub (ratioCurvature_smooth hkl hℓ hz)).contDiffWithinAt
  intro z _ e he r hr U hd
  rw [ratioSpeed,ratioCurvature_eq hkl hℓ he hr hd]
  rfl

end Analysis

end ParabolicCurvature
