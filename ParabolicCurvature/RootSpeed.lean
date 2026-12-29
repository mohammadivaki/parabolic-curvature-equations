import ParabolicCurvature.RootNewton
import ParabolicCurvature.RootRotate

/-! # The root of the elementary symmetric polynomial in radii coordinates -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {L : Law}
    {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {k : ℕ}

/-- The identity σₖ(1/r) = σₙ₋ₖ(r) / σₙ(r) avoids differentiating any
choice of eigenvectors, including at a repeated radius. -/
def rootCurvature (k : ℕ) (z : Point n) :=
  (n:ℝ) * ((radiusPolynomial (n-k) z / radiusPolynomial n z) / n.choose k)^((k:ℝ)⁻¹)

theorem radiusPolynomial_pos (hk : k ≤ n) (hz : z ∈ rootDomain n) :
    0 < radiusPolynomial k z := by
  obtain ⟨r,hr,e,he,hd⟩ := root_principal hz
  rw [radiusPolynomial_diagonal he hd]
  exact pk_pos hk hr

theorem rootCurvature_smooth (hkn : k ≤ n) (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ (rootCurvature k) z := by
  have ht := radiusPolynomial_pos le_rfl hz
  have hb : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hp := div_pos (div_pos (radiusPolynomial_pos (Nat.sub_le n k) hz) ht) hb
  exact contDiffAt_const.mul ((((radiusPolynomial_smooth (n-k) hz).div
    (radiusPolynomial_smooth n hz) ht.ne').div_const _).rpow_const_of_ne hp.ne')

theorem rootCurvature_eq (hkn : k ≤ n) (he : Newton.Frame (unitNormal z) e)
    (hr : r ∈ gammaPlus n) {U : unitary (Evolution.SqMat n)}
    (hd : compression z e = U.val * Matrix.diagonal r * star U.val) :
    rootCurvature k z = normalizedRoot k (fun i ↦ (r i)⁻¹) := by
  have hp : sigma k (fun i ↦ (r i)⁻¹) = pk (n-k) r / pk n r :=
    (eq_div_iff (pk_pos le_rfl hr).ne').mpr (pk_inv_mul_top hkn hr)
  rw [rootCurvature,radiusPolynomial_eq he hd,radiusPolynomial_eq he hd,
    normalizedRoot,normalizedSigma,hp]

theorem rootCurvature_pos (hk : 1 ≤ k) (hkn : k ≤ n) (hz : z ∈ rootDomain n) :
    0 < rootCurvature k z := by
  obtain ⟨r,hr,e,he,hd⟩ := root_principal hz
  rw [rootCurvature_eq hkn he hr (U:=1) (by simpa using hd)]
  exact (normalizedRoot_structure_i hk hkn).positive _ (gammaPlus_inv hr)

def rootSpeed (L : Law) (k : ℕ) (f : PrescribedData n) (z : Point n) :=
  L.speed (rootCurvature k z) (f (z.1.2.1,position z,z.1.1))

theorem rootSpeed_spectral (L : Law) (hkn : k ≤ n) (f : PrescribedData n) :
    SpectralRepresents L (normalizedRoot k) f (rootSpeed L k f) (rootDomain n) := by
  refine ⟨fun _ hz ↦ hz.1, fun _ hz ↦ hz.2.1, fun _ hz ↦ root_principal hz,?_⟩
  intro z _ e he r hr U hd
  rw [rootSpeed,rootCurvature_eq hkn he hr hd]

theorem rootSpeed_extended (L : Law) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 → 0 < f (s,x,u))
    (hs : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, x ≠ 0 → ∀ u : Ambient n, u ≠ 0 →
      ContDiffAt ℝ ∞ f (s,x,u)) :
    ExtendedSpeed L (normalizedRoot k) f (rootSpeed L k f) (rootDomain n) := by
  refine ⟨rootDomain_contains n,rootDomain_open n,?_,rootSpeed_spectral L hkn f⟩
  intro z hz
  have hn := position_ne_zero hz.1 hz.2.1
  have hf : ContDiffAt ℝ ∞ (fun w : Point n ↦ f (w.1.2.1,position w,w.1.1)) z :=
    (hs _ hz.2.1 _ hn _ hz.1).comp z
      (contDiffAt_fst.snd.fst.prodMk ((root_position_smooth hz).prodMk contDiffAt_fst.fst))
  apply ContDiffAt.contDiffWithinAt
  cases L with
  | reciprocal =>
    exact ((rootCurvature_smooth hkn hz).inv (rootCurvature_pos hk hkn hz).ne').sub
      (hf.inv (hp _ hz.2.1 _ hn _ hz.1).ne')
  | direct => exact hf.sub (rootCurvature_smooth hkn hz)

end Analysis

end ParabolicCurvature
