import ParabolicCurvature.CurvatureVariation

/-! # The off-diagonal derivatives of the support speed -/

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
set_option maxHeartbeats 600000

def signMatrix (i : Fin n) : Evolution.SqMat n :=
  diagonal (fun k ↦ if i = k then (-1:ℝ) else 1)

theorem signMatrix_self (i : Fin n) : star (signMatrix i) = signMatrix i :=
  (isHermitian_diagonal _).eq

theorem signMatrix_unitary (i : Fin n) : signMatrix i ∈ unitary (Evolution.SqMat n) := by
  have he : signMatrix i * signMatrix i = 1 := by
    rw [signMatrix,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext j
    by_cases hj : i = j <;> simp [hj]
  exact ⟨by rw [signMatrix_self,he],by rw [signMatrix_self,he]⟩

theorem signMatrix_flip (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    signMatrix i * (diagonal r + t • axisSym i j) * star (signMatrix i) =
      diagonal r + (-t) • axisSym i j := by
  rw [signMatrix_self,signMatrix]
  ext k l
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hk : i = k
  · subst k
    by_cases hl : i = l
    · subst l; simp [axisSym,hij.symm]
    simp [axisSym,hl,hij.symm]
  by_cases hl : i = l
  · subst l; simp [axisSym,hk,Ne.symm hk]
  simp [axisSym,hk,hl]

theorem SpectralRepresents.off_diagonal (R : SpectralRepresents L F f G Ω)
    (ho : IsOpen Ω) (hz : z ∈ Ω) (hg : DifferentiableAt ℝ G z)
    (he : Newton.Frame (unitNormal z) e) (hr : r ∈ gammaPlus n) (hd : compression z e = diagonal r)
    {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ G z (increment (e i) (e j)) = 0 := by
  let Y := increment (e i) (e j)
  let W : unitary (Evolution.SqMat n) := ⟨signMatrix i,signMatrix_unitary i⟩
  have hv := (tendsto_increment z Y).eventually (ho.eventually_mem hz)
  have ht : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  have heq : (fun t : ℝ ↦ G (z + t • Y)) =ᶠ[𝓝 0] fun t ↦ G (z + (-t) • Y) := by
    filter_upwards [hv,ht.eventually hv,Evolution.positive_diagonal_line hr (axisSym_hermitian i j)]
      with t h₁ h₂ hp
    let x := hp.isHermitian.eigenvalues
    let U := hp.isHermitian.eigenvectorUnitary
    have hx : x ∈ gammaPlus n := hp.eigenvalues_pos
    have ha : compression (z + t • Y) e = U.val * diagonal x * star U.val := by
      rw [compression_increment he,hd]
      exact Evolution.real_spectral hp.isHermitian
    have hb : compression (z + (-t) • Y) e =
        (W * U).val * diagonal x * star (W * U).val := by
      rw [compression_increment he,hd,← signMatrix_flip r hij t]
      have hq : diagonal r + t • axisSym i j = U.val * diagonal x * star U.val :=
        Evolution.real_spectral hp.isHermitian
      rw [hq]
      change _ = (signMatrix i * U.val) * diagonal x * star (signMatrix i * U.val)
      rw [star_mul]
      simp only [mul_assoc]
    have hfr (a : ℝ) : Newton.Frame (unitNormal (z + a • Y)) e := by
      rw [increment_normal]
      exact he
    rw [R.value _ h₁ _ (hfr t) _ hx U ha,R.value _ h₂ _ (hfr (-t)) _ hx (W * U) hb,
      increment_prescribed,increment_prescribed]
  have hder := derivative_increment hg Y
  have hder' := hder.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hq := hder.unique (hder'.congr_of_eventuallyEq heq)
  change fderiv ℝ G z Y = 0
  linarith

end Analysis

end ParabolicCurvature
