import ParabolicCurvature.CurvaturePositive
import ParabolicCurvature.CurvatureConcavity

/-! # Concavity in the support Hessian for the two laws -/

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

def Law.radiiSpeed (L : Law) (F : (Fin n → ℝ) → ℝ) (b : ℝ) (r : Fin n → ℝ) :=
  L.speed (F (fun i ↦ (r i)⁻¹)) b

theorem Law.radii_concave (L : Law) (b : ℝ) (hF : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)) :
    ConcaveOn ℝ (gammaPlus n) (L.radiiSpeed F b) := by
  refine ⟨gammaPlus_convex n,?_⟩
  intro x hx y hy a d ha hd had
  have he := hc.2 hx hy ha hd had
  simp only [smul_eq_mul] at he ⊢
  cases L with
  | reciprocal =>
    change a * (inverseCurvature F x - b⁻¹) + d * (inverseCurvature F y - b⁻¹) ≤
      inverseCurvature F (a • x + d • y) - b⁻¹
    linarith [congrArg (· * b⁻¹) had]
  | direct =>
    have hv (r : Fin n → ℝ) : Law.direct.radiiSpeed F b r = b - (inverseCurvature F r)⁻¹ := by
      simp [radiiSpeed,speed,inverseCurvature]
    simp only [hv]
    let p : Fin 1 → ℝ := fun _ ↦ inverseCurvature F x
    let q : Fin 1 → ℝ := fun _ ↦ inverseCurvature F y
    have hp : p ∈ gammaPlus 1 := fun _ ↦ hF.inverse_positive hx
    have hq : q ∈ gammaPlus 1 := fun _ ↦ hF.inverse_positive hy
    have ht : (a * inverseCurvature F x + d * inverseCurvature F y)⁻¹ ≤
        a * (inverseCurvature F x)⁻¹ + d * (inverseCurvature F y)⁻¹ := by
      simpa [p,q] using inverse_monomial_convex {0} hp hq ha hd had
    have hm := (inv_le_inv₀ (hF.inverse_positive (gammaPlus_convex n hx hy ha hd had))
      (show 0 < a * inverseCurvature F x + d * inverseCurvature F y from
        gammaPlus_convex 1 hp hq ha hd had 0)).mpr he
    linarith [congrArg (· * b) had]

theorem SpectralRepresents.diagonal_upper (R : SpectralRepresents L F f G Ω)
    (hz : z ∈ Ω) (he : Newton.Frame (unitNormal z) e) (hF : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)) :
    G z ≤ L.radiiSpeed F (f (z.1.2.1,position z,z.1.1)) (fun i ↦ compression z e i i) := by
  have hp := R.positive_compression hz he
  let x := hp.isHermitian.eigenvalues
  let U := hp.isHermitian.eigenvectorUnitary
  have hx : x ∈ gammaPlus n := hp.eigenvalues_pos
  have hh : compression z e = U.val * Matrix.diagonal x * star U.val :=
    Evolution.real_spectral hp.isHermitian
  rw [R.value z hz e he x hx U hh,hh,Evolution.orthogonal_diagonal]
  refine Evolution.spectral_doubly ?_ (L.radii_concave _ hF hc) hx (Evolution.unitary_square_doubly U)
  intro y hy σ
  exact congrArg (fun A ↦ L.speed A _) (hF.symmetric _ (gammaPlus_inv hy) σ)

/-- Equation (5.5) is concave in the support Hessian. The direct law
also has this property when the inverse curvature function is concave. -/
theorem SpectralRepresents.hessian_concave (R : SpectralRepresents L F f G Ω)
    (hF : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    {u : Ambient n} {s : ℝ} {w : Ambient n} {X Y : Short.Endomorphism n} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : ((u,s,X),w) ∈ Ω) (hy : ((u,s,Y),w) ∈ Ω)
    (hz : ((u,s,a • X + b • Y),w) ∈ Ω) :
    a * G ((u,s,X),w) + b * G ((u,s,Y),w) ≤ G ((u,s,a • X + b • Y),w) := by
  obtain ⟨r, hr, e, he, hd⟩ := R.principal _ hz
  have h₁ := R.diagonal_upper hx he hF hc
  have h₂ := R.diagonal_upper hy he hF hc
  let d (A : Short.Endomorphism n) := fun i ↦ compression ((u,s,A),w) e i i
  have hp : d X ∈ gammaPlus n := fun i ↦ (R.positive_compression hx he).diag_pos
  have hq : d Y ∈ gammaPlus n := fun i ↦ (R.positive_compression hy he).diag_pos
  have hs : a • d X + b • d Y = r := by
    ext i
    have hh := congrArg (fun M : Evolution.SqMat n ↦ M i i) hd
    rw [Matrix.diagonal_apply_eq] at hh
    rw [← hh]
    simp [d,compression,inner_add_right,real_inner_smul_right]
  have ht := (L.radii_concave (f (s,position ((u,s,X),w),u)) hF hc).2 hp hq ha hb hab
  rw [hs] at ht
  rw [R.value _ hz _ he _ hr 1 (by simpa using hd)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans ht

end Analysis

end ParabolicCurvature
