import ParabolicCurvature.CurvatureFrame

/-! # Principal frames and mixed components in moving graph coordinates -/
noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature.Evolution

variable {n : ℕ}

private theorem change_Q (P Q : SqMat n) (r : Fin n → ℝ)
    (hr : r ∈ gammaPlus n) (hQ : P = diagonal r * Q) :
    Q = diagonal (fun i => (r i)⁻¹) * P := by
  rw [hQ,← Matrix.mul_assoc,diagonal_mul_diagonal]
  simp [fun i => (hr i).ne']

theorem change_principal (P Q A : SqMat n) (r : Fin n → ℝ)
    (hr : r ∈ gammaPlus n) (hQ : P = diagonal r * Q) (hA : P * A = Q) :
    P * A = diagonal (fun i => (r i)⁻¹) * P :=
  hA.trans (change_Q P Q r hr hQ)

theorem change_trace (P Q A b : SqMat n) (r : Fin n → ℝ)
    (hr : r ∈ gammaPlus n) (hP : IsUnit P.det)
    (hQ : P = diagonal r * Q) (hA : P * A = Q) (hb : b * A = 1) :
    (∑ i, b i i) = ∑ i, r i := by
  have he : P * b = diagonal r * P := by
    have hu : A * b = 1 := mul_eq_one_comm.mp hb
    have ht := change_principal P Q A r hr hQ hA
    have hv : diagonal r * (diagonal (fun i => (r i)⁻¹)) = 1 := by
      rw [diagonal_mul_diagonal]
      simp [fun i => (hr i).ne']
    rw [← mul_one (diagonal r * P),← hu,← Matrix.mul_assoc,Matrix.mul_assoc (diagonal r),
      ht,← Matrix.mul_assoc (diagonal r),hv,one_mul]
  have hh := congrArg (fun M => Matrix.trace (M * P⁻¹)) he
  rw [trace_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul P hP,
    one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv P hP,mul_one] at hh
  simpa [Matrix.trace] using hh

theorem change_ratio (P Q : SqMat n) (r : Fin n → ℝ)
    (hr : r ∈ gammaPlus n) (hQ : P = diagonal r * Q) (j : Fin n) :
    ∃ i, (∑ l, P l j * Q l j) / (∑ l, P l j * P l j) ≤ (r i)⁻¹ := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => (r i)⁻¹)
    ⟨j,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  have hp : 0 ≤ ∑ l, P l j * P l j := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases hp.eq_or_lt with he|he
  · rw [← he,div_zero]
    exact (inv_pos.mpr (hr i)).le
  rw [div_le_iff₀ he,Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [change_Q P Q r hr hQ,diagonal_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (hm l hl) (mul_self_nonneg _)

theorem smooth_inverse {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (R : U → SqMat n) (z : U) (hR : ContDiffAt ℝ ∞ R z) (hu : IsUnit (R z).det) :
    ContDiffAt ℝ ∞ (fun x => (R x)⁻¹) z := by
  have ht := (R z).isUnit_iff_isUnit_det.mpr hu
  have hh : ContDiffAt ℝ ∞ (Ring.inverse : SqMat n → SqMat n) (R z) := by
    change ContDiffAt ℝ ∞ Ring.inverse (ht.unit.val)
    exact contDiffAt_ringInverse ℝ _
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using! hh.comp z hR

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem smooth_entries_iff (R : U → SqMat n) (z : U) :
    ContDiffAt ℝ ∞ R z ↔ ∀ i j, ContDiffAt ℝ ∞ (fun x => R x i j) z := by
  let L : SqMat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    { toFun := entries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : Mat n →L[ℝ] SqMat n := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · intro h i j
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (L.contDiff.contDiffAt.comp z h) i) j
  intro h
  have he : ContDiffAt ℝ ∞ (L ∘ R) z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j
  exact P.contDiff.contDiffAt.comp z he

theorem smooth_inverse_entries (R : U → SqMat n) (z : U)
    (hR : ∀ i j, ContDiffAt ℝ ∞ (fun x => R x i j) z) (hu : IsUnit (R z).det) :
    ∀ i j, ContDiffAt ℝ ∞ (fun x => (R x)⁻¹ i j) z :=
  (smooth_entries_iff _ _).mp (smooth_inverse R z ((smooth_entries_iff _ _).mpr hR) hu)

theorem eventually_unit (R : U → SqMat n) (z : U)
    (hR : ∀ i j, ContDiffAt ℝ ∞ (fun x => R x i j) z) (hu : IsUnit (R z).det) :
    ∀ᶠ x in 𝓝 z, IsUnit (R x).det := by
  have hc := ((smooth_entries_iff _ _).mpr hR).continuousAt
  have hd : Continuous (fun x : SqMat n => x.det) := continuous_id.matrix_det
  have he : ContinuousAt (fun x => (R x).det) z := hd.continuousAt.comp hc
  exact (he.eventually_ne hu.ne_zero).mono fun _ h => isUnit_iff_ne_zero.mpr h

/-- The first and second forms determine the mixed components even
when the principal frame used to compute P and Q varies with the point. -/
theorem change_gram (P Q G H : SqMat n) (hG : G = Pᵀ * P)
    (hH : H = Pᵀ * Q) (hu : IsUnit G.det) :
    IsUnit P.det ∧ P * (G⁻¹ * H) = Q := by
  have hp := hu
  rw [hG,det_mul,det_transpose] at hp
  have ht := isUnit_of_mul_isUnit_left hp
  refine ⟨ht,?_⟩
  have he : Pᵀ * (P * (G⁻¹ * H)) = Pᵀ * Q := by
    rw [← Matrix.mul_assoc,← hG,Matrix.mul_nonsing_inv_cancel_left _ _ hu,hH]
  have hv := congrArg (fun M => Pᵀ⁻¹ * M) he
  rwa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_transpose P ht),
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_transpose P ht)] at hv

theorem change_unit (P Q A : SqMat n) (r : Fin n → ℝ)
    (hr : r ∈ gammaPlus n) (hP : IsUnit P.det)
    (hQ : P = diagonal r * Q) (hA : P * A = Q) : IsUnit A.det := by
  have hh := congrArg Matrix.det (change_principal P Q A r hr hQ hA)
  rw [det_mul,det_mul,det_diagonal] at hh
  have he : IsUnit (∏ i, (r i)⁻¹) :=
    isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hr i).ne')
  exact isUnit_of_mul_isUnit_right (hh.symm ▸ he.mul hP : IsUnit (P.det * A.det))

end ParabolicCurvature.Evolution
