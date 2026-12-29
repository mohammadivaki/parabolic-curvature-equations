import ParabolicCurvature.RootFrame

/-! # Principal frames of the symmetric tangent form -/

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

def rotate (e : Fin n → Ambient n) (U : unitary (Evolution.SqMat n)) (i : Fin n) :=
  ∑ j, U.val j i • e j

theorem rotate_frame (he : Newton.Frame (unitNormal z) e) (U : unitary (Evolution.SqMat n)) :
    Newton.Frame (unitNormal z) (rotate e U) := by
  refine ⟨he.unit,?_,?_,?_⟩
  · intro i
    simp [rotate,inner_sum,real_inner_smul_right,he.normal]
  · intro i j
    have hu := congrArg (fun A : Evolution.SqMat n ↦ A i j) U.property.1
    simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      star_trivial,Matrix.one_apply] at hu
    simpa [rotate,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,he.orth,
      mul_ite,mul_comm] using hu
  intro v
  have hh (i : Fin n) : ∑ j, ⟪rotate e U j,v⟫ * U.val i j = ⟪e i,v⟫ := by
    have hu (k : Fin n) : ∑ j, U.val k j * U.val i j = if k = i then 1 else 0 := by
      simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply] using
        congrArg (fun A : Evolution.SqMat n ↦ A k i) U.property.2
    simp only [rotate,sum_inner,real_inner_smul_left,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm _ ⟪_,_⟫ _,← Finset.sum_mul,hu]
    simp [ite_mul]
  rw [← he.expansion v]
  conv_lhs =>
    enter [2,i]
    arg 2
    unfold rotate
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hh]

theorem compression_rotate (z : Point n) (e : Fin n → Ambient n)
    (U : unitary (Evolution.SqMat n)) :
    compression z (rotate e U) = star U.val * compression z e * U.val := by
  ext i j
  simp only [compression,rotate,Matrix.of_apply,map_sum,map_smul,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,star_trivial,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun a b ↦ U.val a i * (U.val b j * ⟪e b,z.1.2.2 (e a)⟫))]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem root_principal (hz : z ∈ rootDomain n) :
    ∃ r ∈ gammaPlus n, ∃ e : Fin n → Ambient n, Newton.Frame (unitNormal z) e ∧
      compression z e = Matrix.diagonal r := by
  obtain ⟨e,he⟩ := root_frame hz
  have hp := root_compression_positive hz he
  let U := hp.isHermitian.eigenvectorUnitary
  refine ⟨hp.isHermitian.eigenvalues,hp.eigenvalues_pos,rotate e U,rotate_frame he U,?_⟩
  rw [compression_rotate]
  conv_lhs => rw [Evolution.real_spectral hp.isHermitian]
  change star U.val * (U.val * _ * star U.val) * U.val = _
  rw [← mul_assoc,← mul_assoc,U.property.1,one_mul,mul_assoc,U.property.1,mul_one]

end Analysis

end ParabolicCurvature
