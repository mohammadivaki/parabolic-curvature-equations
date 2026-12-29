import ParabolicCurvature.RootProjection
import ChristoffelMinkowski.MatrixSpeed

/-! # Evaluation of the Newton polynomials on spectral jets -/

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

open Newton

def radiusPolynomial (k : ℕ) (z : Point n) := Short.polynomial k (tangentState z)

theorem radiusPolynomial_smooth (k : ℕ) (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ (radiusPolynomial k) z :=
  (Short.polynomial_smooth k).contDiffAt.comp z (tangentState_smooth hz)

theorem newton_components (he : Frame (unitNormal z) e) (j : ℕ) :
    Components (unitNormal z) e (Short.newton (tangentState z) j)
      (Newton.tensor j (Evolution.entries (compression z e))) := by
  induction j with
  | zero =>
    refine ⟨fun v ↦ project_normal he.unit _,fun v i ↦ ?_⟩
    simp [Short.newton,tangentState,he.project_inner,Newton.tensor,Newton.diag,ite_mul]
  | succ j ih =>
    let A := Evolution.entries (compression z e)
    let Y := fun v ↦ Short.newton (tangentState z) j (tangentOperator z v)
    have hY : Components (unitNormal z) e Y (Newton.step (Newton.tensor j A) A) :=
      ih.comp (tangentOperator_components he)
    have ht : ambientScalar j Y = Newton.scalar j (Newton.tensor j A) A := by
      rw [ambientScalar,Newton.scalar,hY.trace he]
    refine ⟨fun v ↦ ?_,fun v i ↦ ?_⟩
    · change ⟪unitNormal z,ambientScalar j Y • project (unitNormal z) v - Y v⟫ = _
      rw [inner_sub_right,real_inner_smul_right,project_normal he.unit,hY.normal,mul_zero,sub_zero]
    change ⟪e i,ambientScalar j Y • project (unitNormal z) v - Y v⟫ =
      ∑ l, Newton.tensor (j+1) A i l * ⟪e l,v⟫
    rw [inner_sub_right,real_inner_smul_right,he.project_inner,hY.coord,ht]
    simp only [Newton.tensor,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]

theorem radiusPolynomial_frame (he : Frame (unitNormal z) e) (k : ℕ) :
    radiusPolynomial k z = Pinching.matrixPk k (Evolution.entries (compression z e)) := by
  cases k with
  | zero => rfl
  | succ j =>
    exact congrArg (· / ((j:ℝ)+1))
      (((newton_components he j).comp (tangentOperator_components he)).trace he)

theorem radiusPolynomial_eq (he : Frame (unitNormal z) e) {U : unitary (Evolution.SqMat n)}
    (hd : compression z e = U.val * Matrix.diagonal r * star U.val) (k : ℕ) :
    radiusPolynomial k z = pk k r := by
  have hh : Pinching.PrincipalMatrix r (Evolution.entries (compression z e)) := by
    refine ⟨U.val,star U.val,U.property.2,?_⟩
    change compression z e * U.val = _
    rw [hd,mul_assoc _ (star U.val),U.property.1,mul_one]
  rw [radiusPolynomial_frame he,hh.matrixPk_eq]

theorem radiusPolynomial_diagonal (he : Frame (unitNormal z) e)
    (hd : compression z e = Matrix.diagonal r) (k : ℕ) : radiusPolynomial k z = pk k r :=
  radiusPolynomial_eq he (U:=1) (by simpa using hd) k

end Analysis

end ParabolicCurvature
