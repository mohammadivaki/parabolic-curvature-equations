import ParabolicCurvature.CurvatureLine
import ParabolicCurvature.SupportEquation

/-! # A smooth spectral law on a neighborhood of the admissible jets -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {L : Law}
    {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

/-- Normalize the (possibly nonunit) normal in an open set of jets. -/
def unitNormal (z : Point n) := ‖z.1.1‖⁻¹ • z.1.1

/-- Symmetric part of the endomorphism restricted to the tangent hyperplane. -/
def compression (z : Point n) (e : Fin n → Ambient n) : Evolution.SqMat n :=
  Matrix.of fun i j ↦ (⟪e i,z.1.2.2 (e j)⟫ + ⟪e j,z.1.2.2 (e i)⟫) / 2

/-- Spectral representation in an open set of jets. A principal frame is
required only pointwise. No regular choice of eigenvectors is assumed. -/
structure SpectralRepresents (L : Law) (F : (Fin n → ℝ) → ℝ) (f : PrescribedData n)
    (G : Point n → ℝ) (Ω : Set (Point n)) : Prop where
  normal : ∀ z ∈ Ω, z.1.1 ≠ 0
  support : ∀ z ∈ Ω, 0 < z.1.2.1
  principal : ∀ z ∈ Ω, ∃ r ∈ gammaPlus n, ∃ e : Fin n → Ambient n,
    Newton.Frame (unitNormal z) e ∧ compression z e = diagonal r
  value : ∀ z ∈ Ω, ∀ e : Fin n → Ambient n, Newton.Frame (unitNormal z) e →
    ∀ x ∈ gammaPlus n, ∀ U : unitary (Evolution.SqMat n),
    compression z e = U.val * diagonal x * star U.val →
    G z = L.speed (F (fun i ↦ (x i)⁻¹)) (f (z.1.2.1,position z,z.1.1))

theorem tangent_expand (he : Newton.Frame (unitNormal z) e)
    {v : Ambient n} (hv : ⟪z.1.1,v⟫ = 0) : ∑ i, ⟪e i,v⟫ • e i = v := by
  rw [he.expansion,Newton.project,unitNormal,real_inner_smul_left,hv]
  simp

theorem tangent_component (he : Newton.Frame (unitNormal z) e)
    {v : Directions n} (hv : ⟪z.1.1,v.val⟫ = 0) : ∃ i, ⟪e i,v.val⟫ ≠ 0 := by
  by_contra! h
  have hh := tangent_expand he hv
  simp [h] at hh
  have hu := unit_norm v
  rw [← hh,norm_zero] at hu
  norm_num at hu

theorem compression_quadratic (z : Point n) (e : Fin n → Ambient n) (a : Fin n → ℝ) :
    ⟪∑ i, a i • e i,z.1.2.2 (∑ i, a i • e i)⟫ =
      ∑ i, ∑ j, a i * a j * compression z e i j := by
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    compression,Matrix.of_apply]
  have he : (∑ i, ∑ j, a i * (a j * ⟪e j,z.1.2.2 (e i)⟫)) =
      ∑ i, ∑ j, a i * (a j * ⟪e i,z.1.2.2 (e j)⟫) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib, mul_assoc]
  rw [he]
  ring

theorem SpectralRepresents.strict (R : SpectralRepresents L F f G Ω) (hz : z ∈ Ω) :
    StrictJet z := by
  refine ⟨R.support z hz,?_⟩
  intro v hv
  obtain ⟨r, hr, e, he, hd⟩ := R.principal z hz
  obtain ⟨j,hj⟩ := tangent_component he hv
  have hh := compression_quadratic z e (fun i ↦ ⟪e i,v.val⟫)
  rw [tangent_expand he hv,hd] at hh
  simp only [Matrix.diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← sq] at hh
  rw [hh]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hr i).le)
    ⟨j,Finset.mem_univ j,mul_pos (sq_pos_of_ne_zero hj) (hr j)⟩

theorem SpectralRepresents.represents (R : SpectralRepresents L F f G Ω) :
    Represents L F f G Ω := by
  refine ⟨fun _ _ _ hz ↦ R.strict hz,?_⟩
  intro z hz r hr
  obtain ⟨hp,e,he,hd⟩ := hr
  have hu : unitNormal z = z.1.1 := by rw [unitNormal,he.unit,inv_one,one_smul]
  apply R.value z hz e (hu.symm ▸ he) r hp 1
  ext i j
  have hd' (a b : Fin n) : ⟪e a,z.1.2.2 (e b)⟫ = Newton.diag r a b :=
    congrFun (congrFun hd a) b
  by_cases hij : i = j
  · subst j
    simp [compression,hd',Newton.diag]
  simp [compression,hd',Newton.diag,hij,Ne.symm hij]

end Analysis

end ParabolicCurvature
