import ParabolicCurvature.GraphFrameDefs

/-! # The tangent change of frame at an arbitrary point of the graph patch -/
noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis.GraphPatch
open ParabolicCurvature.Evolution

variable {n : ℕ} {u : ℝ → Ambient n → ℝ} {t : ℝ} {x : Directions n}
    {G : Point n → ℝ} (P : GraphPatch G u t x)
    (B : WeakLimit.Support (Ambient n) n)

theorem decompose (z : Directions n) (v : Ambient n) :
    v = (∑ i, ⟪Newton.direction B z i,v⟫ • Newton.direction B z i) + ⟪z.val,v⟫ • z.val := by
  let w : Tangent z := ⟨Newton.project z.val v,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Newton.project_normal (unit_norm z) v)⟩
  have he (i) : ⟪Newton.basis B z i,w⟫ = ⟪Newton.direction B z i,v⟫ := by
    change ⟪Newton.direction B z i,Newton.project z.val v⟫ = _
    rw [Newton.project,inner_sub_right,real_inner_smul_right,
      real_inner_comm z.val (Newton.direction B z i),Newton.perpendicular,mul_zero,sub_zero]
  have hv := (Newton.basis B z).sum_repr' w
  simp only [he] at hv
  have hx : ∑ i, ⟪Newton.direction B z i,v⟫ • Newton.direction B z i =
      v - ⟪z.val,v⟫ • z.val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using!
      congrArg (fun z : Tangent z => z.val) hv
  rw [hx,sub_add_cancel]

theorem tangent_sum (z : Directions n) (v : Ambient n) (hv : ⟪z.val,v⟫ = 0) :
    v = ∑ i, ⟪Newton.direction B z i,v⟫ • Newton.direction B z i := by
  simpa only [hv,zero_smul,add_zero] using decompose B z v

theorem tangent_inner (z : Directions n) (v w : Ambient n) (hv : ⟪z.val,v⟫ = 0) :
    ⟪v,w⟫ = ∑ i, ⟪Newton.direction B z i,v⟫ * ⟪Newton.direction B z i,w⟫ := by
  calc
    _ = ⟪∑ i, ⟪Newton.direction B z i,v⟫ • Newton.direction B z i,w⟫ :=
      congrArg (fun a => ⟪a,w⟫) (tangent_sum B z v hv)
    _ = _ := by simp only [sum_inner,real_inner_smul_left]

def columns (z : Directions n) (v : Fin n → Ambient n) : SqMat n :=
  Matrix.of (fun i j => ⟪Newton.direction B z i,v j⟫)

theorem gram_product (z : Directions n) (v w : Fin n → Ambient n)
    (hv : ∀ i, ⟪z.val,v i⟫ = 0) :
    Matrix.of (fun i j => ⟪v i,w j⟫) = (columns B z v)ᵀ * columns B z w := by
  ext i j
  rw [Matrix.mul_apply]
  exact tangent_inner B z (v i) (w j) (hv i)

theorem columns_expand (z : Directions n) (v w : Fin n → Ambient n)
    (hv : ∀ i, ⟪z.val,v i⟫ = 0) (hw : ∀ i, ⟪z.val,w i⟫ = 0)
    (A : SqMat n) (he : columns B z v * A = columns B z w) (j : Fin n) :
    w j = ∑ i, A i j • v i := by
  calc
    _ = ∑ l, columns B z w l j • Newton.direction B z l := tangent_sum B z _ (hw j)
    _ = ∑ l, (∑ i, columns B z v l i * A i j) • Newton.direction B z l := by
      rw [← he]; simp only [Matrix.mul_apply]
    _ = _ := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = A i j • ∑ l, columns B z v l i • Newton.direction B z l := by
          simp only [Finset.smul_sum,smul_smul,mul_comm]
        _ = A i j • v i := congrArg (A i j • ·) (tangent_sum B z _ (hv i)).symm

/-- Tangent and curvature identities in the principal frame of z,
without assuming this frame varies smoothly. -/
theorem identities (y : PatchSpace n) (z : Directions n) (C : WeakLimit.Support (Ambient n) n)
    (hs : C.Strict) (hG : IsUnit (P.gram B y).det)
    (h : ∀ v : Ambient n, ⟪z.val,D (0,v) P.X y⟫ = 0 ∧ ⟪z.val,D (0,v) P.N y⟫ = 0 ∧
      ∀ i, ⟪Newton.direction C z i,D (0,v) P.X y⟫ =
        C.radii z i * ⟪Newton.direction C z i,D (0,v) P.N y⟫) :
    (∀ i, ⟪P.Xcol B y i,z.val⟫ = 0) ∧
    (∀ j, P.Ncol B y j = ∑ i, P.shape B y i j • P.Xcol B y i) ∧
    ∃ R : SqMat n, IsUnit R.det ∧
      R * P.shape B y = Matrix.diagonal (fun i => (C.radii z i)⁻¹) * R ∧
      traceB (P.inv B) y = ∑ i, C.radii z i ∧
      ∀ j, ∃ i, (P.chart B).h j j y / (P.chart B).g j j y ≤ (C.radii z i)⁻¹ := by
  let R := columns C z (P.Xcol B y)
  let Q := columns C z (P.Ncol B y)
  have hx (i) : ⟪z.val,P.Xcol B y i⟫ = 0 := (h _).1
  have hn (i) : ⟪z.val,P.Ncol B y i⟫ = 0 := (h _).2.1
  have he : R = diagonal (C.radii z) * Q := by
    ext i j
    rw [diagonal_mul]
    exact (h (Newton.direction B x j)).2.2 i
  have hg : P.gram B y = Rᵀ * R := gram_product C z _ _ hx
  have hh : P.second B y = Rᵀ * Q := gram_product C z _ _ hx
  obtain ⟨hR,hA⟩ := change_gram R Q _ _ hg hh hG
  have hu := change_unit R Q (P.shape B y) (C.radii z) (hs z) hR he hA
  refine ⟨fun i => (real_inner_comm _ _).trans (hx i),
    columns_expand C z _ _ hx hn _ hA,R,hR,change_principal R Q _ _ (hs z) he hA,
    change_trace R Q _ (P.shape B y)⁻¹ _ (hs z) hR he hA (Matrix.nonsing_inv_mul _ hu),?_⟩
  intro j
  change ∃ i, P.second B y j j / P.gram B y j j ≤ _
  rw [hg,hh,Matrix.mul_apply,Matrix.mul_apply]
  exact change_ratio R Q _ (hs z) he j

end Analysis.GraphPatch
end ParabolicCurvature
