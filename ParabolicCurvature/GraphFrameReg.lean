import ParabolicCurvature.GraphFrameGram
import ParabolicCurvature.GraphTangent

/-! # The shape operator in graph coordinates at the chart center -/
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

theorem gram_reg (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => P.gram B y i j) (t,0) :=
  (regD P.smoothX (0,Newton.direction B x i)).inner ℝ
    (regD P.smoothX (0,Newton.direction B x j))

theorem second_reg (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => P.second B y i j) (t,0) :=
  (regD P.smoothX (0,Newton.direction B x i)).inner ℝ
    (regD P.smoothN (0,Newton.direction B x j))

variable (he : B.s = u t) (hs : B.Strict)
include he hs

theorem gram_center : P.gram B (t,0) = 1 := by
  ext i j
  change ⟪P.Xcol B (t,0) i,P.Xcol B (t,0) j⟫ = _
  rw [Xcol,Xcol,P.center_X B he hs,P.center_X B he hs,
    (Newton.Frame.of_basis B x).orth,Matrix.one_apply]

theorem gram_unit : IsUnit (P.gram B (t,0)).det := by
  rw [P.gram_center B he hs,det_one]
  exact isUnit_one

theorem gram_near : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)), IsUnit (P.gram B y).det :=
  eventually_unit _ _ (P.gram_reg B) (P.gram_unit B he hs)

theorem shape_reg (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => P.shape B y i j) (t,0) := by
  have hh := smooth_inverse_entries _ _ (P.gram_reg B) (P.gram_unit B he hs)
  simp only [shape,Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hh i k).mul (P.second_reg B k j)

theorem shape_center :
    P.shape B (t,0) = diagonal (fun i => (B.radii x i)⁻¹) := by
  rw [shape,P.gram_center B he hs,inv_one,one_mul]
  ext i j
  change ⟪P.Xcol B (t,0) i,P.Ncol B (t,0) j⟫ = _
  rw [Xcol,Ncol,P.center_X B he hs,P.center_N B he hs,
    real_inner_smul_right,(Newton.Frame.of_basis B x).orth]
  by_cases hij : i = j
  · subst j; simp
  simp [hij]

theorem shape_unit : IsUnit (P.shape B (t,0)).det := by
  rw [P.shape_center B he hs,det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (hs x i).ne')

theorem principal (i j : Fin n) :
    (P.chart B).A i j (P.chart B).z = Chart.δ i j * (P.chart B).κ j := by
  change P.shape B (t,0) i j = Chart.δ i j * (B.radii x j)⁻¹
  rw [P.shape_center B he hs,Chart.δ]
  by_cases hij : i = j
  · subst j; simp
  simp [hij]

theorem change : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)),
    ∀ z : Directions n, P.N y = z.val →
    ∀ C : WeakLimit.Support (Ambient n) n, C.s = u (sliceTime t y.1) → C.Strict →
    ∃ R : SqMat n, IsUnit R.det ∧
      R * Matrix.of (field (P.chart B).A y) = diagonal (fun i => (C.radii z i)⁻¹) * R ∧
      traceB (P.inv B) y = ∑ i, C.radii z i ∧
      ∀ j, ∃ i, (P.chart B).h j j y / (P.chart B).g j j y ≤ (C.radii z i)⁻¹ := by
  filter_upwards [P.tangent,P.gram_near B he hs] with y ht hg
  intro z hz C hC hC'
  exact (P.identities B y z C hC' hg (ht z hz C hC hC')).2.2

end Analysis.GraphPatch
end ParabolicCurvature
