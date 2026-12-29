import ParabolicCurvature.QuadTangent

/-! # The mixed shape operator and its inverse in a principal chart -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Patch
variable {Q : Model Z} (P : Patch Q R u t x)

open Matrix

def Xcol (z : FrameSpace n) (i : Fin n) := D (0,axis i) P.X z
def Ncol (z : FrameSpace n) (i : Fin n) := D (0,axis i) P.N z

def gram (z : FrameSpace n) : SqMat n := Matrix.of fun i j => Q.B (P.Xcol z i) (P.Xcol z j)
def second (z : FrameSpace n) : SqMat n := Matrix.of fun i j => Q.B (P.Xcol z i) (P.Ncol z j)
def shape (z : FrameSpace n) : SqMat n := (P.gram z)⁻¹ * P.second z

def chart : Chart n (FrameSpace n) (Ambient (n+1)) where
  z := (t,0)
  t := (1,0)
  e i := (0,axis i)
  X := P.X
  N := P.N
  B := Q.B
  K := Q.K
  σ := m.σ
  κ := R.curvature u t x
  A i j z := P.shape z i j

def inv : MatrixField (FrameSpace n) n := fun i j z => (P.shape z)⁻¹ i j

theorem gram_reg (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => P.gram z i j) (t,0) :=
  (Q.B.contDiff.contDiffAt.comp _ (regD P.smoothX (0,axis i))).clm_apply
    (regD P.smoothX (0,axis j))

theorem second_reg (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => P.second z i j) (t,0) :=
  (Q.B.contDiff.contDiffAt.comp _ (regD P.smoothX (0,axis i))).clm_apply
    (regD P.smoothN (0,axis j))

variable (ht : Z.Tilt R)
include ht

theorem gram_center : P.gram (t,0) = 1 := by
  ext i j
  change Q.B (P.Xcol _ _) (P.Xcol _ _) = _
  rw [Xcol,Xcol,(P.center_pair ht i).1,(P.center_pair ht j).1,P.basis.inner,Matrix.one_apply]
  rfl

theorem gram_unit : IsUnit (P.gram (t,0)).det := by
  rw [P.gram_center ht,det_one]
  exact isUnit_one

theorem gram_near : ∀ᶠ z in 𝓝 (t,(0 : Coord n)), IsUnit (P.gram z).det :=
  eventually_unit _ _ P.gram_reg (P.gram_unit ht)

theorem shape_reg (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => P.shape z i j) (t,0) := by
  have hh := smooth_inverse_entries _ _ P.gram_reg (P.gram_unit ht)
  simp only [shape,Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hh i k).mul (P.second_reg k j)

theorem shape_center : P.shape (t,0) = diagonal (R.curvature u t x) := by
  rw [shape,P.gram_center ht,inv_one,one_mul]
  ext i j
  change Q.B (P.Xcol _ _) (P.Ncol _ _) = _
  rw [Xcol,Ncol,(P.center_pair ht i).1,(P.center_pair ht j).2,map_smul,smul_eq_mul,
    P.basis.inner,Chart.δ]
  by_cases hij : i = j
  · subst j; simp
  simp [hij]

theorem shape_unit : IsUnit (P.shape (t,0)).det := by
  rw [P.shape_center ht,det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (R.convex _ P.center_data.admissible i).ne')

theorem principal (i j : Fin n) : P.chart.A i j P.chart.z = Chart.δ i j * P.chart.κ j := by
  change P.shape (t,0) i j = Chart.δ i j * R.curvature u t x j
  rw [P.shape_center ht,Chart.δ]
  by_cases hij : i = j
  · subst j; simp
  simp [hij]

theorem inverse : Inverse P.chart P.inv := by
  have hu := P.shape_unit ht
  have hr := P.shape_reg ht
  refine ⟨smooth_inverse_entries _ _ hr hu,?_⟩
  intro i j
  filter_upwards [eventually_unit _ _ hr hu] with y hy
  have hv := congrArg (fun M => M i j) (Matrix.nonsing_inv_mul (P.shape y) hy)
  rw [Matrix.mul_apply,Matrix.one_apply] at hv
  exact hv

/-- All quantities are compared with the frame of the nearby point.
No smooth choice of principal directions is needed. -/
theorem change (hκ : Z.Principal R) : ∀ᶠ y in 𝓝 (t,(0 : Coord n)),
    (∀ i, Q.B (P.Xcol y i) (P.N y) = 0 ∧ Q.B (P.Xcol y i) (P.X y) = 0) ∧
    (∀ j, P.Ncol y j = ∑ i, P.shape y i j • P.Xcol y i) ∧
    ∃ U : SqMat n, IsUnit U.det ∧
      U * P.shape y = diagonal (R.curvature u (sliceTime t y.1) (P.label y)) * U ∧
      traceB P.inv y = ∑ i, (R.curvature u (sliceTime t y.1) (P.label y) i)⁻¹ ∧
      ∀ j, ∃ i, P.chart.h j j y / P.chart.g j j y ≤
        R.curvature u (sliceTime t y.1) (P.label y) i := by
  filter_upwards [P.law,P.spatial ht,P.gram_near ht] with y hl hc hg
  let s := u (sliceTime t y.1)
  let z := P.label y
  let κ := R.κ (data s z.val)
  let r : Coord n := fun i => (κ i)⁻¹
  have hpos : κ ∈ gammaPlus n := R.convex _ hl.1.admissible
  have hr : r ∈ gammaPlus n := fun i => inv_pos.mpr (hpos i)
  obtain ⟨A⟩ := Q.basis ht hκ hl.1.smooth hl.1.admissible hl.1.height
  let U := A.columns (P.Xcol y)
  let V := A.columns (P.Ncol y)
  choose k hk hx hn using fun i => hc (axis i)
  have h₁ (i) : PrincipalBasis.tangential (Q:=Q) (s:=s) (x:=z) (P.Xcol y i) := by
    rw [Xcol,hx]
    exact A.tangent_graph (hk i)
  have h₂ (i) : PrincipalBasis.tangential (Q:=Q) (s:=s) (x:=z) (P.Ncol y i) := by
    rw [Ncol,hn]
    exact A.tangent_normal (hk i)
  have hU : V = diagonal κ * U := by
    ext i j
    rw [diagonal_mul]
    change A.proj (P.Ncol y j) i = κ i * A.proj (P.Xcol y j) i
    rw [Xcol,Ncol,hx,hn]
    exact A.component (hk j) i
  have he : U = diagonal r * V := by
    rw [hU,← Matrix.mul_assoc,diagonal_mul_diagonal]
    simp [r,fun i => (hpos i).ne']
  have hG : P.gram y = Uᵀ * U := A.gram_product _ _ h₁
  have hH : P.second y = Uᵀ * V := A.gram_product _ _ h₁
  obtain ⟨hu,hA⟩ := change_gram U V _ _ hG hH hg
  have hv := change_unit U V (P.shape y) r hr hu he hA
  refine ⟨?_,A.columns_expand _ _ h₁ h₂ _ hA,U,hu,hA.trans hU,
    change_trace U V _ (P.shape y)⁻¹ _ hr hu he hA (Matrix.nonsing_inv_mul _ hv),?_⟩
  · intro i
    rw [hl.2.1,hl.2.2,Q.sym (P.Xcol y i),Q.sym (P.Xcol y i)]
    exact h₁ i
  intro j
  change ∃ i, P.second y j j / P.gram y j j ≤ κ i
  rw [hG,hH,Matrix.mul_apply,Matrix.mul_apply]
  simpa only [r,inv_inv] using! change_ratio U V _ hr he j

end Patch

end ParabolicCurvature.Analysis.Polar
