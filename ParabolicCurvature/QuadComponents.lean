import ParabolicCurvature.QuadFrame

/-! # The change of principal frame on the tangent space -/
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

namespace PrincipalBasis
open Matrix
variable {Q : Model Z} {κ : Coord n} (P : PrincipalBasis Q s x κ)

def proj : Ambient (n+1) →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i => Q.B (P.E i)

def tangential (v : Ambient (n+1)) : Prop :=
  Q.B (Z.normal s x.val) v = 0 ∧ Q.B (Z.graph s x.val) v = 0

include P in
theorem tangent_graph {v : Ambient n} (hv : v ∈ Tangent x) :
    tangential (Q:=Q) (s:=s) (x:=x) (fderiv ℝ (Z.graph s) x.val v) :=
  ⟨(Q.metric _ _).symm.trans (P.regular.orthogonal hv), Q.position_derivative P.regular hv⟩

theorem tangent_sum {v : Ambient (n+1)} (hv : tangential (Q:=Q) (s:=s) (x:=x) v) :
    v = ∑ i, P.proj v i • P.E i := by
  simpa only [hv.1,hv.2,mul_zero,zero_smul,add_zero] using! P.expand v

theorem principal_component {v : Ambient n} (hv : v ∈ Tangent x) :
    fderiv ℝ (Z.normal s) x.val v =
      ∑ i, (κ i * P.proj (fderiv ℝ (Z.graph s) x.val v) i) • P.E i := by
  let L := fderiv ℝ (Z.graph s) x.val
  let c := P.proj (L v)
  have he : v = ∑ i, c i • (P.d i).val := by
    refine P.regular.injective hv ((Tangent x).sum_mem fun i _ =>
      (Tangent x).smul_mem _ (P.d i).prop) ?_
    simp only [map_sum,map_smul]
    exact P.tangent_sum (P.tangent_graph hv)
  calc
    _ = ∑ i, c i • fderiv ℝ (Z.normal s) x.val (P.d i).val := by
      simp only [← map_smul,← map_sum,← he]
    _ = _ := by simp only [P.principal,smul_smul,mul_comm,c,L,E]

theorem component {v : Ambient n} (hv : v ∈ Tangent x) (i : Fin n) :
    P.proj (fderiv ℝ (Z.normal s) x.val v) i =
      κ i * P.proj (fderiv ℝ (Z.graph s) x.val v) i := by
  rw [P.principal_component hv]
  change Q.B (P.E i) _ = _
  simp [map_sum,P.inner,Chart.δ]

include P in
theorem tangent_normal {v : Ambient n} (hv : v ∈ Tangent x) :
    tangential (Q:=Q) (s:=s) (x:=x) (fderiv ℝ (Z.normal s) x.val v) := by
  rw [P.principal_component hv]
  constructor <;> simp [map_sum,P.axis,P.perp]

def columns (v : Fin n → Ambient (n+1)) : SqMat n := Matrix.of fun i j => P.proj (v j) i

theorem gram_product (v w : Fin n → Ambient (n+1))
    (hv : ∀ i, tangential (Q:=Q) (s:=s) (x:=x) (v i)) :
    Matrix.of (fun i j => Q.B (v i) (w j)) = (P.columns v)ᵀ * P.columns w := by
  ext i j
  rw [Matrix.mul_apply,Matrix.of_apply]
  calc
    _ = Q.B (∑ l, P.proj (v i) l • P.E l) (w j) :=
      congrArg (fun z => Q.B z (w j)) (P.tangent_sum (hv i))
    _ = _ := by
      rw [Q.sym,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul,smul_eq_mul,Q.sym]
      rfl

theorem columns_expand (v w : Fin n → Ambient (n+1))
    (hv : ∀ i, tangential (Q:=Q) (s:=s) (x:=x) (v i))
    (hw : ∀ i, tangential (Q:=Q) (s:=s) (x:=x) (w i))
    (A : SqMat n) (he : P.columns v * A = P.columns w) (j : Fin n) :
    w j = ∑ i, A i j • v i := by
  calc
    _ = ∑ l, P.columns w l j • P.E l := P.tangent_sum (hw j)
    _ = ∑ l, (∑ i, P.columns v l i * A i j) • P.E l := by
      rw [← he]; simp only [Matrix.mul_apply]
    _ = _ := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = A i j • ∑ l, P.columns v l i • P.E l := by
          simp only [Finset.smul_sum,smul_smul,mul_comm]
        _ = A i j • v i := congrArg (A i j • ·) (P.tangent_sum (hv i)).symm

end PrincipalBasis

end ParabolicCurvature.Analysis.Polar
