import ParabolicCurvature.QuadShape

/-! # The evolution frame and radial field of a curved motion -/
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


theorem graph_second (ht : Z.Tilt R) (i j k : Fin n) :
    P.chart.B (P.chart.E i) (P.chart.acc j k) = 0 := by
  have hv := P.first (axis k)
  have he := (P.plane_next (v:=axis j) (regD P.smoothX _) hv).self_of_nhds
  change Q.B (D (0,axis i) P.X (t,0)) _ = 0
  rw [(P.center_pair ht i).1]
  exact congrFun he i

theorem graph_third (ht : Z.Tilt R) (i j k l : Fin n) :
    P.chart.B (P.chart.E i) (D (P.chart.e j) (D (P.chart.e k)
      (D (P.chart.e l) P.chart.X)) P.chart.z) = 0 := by
  have hv := P.first (axis l)
  have hz := P.plane_next (v:=axis k) (regD P.smoothX _) hv
  have he := (P.plane_next (v:=axis j) (regD (regD P.smoothX _) _) hz).self_of_nhds
  change Q.B (D (0,axis i) P.X (t,0)) _ = 0
  rw [(P.center_pair ht i).1]
  exact congrFun he i

theorem frame (ht : Z.Tilt R) (hκ : Z.Principal R) : P.chart.Frame := by
  have hh := P.change ht hκ
  refine ⟨P.smoothX,P.smoothN,P.shape_reg ht,Q.sym,Q.σ_sq,.inr Q.curv,?_,
    (fun i => hh.mono fun _ hy => (hy.1 i).1),?_,
    (fun _ i => hh.mono fun _ hy => (hy.1 i).2),?_,?_,P.principal ht,
    (fun j => hh.mono fun _ hy => hy.2.1 j),P.graph_second ht,P.graph_third ht⟩
  · filter_upwards [P.law] with y hy
    change Q.B (P.N y) (P.N y) = m.σ
    rw [hy.2.2]
    exact (Q.metric _ _).symm.trans
      (Geometry.At.of_jet ht hy.1.smooth hy.1.admissible hy.1.height).unit
  · intro _
    filter_upwards [P.law] with y hy
    change Q.B (P.X y) (P.N y) = 0
    rw [hy.2.1,hy.2.2]
    exact Q.tangent _ _
  · intro i j
    change Q.B (D (0,axis i) P.X (t,0)) (D (0,axis j) P.X (t,0)) = _
    rw [(P.center_pair ht i).1,(P.center_pair ht j).1]
    exact P.basis.inner i j
  intro v
  have he (i) : P.chart.E i = P.basis.E i := (P.center_pair ht i).1
  simp only [he]
  change v = (∑ i, Q.B (P.basis.E i) v • P.basis.E i) +
    (m.σ * Q.B (P.N (t,0)) v) • P.N (t,0) + (Q.K * Q.B (P.X (t,0)) v) • P.X (t,0)
  rw [P.position,P.normal]
  exact P.basis.expand v

private theorem D_time (v : FrameSpace n) :
    D v (Prod.fst : FrameSpace n → ℝ) = fun _ => v.1 := by
  funext y
  rw [D,fderiv_fst]
  rfl

def clock : Clock P.chart where
  time := Prod.fst
  smooth := contDiff_fst.contDiffAt
  dt := by rw [D_time]; rfl
  ds i := by rw [D_time]; rfl
  dds i := by rw [D_time,D_const]

open RoundSphere

def radial : P.chart.Radial where
  b := (-m.σ) • (pole n).val
  pole := (pole n).val
  μ := Q.μ
  sign _ := Q.sign
  tangent _ := by
    let X := P.X (t,0)
    have hx : Q.B X X = Q.K := by
      unfold X; rw [P.position]; exact Q.pos _ _
    change Q.B ((-m.σ) • (pole n).val + (Q.μ * Q.B X (pole n).val) • X) X = 0
    rw [map_add,app_add,map_smul,app_smul,map_smul,app_smul,hx,Q.sym X]
    have he : Q.μ * Q.K = m.σ := by
      calc
        _ = Q.μ * m.σ * m.σ * Q.K := by rw [mul_assoc Q.μ m.σ,Q.σ_sq,mul_one]
        _ = _ := by rw [Q.sign,mul_right_comm,Q.K_sq,one_mul]
    linear_combination Q.B (pole n).val X * he

theorem theta (y : FrameSpace n) :
    P.radial.theta y = Q.μ * Q.B (P.X y) (pole n).val := by
  have hn : P.chart.K ≠ 0 := by
    change Q.K ≠ 0
    exact left_ne_zero_of_mul (Q.K_sq.trans_ne one_ne_zero)
  exact ite_eq_right hn

theorem support (y : FrameSpace n) (hy : Q.B (P.X y) (P.N y) = 0) :
    P.radial.s y = -(Q.μ * axial (P.N y)) := by
  change m.σ * Q.B ((-m.σ) • (pole n).val + P.radial.theta y • P.X y) (P.N y) = _
  rw [map_add,app_add,map_smul,app_smul,map_smul,app_smul,hy,mul_zero,add_zero,
    ← mul_assoc,mul_neg,Q.σ_sq,neg_one_mul]
  exact congrArg Neg.neg (quad_pole _ _)

theorem data_eq {y : FrameSpace n} {s : Ambient n → ℝ} {w : Directions n}
    (hx : P.X y = Z.graph s w.val) (hn : P.N y = Z.normal s w.val) :
    args P.radial y = (-(Q.μ * axial (Z.normal s w.val)), Z.graph s w.val, Z.normal s w.val) := by
  have h : Q.B (P.X y) (P.N y) = 0 := by rw [hx,hn]; exact Q.tangent _ _
  change (P.radial.s y,P.X y,P.N y) = _
  rw [P.support _ h,hx,hn]


end Patch

end ParabolicCurvature.Analysis.Polar
