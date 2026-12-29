import ParabolicCurvature.GraphFrameReg

/-! # The complete Euclidean principal frame in a transported graph chart -/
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

variable (he : B.s = u t) (hs : B.Strict)
  (hc : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)), ∃ C : WeakLimit.Support (Ambient n) n,
    C.s = u (sliceTime t y.1) ∧ C.Strict)

include he hs

theorem E_eq (i : Fin n) : (P.chart B).E i = Newton.direction B x i :=
  P.center_X B he hs i

theorem graph_second (i j k : Fin n) :
    (P.chart B).B ((P.chart B).E i) ((P.chart B).acc j k) = 0 := by
  rw [P.E_eq B he hs]
  have hv := P.plane (Newton.perpendicular B x i) (Newton.direction B x k)
  exact (plane_next (v:=Newton.direction B x j) (regD P.smoothX _) hv).self_of_nhds

theorem graph_third (i j k l : Fin n) :
    (P.chart B).B ((P.chart B).E i)
      (D ((P.chart B).e j) (D ((P.chart B).e k) (D ((P.chart B).e l) (P.chart B).X))
        (P.chart B).z) = 0 := by
  rw [P.E_eq B he hs]
  have hv := P.plane (Newton.perpendicular B x i) (Newton.direction B x l)
  have hz := plane_next (v:=Newton.direction B x k) (regD P.smoothX _) hv
  exact (plane_next (v:=Newton.direction B x j) (regD (regD P.smoothX _) _) hz).self_of_nhds

include hc

theorem frame : (P.chart B).Frame := by
  have hh : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)),
      (∀ i, ⟪P.Xcol B y i,P.N y⟫ = 0) ∧
      ∀ j, P.Ncol B y j = ∑ i, P.shape B y i j • P.Xcol B y i := by
    filter_upwards [P.tangent,P.gram_near B he hs,hc,P.unit] with y ht hg hC hn
    obtain ⟨C,hC,hC'⟩ := hC
    let z : Directions n := ⟨P.N y,Metric.mem_sphere.mpr (by rw [dist_zero_right,hn])⟩
    have hu := P.identities B y z C hC' hg (ht z rfl C hC hC')
    exact ⟨hu.1,hu.2.1⟩
  refine ⟨P.smoothX,P.smoothN,P.shape_reg B he hs,?_,one_mul _,.inl rfl,?_,
    (fun i => hh.mono fun _ hy => hy.1 i),?_,?_,?_,?_,P.principal B he hs,
    (fun j => hh.mono fun _ hy => hy.2 j),P.graph_second B he hs,P.graph_third B he hs⟩
  · intro v w
    exact real_inner_comm w v
  · filter_upwards [P.unit] with y hy
    change ⟪P.N y,P.N y⟫ = 1
    rw [real_inner_self_eq_norm_sq,hy,one_pow]
  · intro hk; exact (hk rfl).elim
  · intro hk; exact (hk rfl).elim
  · intro i j
    rw [P.E_eq B he hs,P.E_eq B he hs]
    exact (Newton.Frame.of_basis B x).orth i j
  intro v
  simp only [P.E_eq B he hs]
  simp only [chart,P.center,one_mul,zero_mul,zero_smul,add_zero]
  exact decompose B x v

theorem inverse : Inverse (P.chart B) (P.inv B) := by
  have h := P.frame B he hs hc
  have hu := P.shape_unit B he hs
  have hr : ∀ i j, ContDiffAt ℝ ∞ (fun y => P.shape B y i j) (t,0) := h.Areg
  refine ⟨smooth_inverse_entries _ _ hr hu,?_⟩
  intro i j
  filter_upwards [eventually_unit _ _ hr hu] with y hy
  have ht := congrArg (fun M => M i j) (Matrix.nonsing_inv_mul (P.shape B y) hy)
  rw [Matrix.mul_apply,Matrix.one_apply] at ht
  exact ht

end Analysis.GraphPatch
end ParabolicCurvature
