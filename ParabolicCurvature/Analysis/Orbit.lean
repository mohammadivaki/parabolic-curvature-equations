module

public import ParabolicCurvature.Analysis.Rotated

/-! # Smoothness of the rotation orbit of the full jet -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


namespace Evolution

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}
    {D : Problem α T G U s} {x : Ambient n} {Q : Ambient n → Rotation n} (H : Evolution D)

theorem rotated_near (h : SmoothRotations Q x) :
    ∀ᶠ y in 𝓝 x, twist (Q y) H.Y ∈ closedBall D.Z D.R ∧
      twist (Q y) D.Z ∈ closedBall D.Z D.R := by
  have hm : twist (Q x) D.Z ∈ ball D.Z (D.R/2) := by
    rw [h.fixed,twist_one]
    exact mem_ball_self (half_pos D.scales.Rpos)
  filter_upwards [(D.orbit h).continuousAt.eventually (isOpen_ball.mem_nhds hm)] with y hy
  rw [dist_eq_norm] at hy
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm]
  have hh := dist_triangle (twist (Q y) H.Y) (twist (Q y) D.Z) D.Z
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub] at hh
  exact ⟨hh.trans (by linarith [(twist_norm (Q y) (H.Y - D.Z)).trans H.near,D.scales.Rpos]),
    by linarith [D.scales.Rpos]⟩


theorem residual_action (R : Rotation n) :
    let M := Contraction.response D.W (fderiv ℝ D.P D.Z)
    let A := transport (α:=α) (T:=T) R
    let V := twist R H.Y
    let Z := twist R D.Z
    let b := twist R D.b
    Contraction.residual D.P D.Z D.W V - M (V - A V) =
      M (A (Z + b)) - D.W (D.P Z) := by
  intro M A V Z b
  have he : D.W (D.P V - D.P Z - fderiv ℝ D.P D.Z (A (V-Z-b))) = A (V-Z-b) :=
    H.rotated_response R
  simp only [M,Contraction.response,Contraction.residual,Contraction.error,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_add,map_sub] at he ⊢
  linear_combination (norm := abel) -he

theorem smooth_orbit (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => twist (Q y) H.Y) x := by
  let M := Contraction.response D.W (fderiv ℝ D.P D.Z)
  let A (y) := transport (α:=α) (T:=T) (Q y)
  let g (y) := M (A y (twist (Q y) D.Z + twist (Q y) D.b)) - D.W (D.P (twist (Q y) D.Z))
  let q (y) := M.comp (ContinuousLinearMap.id ℝ _ - A y)
  have hc : ContDiffAt ℝ ∞ A x := transport_cd h
  have hg : ContDiffAt ℝ ∞ g x :=
    (M.contDiff.contDiffAt.comp x (hc.clm_apply ((D.orbit h).add (D.seed_orbit h)))).sub
      (D.W.contDiff.contDiffAt.comp x (D.frozen.smooth.contDiffAt.comp x (D.orbit h)))
  have hq : ContDiffAt ℝ ∞ q x := contDiffAt_const.clm_comp (contDiffAt_const.sub hc)
  apply smooth_parameter D.frozen D.scales _ hg hq
  · simp [q,A,h.fixed]
  · filter_upwards [H.rotated_near h] with y hy
    exact ⟨hy.1,H.residual_action _⟩
  · rw [h.fixed,twist_one]
    linarith [D.scales.Rpos,H.near]

end Evolution

end ParabolicCurvature.Analysis
