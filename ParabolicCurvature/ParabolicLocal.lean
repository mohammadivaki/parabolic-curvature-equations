module

public import ParabolicCurvature.Analysis.Problem

/-! # Classical local existence in both scalar parametrizations -/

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


variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}

structure Evolution (D : Problem α T G U s) where
  Y : Jets n α T
  u : ℝ → Ambient n → ℝ
  near : ‖Y - D.Z‖ ≤ D.R/4
  initial : u 0 = s
  spatial : ∀ t : ℝ, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val
  trace : ∀ (x : Directions n) (t : Icc (0:ℝ) T), Y (slabMk x t) = data (u t) x.val
  rate : ∀ (x : Directions n) (t : Icc (0:ℝ) T), HasDerivWithinAt (fun r => u r x.val)
    (G (Y (slabMk x t))) (Icc 0 T) t

/-- Subtract the first time Taylor polynomial of the solution.
The linearized operator acts on the remainder with zero initial data. -/
theorem Problem.evolution (D : Problem α T G U s) : Nonempty (Evolution D) := by
  have hb : Contraction.Small D.Z D.R D.ε (fun _ => D.b) := by
    refine ⟨fun _ _ => D.seed_bound,fun _ _ _ _ => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans D.seed_bound) (norm_nonneg _)
  obtain ⟨Y,hy,hfix⟩ := D.frozen.exists_solution D.scales hb
  have hm : Y ∈ closedBall D.Z D.R := by
    rw [mem_closedBall,dist_eq_norm]
    linarith [D.scales.Rpos]
  let g := D.P Y - D.P D.Z - fderiv ℝ D.P D.Z (Y - D.Z - D.b)
  obtain ⟨w,hw₀,hw,he⟩ := D.solve.solve g
  let f := speed G s
  let u := fun t x => s x + t * f x + w t x
  have hs (x : Directions n) : ContDiffAt ℝ 2 s x.val := (D.smooth x).of_le (by simp)
  have hf (x : Directions n) (t : ℝ) : ContDiffAt ℝ 2 (fun y => t * f y) x.val :=
    contDiffAt_const.mul ((D.speed_cd x).of_le
      (by simp))
  have heq : Y - D.Z - D.b = D.W g := by
    change Y = D.Z + D.b + D.W g at hfix
    exact (congrArg (fun U => U - D.Z - D.b) hfix).trans (by abel)
  refine ⟨⟨Y,u,hy,?_,fun t x => ((hs x).add (hf x t)).add (hw t).contDiffAt,?_,?_⟩⟩
  · funext x
    simp [u,hw₀]
  · intro x t
    change Y = D.Z + D.b + D.W g at hfix
    rw [hfix,HolderSpace.add_apply,HolderSpace.add_apply,D.initial,space_slabMk,
      D.seed_value,(he x t).1]
    unfold u
    rw [data_add ((hs x).add (hf x t)) (hw t).contDiffAt,data_add (hs x) (hf x t)]
  · intro x t
    have ha := ((((hasDerivAt_id' (t:ℝ)).mul_const (f x.val)).const_add
      (s x.val)).hasDerivWithinAt (s := Icc 0 T)).add (he x t).2
    apply ha.congr_deriv
    unfold g f speed
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,(D.inside Y hm _).2,
      (D.inside D.Z (mem_closedBall_self D.scales.Rpos.le) _).2,D.initial,D.derivative,
      heq,(he x t).1,space_slabMk]
    ring


namespace Evolution
variable {D : Problem α T G U s} (H : Evolution D)

theorem mem : H.Y ∈ closedBall D.Z D.R := by
  rw [mem_closedBall,dist_eq_norm]
  linarith [H.near,D.scales.Rpos]

theorem equation (x : Directions n) (t : Icc (0:ℝ) T) :
    data (H.u t) x.val ∈ U ∧ HasDerivWithinAt (fun r => H.u r x.val)
      (G (data (H.u t) x.val)) (Icc 0 T) t := by
  rw [← H.trace]
  exact ⟨(D.inside H.Y H.mem _).1,H.rate x t⟩

end Evolution

theorem local_existence (G : Point n → ℝ) (U : Set (Point n)) (ho : IsOpen U)
    (hg : ContDiffOn ℝ ∞ G U) {s : Ambient n → ℝ}
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ U)
    (he : ∀ x v : Directions n, ⟪x.val,v.val⟫ = 0 →
      0 < fderiv ℝ G (data s x.val) ((0,0,(innerSL ℝ v.val).smulRight v.val),0)) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Ambient n → ℝ, u 0 = s ∧
      (∀ t : ℝ, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val) ∧
      (∃ Y : Jets n (1/2) T, ∀ (x : Directions n) (t : Icc (0:ℝ) T),
        Y (slabMk x t) = data (u t) x.val) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ U ∧
        HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Icc 0 T) t := by
  obtain ⟨T,hT,⟨D⟩⟩ := short_problem (α:=1/2) (by norm_num) (by norm_num) ho hg hs hi he
  obtain ⟨H⟩ := D.evolution
  exact ⟨T,hT,H.u,H.initial,H.spatial,⟨H.Y,H.trace⟩,fun t ht x => H.equation x ⟨t,ht⟩⟩

end ParabolicCurvature.Analysis
