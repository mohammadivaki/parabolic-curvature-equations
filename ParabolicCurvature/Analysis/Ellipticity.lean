module

public import ParabolicCurvature.Analysis.Symbol
public import ParabolicCurvature.Analysis.Linear

/-! # Uniform ellipticity of the linearized equation on the initial sphere -/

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


def rank (v : Ambient n) : Point n :=
  ((0,0,(innerSL ℝ v).smulRight v),0)

theorem rank_smul (v : Ambient n) (c : ℝ) : rank (c • v) = c^2 • rank v := by
  simp only [rank,Prod.smul_mk,smul_zero]
  congr 3
  ext1 a
  simp only [ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,real_inner_smul_left,
    smul_apply,smul_smul,sq]
  rw [mul_right_comm]

theorem rank_cont (n : ℕ) : Continuous (rank (n:=n)) := by
  have hc : ContDiff ℝ ∞ (fun v : Ambient n => (innerSL ℝ v).smulRight v) := by
    apply contDiff_clm_apply_iff.mpr
    intro w
    exact (contDiff_id.inner ℝ contDiff_const).smul contDiff_id
  exact (continuous_const.prodMk (continuous_const.prodMk hc.continuous)).prodMk continuous_const

theorem projection_norm (x : Directions n) (v : Ambient n) :
    ‖projection x.val v‖^2 = ‖v‖^2 - ⟪x.val,v⟫^2 := by
  rw [projection_apply,Newton.project,← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
    real_inner_comm x.val v]
  ring

variable {D : Ambient n → Rate n}

def Elliptic (D : Ambient n → Rate n) : Prop :=
  ∀ x v : Directions n, ⟪x.val,v.val⟫ = 0 → 0 < D x.val (rank v.val)

def SmoothRate (D : Ambient n → Rate n) : Prop :=
  ∀ x : Directions n, ContDiffAt ℝ ∞ D x.val

theorem ellipticity (hd : SmoothRate D) (he : Elliptic D) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Directions n, ∀ v : Ambient n,
      l * (‖v‖^2 - ⟪x.val,v⟫^2) ≤ (Matrix.of (symbol x.val (D x.val))).toQuadraticForm' v := by
  let K := {q : Directions n × Directions n | ⟪q.1.val,q.2.val⟫ = 0}
  have hK : IsCompact K :=
    (isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)) continuous_const).isCompact
  have hc : Continuous (fun x : Directions n => D x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hd x).continuousAt.comp (f:=Subtype.val) continuous_subtypeVal.continuousAt
  have hQ : Continuous (fun q : Directions n × Directions n => D q.1.val (rank q.2.val)) :=
    (hc.comp continuous_fst).clm_apply ((rank_cont n).comp
      (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨l,hl,h⟩ := hK.exists_forall_le' hQ.continuousOn (fun q hq => he q.1 q.2 hq)
  refine ⟨l,hl,fun x v => ?_⟩
  rw [principal_value,← projection_norm]
  let w := projection x.val v
  change l * ‖w‖ ^ 2 ≤ D x.val (rank w)
  by_cases hw : w = 0
  · simp [hw,rank]
    exact (map_zero (D x.val)).symm.le
  have hw' := norm_pos_iff.mpr hw
  let u : Directions n := ⟨‖w‖⁻¹ • w,by
    simp [norm_smul,hw'.ne']⟩
  have hu : (x,u) ∈ K := by
    change ⟪x.val,‖w‖⁻¹ • w⟫ = 0
    rw [real_inner_smul_right,show ⟪x.val,w⟫ = 0 from
      Newton.project_normal (norm_eq_of_mem_sphere x) _,mul_zero]
  calc
    _ ≤ D x.val (rank u.val) * ‖w‖^2 := mul_le_mul_of_nonneg_right (h _ hu) (sq_nonneg _)
    _ = D x.val (rank (‖w‖ • u.val)) := by rw [rank_smul u.val ‖w‖,map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [show ‖w‖ • u.val = w from smul_inv_smul₀ hw'.ne' w]

theorem symbol_cd (hd : SmoothRate D) (x : Directions n) :
    ContDiffAt ℝ ∞ (fun y => symbol y (D y)) x.val := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact (hd x).clm_apply ((lift_cd n).contDiffAt.clm_apply contDiffAt_const)

theorem coefficients_cd (hd : SmoothRate D) (x : Directions n) :
    ContDiffAt ℝ ∞ (fun y => coefficients y (D y)) x.val := by
  have hc : ContDiff ℝ ∞ (lowerMap (n:=n)) := by
    apply contDiff_clm_apply_iff.mpr
    intro a
    exact contDiff_const.prodMk ((projection_cd n).clm_apply contDiff_const)
  exact (hd x).clm_comp hc.contDiffAt

theorem symbol_bounds (hd : SmoothRate D) (he : Elliptic D) (hα : α ≤ 1) :
    ∃ l M : ℝ, 0 < l ∧ 0 < M ∧
      Symbol α l M (fun x : Directions n => symbol x.val (D x.val)) := by
  obtain ⟨l,hl,h⟩ := ellipticity hd he
  obtain ⟨A,B,hA,hB,ha,hb⟩ := smooth_sphere_bound (symbol_cd hd)
  refine ⟨l,2*A+B,hl,by positivity,h,?_,?_⟩
  · intro x i j
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans ((ha x).trans (by linarith)))
  · intro x y i j
    let F (z : Directions n) := symbol z.val (D z.val)
    have hxy : dist (F x) (F y) ≤ (2*A+B) * dist x y ^ (α:ℝ) := by
      refine power_bound hα (by positivity) dist_nonneg ?_ ?_
      · exact (dist_le_norm_add_norm _ _).trans ((add_le_add (ha x) (ha y)).trans (by linarith))
      · exact (hb x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    rw [dist_eq_norm] at hxy
    change ‖(F x - F y) i j‖ ≤ _
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans hxy)

structure LinearSolves (D : Ambient n → Rate n) (W : Response n α T) : Prop where
  solve : ∀ f, ∃ w : ℝ → Ambient n → ℝ,
    w 0 = 0 ∧ (∀ t, ContDiff ℝ 2 (w t)) ∧ ∀ (x : Directions n) (t : Icc (0:ℝ) T),
      W f (slabMk x t) = delta (w t) x.val ∧
      HasDerivWithinAt (fun s => w s x.val)
        (D x.val (delta (w t) x.val) + f (slabMk x t)) (Icc 0 T) t

theorem linear_solver (hd : SmoothRate D) (he : Elliptic D)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ {T} (_ : 0 < T), T ≤ τ →
      ∃ W : Response n α T, ‖W‖ ≤ K ∧ LinearSolves D W := by
  obtain ⟨l,B,hl,hB,hA⟩ := symbol_bounds hd he hα₁.le
  obtain ⟨C,hC,hV⟩ := static_smooth hα hα₁.le (coefficients_cd hd)
  let M := max B C
  have hM : 0 < M := hB.trans_le (le_max_left _ _)
  obtain ⟨τ,K,hτ,hK,h⟩ := state_solver n hα hα₁ hl hM.le
  refine ⟨τ,K,hτ,hK,?_⟩
  intro T hT ht
  have hA' : Symbol α l M (fun x : Directions n => symbol x.val (D x.val)) :=
    ⟨hA.lower,fun x i j => (hA.bound x i j).trans (le_max_left _ _),
      fun x y i j => (hA.holder x y i j).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity))⟩
  obtain ⟨W,hw,hW⟩ := h hT ht _ (fun x => coefficients x.val (D x.val)) hA' (fun t => by
    obtain ⟨V,hv,hv'⟩ := hV t
    exact ⟨V,hv'.trans (le_max_right _ _),hv⟩)
  refine ⟨W,hw,⟨fun f => ?_⟩⟩
  obtain ⟨w,h₀,hs,hh⟩ := hW.solve f
  refine ⟨w,h₀,hs,fun x t => ⟨(hh x t).1,?_⟩⟩
  rw [correction]
  exact (hh x t).2

end ParabolicCurvature.Analysis
