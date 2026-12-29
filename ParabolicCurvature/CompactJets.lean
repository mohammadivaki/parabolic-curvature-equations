import ParabolicCurvature.SupportEquation
import ParabolicCurvature.Analysis.Rotated

/-! # Compactness of the support data in the elliptic region -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open scoped RealInnerProductSpace
namespace Analysis

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {n : ℕ} {a b d : ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}

def admissible (a b : ℝ) (z : Point n) : Prop :=
  ‖z.1.1‖ = 1 ∧ StrictJet z ∧ ‖position z‖ ∈ Icc a b

def controlled (a b d : ℝ) (z : Point n) : Prop :=
  ‖z.1.1‖ = 1 ∧ a ≤ z.1.2.1 ∧ ‖position z‖ ∈ Icc a b ∧
  ∀ v : Ambient n, d * ‖projection z.1.1 v‖^2 ≤
    ⟪projection z.1.1 v,z.1.2.2 (projection z.1.1 v)⟫

theorem controlled_closed (n : ℕ) (a b d : ℝ) : IsClosed {z : Point n | controlled a b d z} := by
  have hc : Continuous (position (n:=n)) := by unfold position; fun_prop
  simp only [controlled,ofPred_and]
  refine (isClosed_eq (by fun_prop : Continuous (fun z : Point n => ‖z.1.1‖))
    (continuous_const (y:=(1:ℝ)))).inter ((isClosed_le (continuous_const (y:=a))
      (by fun_prop : Continuous (fun z : Point n => z.1.2.1))).inter
        (((isClosed_Icc (a:=a) (b:=b)).preimage hc.norm).inter ?_))
  simp only [ofPred_forall]
  refine isClosed_iInter fun v => ?_
  have hp : Continuous (fun z : Point n => projection z.1.1 v) :=
    ((projection_cd n).continuous.comp
      (continuous_fst.comp continuous_fst)).clm_apply continuous_const
  exact isClosed_le ((continuous_const (y:=d)).mul (hp.norm.pow 2))
    (hp.inner ((continuous_snd.comp (continuous_snd.comp continuous_fst)).clm_apply hp))

theorem controlled_admissible (ha : 0 < a) (hd : 0 < d) {z : Point n} (h : controlled a b d z) :
    admissible a b z := by
  refine ⟨h.1,⟨ha.trans_le h.2.1,fun v hv => ?_⟩,h.2.2.1⟩
  have hi := h.2.2.2 v.val
  have hp : projection z.1.1 v.val = v.val := by simp [projection_apply,Newton.project,hv]
  rw [hp,unit_norm,one_pow,mul_one] at hi
  exact hd.trans_le hi

def jetSet (C : ℕ → ℝ) (n : ℕ) : Set (Point n) :=
  (fun p : Ambient n × Derivatives n => ((p.1,0,0),0) + lift p.1 p.2) ''
    (Metric.sphere 0 1 ×ˢ Metric.closedBall 0 (max (C 0) (max (C 1) (C 2))))

theorem jetSet_compact (C : ℕ → ℝ) (n : ℕ) : IsCompact (jetSet C n) := by
  have hc : Continuous (fun p : Ambient n × Derivatives n => ((p.1,0,0),0) + lift p.1 p.2) :=
    ((continuous_fst.prodMk continuous_const).prodMk continuous_const).add
      (((lift_cd n).continuous.comp continuous_fst).clm_apply continuous_snd)
  exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image hc

theorem jetSet_mem (C : ℕ → ℝ) (x : Directions n)
    (h : ∀ m : ℕ, ‖iteratedFDeriv ℝ m s x.val‖ ≤ C m) : data s x.val ∈ jetSet C n := by
  refine ⟨(x.val,jet s x.val),⟨x.prop,?_⟩,(data_eq s x.val).symm⟩
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  rw [norm_iteratedFDeriv_zero] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv (n:=1), norm_iteratedFDeriv_one] at h₂
  rw [Metric.mem_closedBall,dist_zero_right,jet,Prod.norm_def,Prod.norm_def]
  exact max_le_max h₀ (max_le_max h₁ h₂)

end Analysis
end ParabolicCurvature
