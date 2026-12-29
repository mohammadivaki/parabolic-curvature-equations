import ParabolicCurvature.SpectralFourierDefs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Uniform approximation of compact Fourier integrals

The closure of the polynomial algebra on a closed complex ball
contains all exponentials of linear forms. Integration of the
truncated family takes place in this closed subspace of continuous
functions. -/

noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {n : ℕ}

namespace Approximation

variable (K : Set (Fin n → ℂ))

def restriction : MvPolynomial (Fin n) ℂ →ₐ[ℂ] C(K, ℂ) where
  toFun p := ⟨fun x => MvPolynomial.eval x.val p,
    (poly_smooth p).continuous.comp continuous_subtypeVal⟩
  map_zero' := by ext x : 1; simp
  map_one' := by ext x : 1; simp
  map_mul' p q := by ext x : 1; simp
  map_add' p q := by ext x : 1; simp
  commutes' c := by ext x : 1; simp

def exponent (v : V n) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.C (↑(2 * Real.pi) : ℂ) *
    (∑ j, MvPolynomial.C (v j : ℂ) * MvPolynomial.X j) * MvPolynomial.C Complex.I

def family (f : V n → ℂ) (v : V n) : C(K, ℂ) :=
  ⟨fun x => wave v x.val * f v, by
    unfold wave
    refine (Complex.continuous_exp.comp
      ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_subtypeVal))).mul
          continuous_const)).mul continuous_const⟩

theorem continuous_family {f : V n → ℂ} (hf : Continuous f) : Continuous (family K f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : V n × K => wave p.1 p.2.val * f p.1)
  unfold wave
  refine (Complex.continuous_exp.comp
    ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)))).mul
          continuous_const)).mul (hf.comp continuous_fst)

variable [CompactSpace K]

theorem wave_mem (v : V n) (f : V n → ℂ) :
    family K f v ∈ (restriction K).range.topologicalClosure := by
  let L := restriction K (exponent v)
  have he : family K f v = f v • NormedSpace.exp L := by
    ext x : 1
    have hh := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous L
    change (NormedSpace.exp L) x = NormedSpace.exp (L x) at hh
    change wave v x.val * f v = f v * (NormedSpace.exp L) x
    rw [hh,mul_comm,wave,Complex.exp_eq_exp_ℂ]
    change _ = _ * NormedSpace.exp (MvPolynomial.eval x.val (exponent v))
    simp [exponent,map_sum]
  rw [he]
  apply (restriction K).range.topologicalClosure.smul_mem
  apply NormedSpace.exp_mem (R:=ℂ) (restriction K).range.isClosed_topologicalClosure
  exact (restriction K).range.le_topologicalClosure ⟨exponent v,rfl⟩

theorem trunc_mem (f : V n → ℂ) (hf : Continuous f) (i : ℕ) :
    (∫ v in closedBall (0 : V n) (i:ℝ), family K f v) ∈
      (restriction K).range.topologicalClosure := by
  let S := (restriction K).range.topologicalClosure.toSubmodule
  have : IsClosed (S : Set C(K, ℂ)) := (restriction K).range.isClosed_topologicalClosure
  have hi : IntegrableOn (family K f) (closedBall (0 : V n) (i:ℝ)) :=
    (continuous_family K hf).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hz (v : V n) : S.mkQL (family K f v) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (wave_mem K v f)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL _ = 0
  rw [← S.mkQL.integral_comp_comm hi]
  simp [hz]

end Approximation

open Approximation

theorem approx (f : V n → ℂ) (hf : Continuous f) (i : ℕ) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) : ∃ p : MvPolynomial (Fin n) ℂ, ∀ x : Fin n → ℂ,
      ‖x‖ ≤ R → ‖MvPolynomial.eval x p - trunc f i x‖ ≤ ε := by
  let K := closedBall (0 : Fin n → ℂ) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Nonempty K := ⟨⟨0,mem_closedBall_self hR.le⟩⟩
  have hi : IntegrableOn (family K f) (closedBall (0 : V n) (i:ℝ)) :=
    (continuous_family K hf).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h := trunc_mem K f hf i
  rw [← SetLike.mem_coe,Subalgebra.topologicalClosure_coe] at h
  obtain ⟨q,hq,hε'⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨p,rfl⟩ := (restriction K).mem_range.mp hq
  refine ⟨p,fun x hx => ?_⟩
  let y : K := ⟨x,mem_closedBall_zero_iff.mpr hx⟩
  rw [dist_comm,dist_eq_norm] at hε'
  have hb := ((restriction K p - ∫ v in closedBall (0 : V n) (i:ℝ), family K f v
    ).norm_coe_le_norm y).trans hε'.le
  rw [sub_apply,ContinuousMap.integral_apply hi] at hb
  exact hb

end ParabolicCurvature.Invariants
