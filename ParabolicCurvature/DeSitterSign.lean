import ParabolicCurvature.DeSitterStrict
import ParabolicCurvature.DirectStructure

/-! # The initial slice and the speed sign in (5.7) -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere (pole equator)
open Real HyperbolicMotion

variable {n : ℕ} {a b c q R : ℝ} {F : (Fin n → ℝ) → ℝ}
    {ψ : Ambient (n+1) → ℝ} {x v : Ambient (n+1)}

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024

namespace Slab

open HyperbolicTest

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {S : Slab M U (Ambient (n+1)) F}

structure PowerMotion (S : Slab M U (Ambient (n+1)) F) (ψ : Ambient (n+1) → ℝ)
    (q a b c : ℝ) : Prop extends S.DeSitter a b where
  formula : ∀ x, (S.datum x).φ = fun p => p.1 ^ (1-q) * extension c ψ p.2.2
  outer : ∀ x, (S.speed x).Φ = id
  start : ∀ x ∈ S.initial, (∃ u : Directions n,
    (S.chart x).X (S.chart x).z = normal a u.val ∧
    (S.chart x).N (S.chart x).z = point a u.val) ∧ ∀ i, S.κ x i = tanh a

namespace PowerMotion

variable (h : S.PowerMotion ψ q a b c)
include h

theorem support_initial (x : M) (hx : x ∈ S.initial) : S.support x = cosh a := by
  obtain ⟨u,hu,hv⟩ := (h.start x hx).1
  exact h.support_slice hu hv

theorem support_upper (ha : 0 < a) (hab : a < b) (x : M) (hx : x ∈ S.initial) :
    S.support x ≤ cosh b := by
  rw [h.support_initial x hx]
  exact cosh_strictMonoOn.monotoneOn ha.le (ha.trans hab).le hab.le

theorem speed_eq (x : M) : S.speedValue x = S.g x - F (S.κ x) := by
  rw [speedValue,velocity,(outer_identity (h.outer x)).1,S.value]
  rfl

theorem contracting [CompactSpace M] (hT : Timed S) (hF : Assumption31i F) (ha : 0 < a)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a)
    (x : M) : S.g x ≤ F (S.κ x) := by
  have ht : 0 < tanh a := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr ha) (cosh_pos a)
  have he (y) (hy : y ∈ S.initial) : 1 * S.speedValue y ≤ 0 := by
    obtain ⟨⟨u,hu,hv⟩,hκ⟩ := h.start y hy
    rw [one_mul,h.speed_eq,sub_nonpos,funext hκ,value_const hF ht]
    rw [g,Datum.value,Function.comp_apply,h.formula,args]
    change S.support y ^ (1-q) * (c * ψ (project (-1) ((S.chart y).N (S.chart y).z))) ≤ _
    rw [h.support_initial y hy,hv,project_normal (point_mem a u)]
    linarith only [hl u]
  have hp (y) : 0 ≤ (S.speed y).prime := by rw [(outer_identity (h.outer y)).2.1];norm_num
  have hh := signed hT hF hp he x
  rwa [one_mul,h.speed_eq,sub_nonpos] at hh

theorem starts (x : M) (hx : x ∈ S.initial) :
    S.B x = n * (tanh a)⁻¹ ∧ ∀ i, S.κ x i = tanh a := by
  have hh := (h.start x hx).2
  rw [S.B_eq]
  exact ⟨by simp [hh],hh⟩

end PowerMotion
end Slab
end ParabolicCurvature.Evolution
