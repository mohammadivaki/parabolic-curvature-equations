import ParabolicCurvature.DeSitterSign
import ParabolicCurvature.DeSitterPowerData

/-! # The estimates in Section 5.3 with constants depending on the data -/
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

def PowerBounds (F : (Fin n → ℝ) → ℝ) (ψ : Ambient (n+1) → ℝ) (q a b c : ℝ) :=
  ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
    ∀ {M U : Type} [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup U]
      [NormedSpace ℝ U] (S : Slab M U (Ambient (n+1)) F),
      S.PowerMotion ψ q a b c → Timed S → ∀ x i, S.κ x i ∈ Icc l L

theorem power_bounds (hF : Assumption39 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hq : q < 0) (h : HyperbolicTest ψ q)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a) :
    PowerBounds F ψ q a b c := by
  obtain ⟨l,C,hl',hC,hb⟩ := deSitter_uniform (F:=F) ha hab hc h
  obtain ⟨ε,hε,hm⟩ := h.uniform hc b
  let A := max (tanh a) (n * (tanh a)⁻¹)
  have ht : 0 < tanh a := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr ha) (cosh_pos a)
  have hA : 0 < A := lt_max_of_lt_left ht
  let R := deSitterTop n A C l q ε
  have hR : 0 < R := lt_max_of_lt_left hA
  have hd := half_pos (sinh_pos_iff.mpr ha)
  have hh := sinh_pos_iff.mpr (ha.trans hab)
  refine ⟨(deSitterLimit n A C l (sinh a/2) (sinh b) R)⁻¹,R,
    inv_pos.mpr (mul_pos (div_pos (lt_max_of_lt_left hA) hd) hh),hR,?_⟩
  intro M U _ _ _ _ S H T
  have h₀ := H.support_upper ha hab
  obtain ⟨hP,hD⟩ := hb S H.toDeSitter h₀ H.formula H.outer
  exact S.estimate_3_16 hF.toAssumption31i hF.concave hF.inverse_concave H.K H.lorentzian
    hA hl' hC.le hq hε hd hP hD (H.contracting T hF.toAssumption31i ha hl)
    (H.toDeSitter.test ha h₀ hc h hm)
    (fun x hx => (H.starts x hx).1.trans_le (le_max_right _ _))
    (fun x hx i => ((H.starts x hx).2 i).trans_le (le_max_left _ _))

theorem round_estimate_3_16 (hF : Assumption39 F) (ha : 0 < a) (hq : q < 0)
    (h : HyperbolicTest ψ q) :
    ∃ b c : ℝ, a < b ∧ 0 < c ∧
      (∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a) ∧
      (∀ u : Directions n, n * tanh b < c * cosh b ^ (1-q) * ψ (point b u.val)) ∧
      PowerBounds F ψ q a b c := by
  obtain ⟨b,c,hab,hc,hl,hu⟩ := h.barriers (by exact_mod_cast hF.toAssumption31i.dimension_pos) ha hq
  exact ⟨b,c,hab,hc,hl,fun u => hu u b le_rfl,power_bounds hF ha hab hc hq h hl⟩

end Slab
end ParabolicCurvature.Evolution
