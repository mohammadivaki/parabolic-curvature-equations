import ParabolicCurvature.EvolutionTrace

/-! # The bounded terms in the Euclidean trace estimate -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Datum

theorem data_bound {C R : ℝ} (hK : c.K = 0) (hσ : c.σ = 1)
    (hN : ‖c.N c.z‖ = 1) (i : Fin n) (hE : ‖c.E i‖ = 1)
    (hR : 1 ≤ R) (hs : |r.s c.z| ≤ R) (hr : |r.rho i| ≤ R)
    (h₁ : ‖fderiv ℝ d.φ (args r c.z)‖ ≤ C) (h₂ : ‖d.H‖ ≤ C) :
    d.linearPart i ≤ 4 * (C*R*R) ∧ d.constantPart i ≤ 4 * (C*R*R) := by
  have hC := (norm_nonneg _).trans h₁
  have hR' := zero_le_one.trans hR
  have hc : C*R ≤ C*R*R := le_mul_of_one_le_right (mul_nonneg hC hR') hR
  have hx : ‖xDir c i‖ ≤ R := by
    simpa [xDir,Prod.norm_def,hE] using hR
  have hy : ‖yDir r i‖ ≤ R := by
    simpa [yDir,Prod.norm_def,Real.norm_eq_abs,hE] using max_le hr hR
  have H (X Y : Args V) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) : d.H X Y ≤ C*R*R :=
    (Real.le_norm_self _).trans ((d.H X).le_of_opNorm_le_of_le
      (d.H.le_of_opNorm_le_of_le h₂ hX) hY)
  have hd : |d.ds| ≤ C*R := by
    rw [← Real.norm_eq_abs]
    exact (fderiv ℝ d.φ (args r c.z)).le_of_opNorm_le_of_le h₁
      (show ‖((1,0,0) : Args V)‖ ≤ R by simpa [Prod.norm_def] using hR)
  have hd' : |d.dx (c.N c.z)| ≤ C*R := by
    rw [← Real.norm_eq_abs]
    exact (fderiv ℝ d.φ (args r c.z)).le_of_opNorm_le_of_le h₁
      (show ‖((0,c.N c.z,0) : Args V)‖ ≤ R by simpa [Prod.norm_def,hN] using hR)
  have hl : |d.ds * r.s c.z| ≤ C*R*R := by
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (mul_nonneg hC hR')
  simp only [linearPart,constantPart,yy,Chart.Radial.theta,hK,hσ,ite_eq_left,
    zero_mul,one_mul,mul_one,sub_zero]
  constructor
  · linarith only [hc,(abs_le.mp hd).2,(abs_le.mp hd').1,H _ _ hx hy,H _ _ hy hx]
  linarith only [(abs_le.mp hl).1,H _ _ hy hy,abs_nonneg (d.ds * r.s c.z),hl]

end ParabolicCurvature.Evolution
