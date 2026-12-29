import ParabolicCurvature.Maximum

/-! # The largest principal curvature test

Use the quotient of the second and first fundamental forms on a fixed
coordinate line. Smoothness of the largest eigenvalue is unnecessary.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Evolution.Curvature
open Chart

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {c : Chart n U V}

private theorem lower_time (h : c.Frame) (i : Fin n) :
    D c.t (c.h i i) c.z = D c.t (c.A i i) c.z + D c.t (c.g i i) c.z * c.κ i := by
  have hd (l : Fin n) : DifferentiableAt ℝ (fun y => c.g i l y * c.A l i y) c.z :=
    (diff (h.reg_g i l)).mul (diff (h.Areg l i))
  have hg (l : Fin n) : c.g i l c.z = δ i l := h.basis _ _
  rw [D_congr _ (h.lower i i),D_sum _ hd]
  simp only [D_mul _ (diff (h.reg_g _ _)) (diff (h.Areg _ _)),hg,h.principal,
    Finset.sum_add_distrib]
  simp [δ, ite_mul, mul_ite]

theorem tensor_maximum (f : Curvature c) (h : c.Frame) (i : Fin n)
    (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    0 ≤ f.L (c.A i i) ∧ ∀ j, D (c.e j) (c.A i i) c.z = 0 := by
  have hg : c.g i i c.z = 1 := (h.basis i i).trans (by simp [δ])
  have hh : c.h i i c.z = c.κ i := by
    change c.B (c.E i) (D (c.e i) c.N c.z) = _
    rw [h.Ni, map_smul, smul_eq_mul, h.basis]
    simp [δ]
  have hr : ContDiffAt ℝ ∞ (c.h i i) c.z :=
    (c.B.contDiff.contDiffAt.comp c.z (regD h.Xreg _)).clm_apply (regD h.Nreg _)
  have he := f.weighted_maximum hp hw hr (h.reg_g i i)
    (show 0 < c.g i i c.z by rw [hg]; exact zero_lt_one) (by simpa using hm)
  simp only [sub_zero, hg, hh, div_one, h.Dg, h.Dh, mul_zero] at he
  refine ⟨?_,he.2⟩
  have hi : f.L (c.h i i) = f.L (c.A i i) + c.κ i * f.L (c.g i i) := by
    have mul (a b d : ℝ) : a * (b + d * c.κ i) = a * b + c.κ i * (a * d) := by ring
    simp only [L,lower_time h, h.DDh,mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    ring
  linarith only [he.1,hi]

end Evolution.Curvature
end ParabolicCurvature
