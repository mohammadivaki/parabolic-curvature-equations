import ParabolicCurvature.EvolutionMatrix

/-! # The induced metric and the Codazzi identity at the center of the graph -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

namespace Chart

variable {c : Chart n U V} {u : U → ℝ}

theorem Frame.reg_g (h : c.Frame) (i j : Fin n) : ContDiffAt ℝ ∞ (c.g i j) c.z :=
  (c.B.contDiff.contDiffAt.comp c.z (regD h.Xreg _)).clm_apply (regD h.Xreg _)

theorem Frame.Dg (h : c.Frame) (i j k : Fin n) : D (c.e k) (c.g i j) c.z = 0 := by
  unfold g
  rw [D_pair _ _ (diff (regD h.Xreg _)) (diff (regD h.Xreg _))]
  change c.B (c.E i) (c.acc k j) + c.B (c.acc k i) (c.E j) = 0
  rw [h.sym (c.acc k i),h.graph2,h.graph2,add_zero]

theorem Frame.DDg (h : c.Frame) (i j k l : Fin n) :
    D (c.e l) (D (c.e k) (c.g i j)) c.z =
      c.B (c.acc l i) (c.acc k j) + c.B (c.acc k i) (c.acc l j) := by
  unfold g
  rw [DD_pair _ _ _ (regD h.Xreg _) (regD h.Xreg _)]
  change c.B (c.E i) _ + c.B (c.acc l i) (c.acc k j) +
    (c.B (c.acc k i) (c.acc l j) + c.B _ (c.E j)) = _
  rw [h.graph3,h.sym _ (c.E j),h.graph3,zero_add,add_zero]

theorem Frame.acc_pair (h : c.Frame) (i j k l : Fin n) :
    c.B (c.acc i j) (c.acc k l) =
      δ i j * δ k l * (c.σ * c.κ j * c.κ l + c.K) := by
  rw [h.gaussian i j,border]
  simp only [map_smul,map_sub,app_smul,app_sub,h.Nacc,h.Xacc]
  ring

theorem Frame.lower (h : c.Frame) (i j : Fin n) :
    c.h i j =ᶠ[𝓝 c.z] fun y => ∑ l, c.g i l y * c.A l j y := by
  filter_upwards [h.weingarten j] with y hy
  simp only [Chart.h,hy,map_sum,map_smul,smul_eq_mul,g,mul_comm]

theorem Frame.Dh (h : c.Frame) (i j k : Fin n) :
    D (c.e k) (c.h i j) c.z = D (c.e k) (c.A i j) c.z := by
  have hd (l : Fin n) : DifferentiableAt ℝ (fun y => c.g i l y * c.A l j y) c.z :=
    (diff (h.reg_g i l)).mul (diff (h.Areg l j))
  rw [D_congr _ (h.lower i j),D_sum _ hd]
  have hg (l : Fin n) : c.g i l c.z = δ i l := h.basis _ _
  simp only [D_mul _ (diff (h.reg_g _ _)) (diff (h.Areg _ _)),h.Dg,hg,zero_mul,add_zero]
  simp [δ,ite_mul]

theorem Frame.DDh (h : c.Frame) (i j k l : Fin n) :
    D (c.e l) (D (c.e k) (c.h i j)) c.z =
      D (c.e l) (D (c.e k) (c.A i j)) c.z + D (c.e l) (D (c.e k) (c.g i j)) c.z * c.κ j := by
  have hd (m : Fin n) : ContDiffAt ℝ ∞ (fun y => c.g i m y * c.A m j y) c.z :=
    (h.reg_g i m).mul (h.Areg m j)
  rw [DD_congr _ _ (h.lower i j),DD_sum _ _ hd]
  have hg (m : Fin n) : c.g i m c.z = δ i m := h.basis _ _
  simp only [DD_mul _ _ (h.reg_g _ _) (h.Areg _ _),h.Dg,hg,h.principal,
    zero_mul,zero_add,add_zero,Finset.sum_add_distrib]
  simp [δ,ite_mul,mul_ite]

theorem Frame.second_form (h : c.Frame) (i j : Fin n) :
    c.h i j =ᶠ[𝓝 c.z] fun y => -c.B (D (c.e j) (D (c.e i) c.X) y) (c.N y) := by
  have hp : (fun y => c.B (D (c.e i) c.X y) (c.N y)) =ᶠ[𝓝 c.z] fun _ => 0 := h.perp i
  filter_upwards [hp.eventuallyEq_nhds,nearby (regD h.Xreg (c.e i)),nearby h.Nreg]
    with y hy hx hn
  have hh := D_congr (c.e j) hy
  rw [D_const,D_pair _ _ hx hn] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem Frame.codazzi (h : c.Frame) (i j k : Fin n) :
    D (c.e k) (c.A i j) c.z = D (c.e j) (c.A i k) c.z := by
  rw [← h.Dh,← h.Dh i k, D_congr _ (h.second_form i j),D_congr _ (h.second_form i k)]
  have he (f : U → ℝ) (u : U) : D u (fun y => -f y) c.z = -D u f c.z := by
    rw [D,fderiv_fun_neg]
    rfl
  rw [he,he,D_pair _ _ (diff (regD (regD h.Xreg _) _)) (diff h.Nreg),
    D_pair _ _ (diff (regD (regD h.Xreg _) _)) (diff h.Nreg),
    commute (regD h.Xreg _) (c.e k) (c.e j),h.Ni,h.Ni]
  simp only [map_smul,smul_eq_mul]
  rw [h.sym _ (c.E j),h.sym _ (c.E k)]
  have hh (a b d : Fin n) : c.B (c.E a) (D (c.e b) (D (c.e d) c.X) c.z) = 0 := h.graph2 _ _ _
  simp only [hh,mul_zero,zero_add]

end Chart

end ParabolicCurvature.Evolution
