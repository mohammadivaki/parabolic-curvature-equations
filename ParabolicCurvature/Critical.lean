import ParabolicCurvature.EvolutionRadial
import ParabolicCurvature.Gerhardt

/-! # The identities used in the two gradient estimates -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open Evolution
namespace Evolution.Chart.Radial
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {c : Chart n U V} (r : c.Radial) {w : ℝ} {p : Fin n → ℝ}

theorem graph_relation (h : c.Frame) (hw : 0 < w)
    (hlen : c.B (r.W c.z) (r.W c.z) = c.σ * w^2) (hp : ∀ i, r.rho i = w * p i) :
    (r.s c.z / w)^2 = 1 - c.σ * ∑ i, p i ^ 2 := by
  have he := congrArg (c.B (r.W c.z)) (h.expand (r.W c.z))
  have hk : c.K * c.B (c.X c.z) (r.W c.z) = 0 := by rw [h.sym,r.tangent_K]
  have hi (i : Fin n) : c.B (c.E i) (r.W c.z) * c.B (r.W c.z) (c.E i) =
      w^2 * (p i)^2 := by
    rw [h.sym (c.E i),← mul_pow,← hp i,rho,mul_pow, sq c.σ,h.sign, one_mul,sq]
  have hs : c.σ * c.B (c.N c.z) (r.W c.z) * c.B (r.W c.z) (c.N c.z) =
      c.σ * (r.s c.z)^2 := by
    rw [h.sym (c.N c.z),s,mul_pow,sq c.σ,h.sign,one_mul]
    ring
  simp only [hlen,hk,zero_smul,add_zero,map_add,map_sum,map_smul,smul_eq_mul,hi,hs,
    ← Finset.mul_sum] at he
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hw.ne')]
  linear_combination -c.σ * he + (w^2 - r.s c.z ^ 2) * h.sign

theorem graph_support (h : c.Frame) (hp : ∀ i, r.rho i = w * p i) (i : Fin n) :
    HasDerivAt (fun t : ℝ => r.s (c.z + t • c.e i)) (w * c.κ i * p i) 0 := by
  have hd : HasDerivAt (fun t : ℝ => c.z + t • c.e i) (c.e i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (c.e i)).const_add c.z
  have he := (diff (r.s_reg h)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have he' : fderiv ℝ r.s c.z (c.e i) = w * c.κ i * p i := by
    change D (c.e i) r.s c.z = _
    rw [r.support_first h,hp]
    ring
  rw [← he']
  exact he

end Evolution.Chart.Radial
end ParabolicCurvature
