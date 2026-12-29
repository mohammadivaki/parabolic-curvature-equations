import ParabolicCurvature.EvolutionTop
import ParabolicCurvature.CurvatureFrame
import ParabolicCurvature.CurvatureDeSitter
import ParabolicCurvature.EvolutionSpectral

/-! # The estimates for the trace of the inverse under Assumption 3.1 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature

variable {F : (Fin n → ℝ) → ℝ} {a C H δ q : ℝ} {φ : V → ℝ}

theorem inverse_quadratic (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hκ : c.κ ∈ gammaPlus n) : InverseQuadratic f := by
  intro i
  let η := D (c.e i) (field c.A) c.z
  have hs (j k) : η j k = η k j := by
    unfold η
    rw [field_D _ hf.Areg,field_D _ hf.Areg,hf.symmetric_first]
  have he := f.inequality_5_1 hf hg h hc hκ η hs
  have h₁ : ∑ j, f.w j * η j j = D (c.e i) f.value c.z := by
    rw [f.value_D hf]
    simp only [η,field_D _ hf.Areg]
  have h₂ : (∑ j, f.w j * ∑ k, (c.κ k)⁻¹ * η j k * η k j) = inverseTerm f i i := by
    unfold inverseTerm
    refine Finset.sum_congr rfl fun j _ => congrArg (f.w j * ·) ?_
    exact Finset.sum_congr rfl fun k _ => by rw [hs k j]; simp only [η,field_D _ hf.Areg]
  rw [h₁,h₂] at he
  exact he

theorem value_const {x : ℝ} (h : Assumption31i F) (hx : 0 < x) :
    F (fun _ => x) = x * n := by
  have he := h.homogeneous (fun _ => 1) (fun _ => one_pos) _ hx
  simpa [h.normalized,Pi.smul_def] using he

theorem inverse_le_trace (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hb : Inverse c b) (hκ : c.κ ∈ gammaPlus n) :
    (f.value c.z)⁻¹ ≤ traceB b c.z := by
  have hn : 0 < n := by exact_mod_cast h.dimension_pos
  have hp := trace_pos hb hf hκ hn
  have ht := inv_pos.mpr hp
  have he : (fun _ => (traceB b c.z)⁻¹) ≤ c.κ := fun i =>
    (inv_le_comm₀ hp (hκ i)).mpr (trace_component_le hb hf hκ i)
  have hh := h.strictMonoOn.monotoneOn (fun _ => ht) hκ he
  rw [value_const h ht] at hh
  rw [f.spectral_value hf hg hκ,inv_le_comm₀ (h.positive _ hκ) hp]
  exact (le_mul_of_one_le_right ht.le (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans hh

theorem value_le_max {i : Fin n} (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hκ : c.κ ∈ gammaPlus n) (hm : ∀ j, c.κ j ≤ c.κ i) :
    f.value c.z ≤ n * c.κ i := by
  have hh := h.strictMonoOn.monotoneOn hκ (show (fun _ => c.κ i) ∈ gammaPlus n from
    fun _ => hκ i) hm
  rw [value_const h (hκ i),mul_comm] at hh
  rw [f.spectral_value hf hg hκ]
  exact hh

theorem power_flat_lower (h : c.Motion (velocity d f)) (hp : Power d q φ) (hb : Inverse c b)
    (hκ : c.κ ∈ gammaPlus n) (hK : c.K = 0) (hσ : c.σ = 1) (hΦ : f.Φ = id)
    (hg : IsSpectral f.F F) (h₁ : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hq : 2 < q) (ha : 0 < a) (hd : a ≤ d.value c.z) (hs : r.s c.z ≤ H)
    (hc : ∀ i, d.constantPart i ≤ C) (hu : d.value c.z ≤ C)
    (hm : PastMax c (traceB b)) :
    traceB b c.z ≤ (2*n*C)/((q-1)*a/H) := by
  have hH := hp.support.trans_le hs
  have hq' : 0 < q - 1 := by linarith
  have hn : 0 < n := by exact_mod_cast h₁.dimension_pos
  have hF : 0 < f.value c.z := (f.spectral_value h.toFrame hg hκ).symm ▸ h₁.positive _ hκ
  apply linear_flat_bound h hb hκ hn (by positivity) hK hσ hΦ hF
    (fun i => (f.weight_pos h.toFrame hg h₁ hκ i).le)
    (inverse_quadratic h.toFrame hg h₁ hi hκ) hp.xx_zero _ hc hu hm
  intro i
  simp only [hp.linear_eq,hK,hσ,Chart.Radial.theta,ite_eq_left,one_mul,mul_one,zero_mul,sub_zero]
  have hh : d.ds * r.s c.z ≤ -(q-1)*a := by
    rw [hp.support_partial]
    linarith only [mul_le_mul_of_nonneg_left hd hq'.le]
  have ht : d.ds ≤ 0 := nonpos_of_mul_nonpos_left
    (hh.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq'.le) ha.le)) hp.support
  rw [← neg_div,le_div_iff₀ hH,← neg_mul]
  exact (mul_le_mul_of_nonpos_left hs ht).trans hh

end ParabolicCurvature.Evolution
