import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second derivatives of the prescribed power along a line -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {s q a t x : ℝ} {φ : ℝ → ℝ}

theorem rpow_D {g : ℝ → ℝ} {y : ℝ} (h : HasDerivAt g y x) (hg : 0 < g x) (p : ℝ) :
    HasDerivAt (fun t => g t ^ p) (g x ^ p * (p * y / g x)) x := by
  convert h.rpow_const (p:=p) (Or.inl hg.ne') using 1
  rw [Real.rpow_sub_one hg.ne']
  ring

theorem rpow_DD (hc : ContDiffAt ℝ 2 φ x) (hp : 0 < φ x) (q : ℝ) :
    HasDerivAt (deriv (fun t => φ t ^ q)) (φ x ^ q *
      (q * deriv (deriv φ) x / φ x + q * (q-1) * (deriv φ x / φ x)^2)) x := by
  have hd := hc.differentiableAt (by simp)
  have he := (hc.derivWithin (m:=1) (by exact le_rfl)).differentiableAt (by simp)
  have h : (fun t => φ t ^ q * (q * deriv φ t / φ t)) =ᶠ[𝓝 x] deriv (fun t => φ t ^ q) := by
    filter_upwards [hc.eventually (by simp), hc.continuousAt.eventually (lt_mem_nhds hp)] with t ht ht'
    exact (rpow_D (ht.differentiableAt (by simp)).hasDerivAt ht' q).deriv.symm
  have h' := (rpow_D hd.hasDerivAt hp q).mul
    ((he.hasDerivAt.const_mul q).div hd.hasDerivAt hp.ne')
  apply HasDerivAt.congr_of_eventuallyEq _ h.symm
  convert h' using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem power_DD (hs : 0 < s) (hc : ContDiffAt ℝ 2 φ 0) (q a : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => (s + t*a) ^ (1-q) * φ t))
      (s ^ (1-q) * (deriv (deriv φ) 0 + 2 * (1-q) * (a/s) * deriv φ 0 +
        q*(q-1)*(a/s)^2 * φ 0)) 0 := by
  let g (t : ℝ) := s + t*a
  have hg (x) : HasDerivAt g a x := by
    simpa [g] using ((hasDerivAt_id' x).mul_const a).const_add s
  have h0 : g 0 = s := by simp [g]
  have hpos : 0 < g 0 := h0.symm ▸ hs
  have hgs : ContDiff ℝ 2 g := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hgd := rpow_DD hgs.contDiffAt hpos (1-q)
  have hdg : deriv g = fun _ => a := funext fun x => (hg x).deriv
  rw [hdg,deriv_const',h0] at hgd
  have h₁ := hc.differentiableAt (by simp)
  have h₂ := (hc.derivWithin (m:=1) (by exact le_rfl)).differentiableAt (by simp)
  let v (t : ℝ) := g t ^ (1-q)
  have hd : HasDerivAt v (s ^ (1-q) * ((1-q)*a/s)) 0 := by
    simpa only [h0] using rpow_D (hg 0) hpos (1-q)
  have he : deriv (fun t => v t * φ t) =ᶠ[𝓝 (0:ℝ)] (fun t => deriv v t * φ t + v t * deriv φ t) := by
    filter_upwards [hc.eventually (by simp),(hg 0).continuousAt.eventually (lt_mem_nhds hpos)] with t ht hp
    exact deriv_mul ((rpow_D (hg t) hp (1-q)).differentiableAt) (ht.differentiableAt (by simp))
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (hgd.mul h₁.hasDerivAt).add (hd.mul h₂.hasDerivAt) using 1
  have hv : deriv (fun t => g t ^ (1-q)) 0 = _ := hd.deriv
  simp only [v,h0,hv]
  field_simp
  ring

end ParabolicCurvature
