import ParabolicCurvature.SphericalData

/-! # Corollary 3.6 from the spherical case of Theorem 3.2 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Real

namespace ParabolicCurvature

variable {n : ℕ} {a b c q r : ℝ}

open RoundSphere

variable {F : (Fin n → ℝ) → ℝ} {φ : Ambient (n+1) → ℝ}

def sphericalPower (c q : ℝ) (φ : Ambient (n+1) → ℝ) : SphericalDatum n :=
  fun z ↦ c * z.1 ^ (1-q) * φ z.2.2

theorem sphericalPower_data (hF : Assumption31i F) (hq : 2 < q) (hφ : PositiveSmooth φ)
    (hb : 0 < b) (hb' : b < π / 2) :
    ∃ c a : ℝ, 0 < c ∧ SphericalData F (sphericalPower c q φ) a b := by
  let _ := directions_nonempty (n+1)
  have hn : 0 < n := by exact_mod_cast hF.dimension_pos
  obtain ⟨c,a,hc,ha,hab,hl,hu⟩ :=
    sphere_barriers hn hq hb hb' hφ.continuous hφ.positive
  have hp (s : ℝ) (hs : 0 < s) (ν : Directions (n+1)) :
      0 < c * s ^ (1-q) * φ ν.val :=
    mul_pos (mul_pos hc (rpow_pos_of_pos hs _)) (hφ.positive ν)
  refine ⟨c,a,hc,ha,hab,hb',fun s hs _ _ ν ↦ hp s hs ν,?_,
    spherical_hessian_independent (g:=fun s ν ↦ c * s ^ (1-q) * φ ν) hp,?_,?_⟩
  · intro s hs x hx ν
    have hs' : ContDiffAt ℝ ∞ (fun t : ℝ ↦ c * t ^ (1-q)) s :=
      contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hs.ne')
    exact (hs'.comp (s,x,ν.val) (f:=Prod.fst) contDiffAt_fst).mul
      ((hφ.smooth ν).comp (s,x,ν.val) (f:=fun z : ℝ × Ambient (n+1) × Ambient (n+1) ↦ z.2.2)
        (contDiffAt_snd.comp _ contDiffAt_snd))
  · intro u
    dsimp only [sphericalPower]
    rw [geodesicSphere_curvature hF,geodesicSphere_support]
    exact (hl ⟨normal a u.val,by simp [normal_unit]⟩).le
  intro u
  dsimp only [sphericalPower]
  rw [geodesicSphere_curvature hF,geodesicSphere_support]
  exact (hu ⟨normal b u.val,by simp [normal_unit]⟩).le

/-- The outer radius can be prescribed arbitrarily in (0,π/2). -/
theorem spherical_power_annulus (H : SphericalExistence n) (hF : Assumption31i F)
    (hS : Assumption31iii F) (hq : 2 < q) (hφ : PositiveSmooth φ)
    (hb : 0 < b) (hb' : b < π / 2) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ a < b ∧ ∃ M : SphericalSurface n,
      (∀ u : Directions n, M.X u.val ∈ annulus n a b) ∧
      ∀ u, F (M.κ u) = c * (M.s u) ^ (1-q) * φ (M.ν u.val) := by
  obtain ⟨c,a,hc,hd⟩ := sphericalPower_data hF hq hφ hb hb'
  obtain ⟨M,hm,he⟩ := H F hF hS _ a b hd
  exact ⟨c,a,hc,hd.inner,hd.order,M,hm,he⟩

theorem corollary_3_6_of_theorem_3_2 (H : SphericalExistence n) (hF : Assumption31i F)
    (hS : Assumption31iii F) (hq : 2 < q) (hφ : PositiveSmooth φ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : SphericalSurface n,
      ∀ u, F (M.κ u) = c * (M.s u) ^ (1-q) * φ (M.ν u.val) := by
  obtain ⟨b,hb,hb'⟩ := exists_between Real.pi_div_two_pos
  obtain ⟨c,a,hc,_,_,M,_,he⟩ := spherical_power_annulus H hF hS hq hφ hb hb'
  exact ⟨c,hc,M,he⟩

end ParabolicCurvature
