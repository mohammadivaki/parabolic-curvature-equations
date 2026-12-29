import ParabolicCurvature.DualElliptic
import ParabolicCurvature.DualFiber
import ParabolicCurvature.DualIdentity
import ParabolicCurvature.PolarDuality
import ParabolicCurvature.PolarTiltBounds
import ParabolicCurvature.QuadFlow
import ParabolicCurvature.CurvedConclusion

/-! # Theorem 3.2 in the three curved ambient spaces and Corollary 3.6 -/

noncomputable section
open Real Set
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature
open Analysis Analysis.Polar Evolution RoundSphere

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000

theorem Analysis.Polar.full_dual : FullDual := by
  intro n F m w d J a b f hF hi W hJ H hm
  obtain ⟨χ,hχ⟩ := W.inverse
  obtain ⟨ℓ,L,hℓ,hbound⟩ := exists_bounds (n:=n) W hJ
  have ho := dual_open (n:=n) (m:=m) W.toWarping hχ W.image_open
  have hs : ContDiffOn ℝ ∞ (dualSpeed F m w χ f) (dualDomain m w d χ J n) :=
    fun z hz => (dual_smooth hF W.toWarping hχ H hz).contDiffWithinAt
  have hp := dual_parabolic hF W.toWarping hχ H
  have hc := dual_concave (m:=m) hF hi W.toWarping χ f
  have he := dual_evaluate (L:=L) (m:=m) hF W.toWarping hJ hχ hℓ f
  exact ⟨Recovery.Parameters m w n a b ℓ L,inferInstance,inferInstance,
    radial_duality hF W H hm hJ hℓ hbound ho hs hp hc he⟩

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

theorem theorem_3_2_sphere {f : SphericalDatum n}
    (hF : Assumption31i F) (hi : Assumption31iii F)
    (hp : SphericalData F f a b) :
    ∃ (g : Point n → ℝ) (H : SourceRealization (spherical n hp.inner hp.outer)
        (Ioo 0 (π/2)) f g), ∃ u s,
      NormalConclusion (spherical n hp.inner hp.outer)
        (radial hF sin_projective.toWarping H.source) u s ∧
      ∃ M : SphericalSurface n,
        M.X = (spherical n hp.inner hp.outer).graph s ∧
        M.ν = (spherical n hp.inner hp.outer).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  obtain ⟨g,H,u,s,E,S⟩ := full_dual.sphere hF hi hp
  have hd : ∀ r ∈ Icc a b, 0 < deriv (spherical n hp.inner hp.outer).θ r := by
    intro r hr
    change 0 < deriv sin r
    rw [Real.deriv_sin]
    exact (sin_warping.pos r ⟨hp.inner.trans_le hr.1,hr.2.trans_lt hp.outer⟩).2
  exact ⟨g,H,u,s,E.with_labels
    (radial_tilt (Z:=spherical n hp.inner hp.outer) hF sin_warping H.source)
    (spherical_quadric hp.inner hp.outer) hd hp.order.le,S⟩

theorem theorem_3_2_hyperbolic {f : HyperbolicDatum n}
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : HyperbolicData F f a b) :
    ∃ (g : Point n → ℝ) (H : SourceRealization (hyperbolic n hp.inner b) (Ioi 0) f g), ∃ u s,
      NormalConclusion (hyperbolic n hp.inner b)
        (radial hF sinh_projective.toWarping H.source) u s ∧
      ∃ M : HyperbolicSurface n,
        M.X = (hyperbolic n hp.inner b).graph s ∧
        M.ν = (hyperbolic n hp.inner b).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ HyperbolicMotion.annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  obtain ⟨g,H,u,s,E,S⟩ := full_dual.hyperbolic_case hF hi hp
  have hd : ∀ r ∈ Icc a b, 0 < deriv (hyperbolic n hp.inner b).θ r := by
    intro r hr
    change 0 < deriv sinh r
    rw [Real.deriv_sinh]
    exact cosh_pos _
  exact ⟨g,H,u,s,E.with_labels
    (radial_tilt (Z:=hyperbolic n hp.inner b) hF sinh_warping H.source)
    (hyperbolic_quadric hp.inner b) hd hp.order.le,S⟩

theorem theorem_3_2_deSitter {f : DeSitterDatum n}
    (hF : Assumption31i F) (hi : Assumption31iv F)
    (hp : DeSitterData F f a b) :
    ∃ (g : Point n → ℝ) (H : SourceRealization (deSitter n a b) (Ioi 0) f g), ∃ u s,
      NormalConclusion (deSitter n a b)
        (radial hF (cosh_projective (m:=.deSitter) rfl).toWarping H.source) u s ∧
      ∃ M : DeSitterSurface n,
        M.X = (deSitter n a b).graph s ∧
        M.ν = (deSitter n a b).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ DeSitterMotion.annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  obtain ⟨g,H,u,s,E,S⟩ := full_dual.deSitter_case hF hi hp
  have hd : ∀ r ∈ Icc a b, 0 < deriv (deSitter n a b).θ r := by
    intro r hr
    change 0 < deriv cosh r
    rw [Real.deriv_cosh]
    exact sinh_pos_iff.mpr (hp.inner.trans_le hr.1)
  exact ⟨g,H,u,s,E.with_labels
    (radial_tilt (Z:=deSitter n a b) hF cosh_warping H.source)
    (lorentzian_quadric (m:=.deSitter) rfl a b) hd hp.order.le,S⟩

theorem corollary_3_6 {φ : Ambient (n+1) → ℝ} {q : ℝ} (hF : Assumption31i F)
    (hi : Assumption31iii F) (hq : 2 < q) (hφ : PositiveSmooth φ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : SphericalSurface n,
      ∀ x, F (M.κ x) = c * (M.s x) ^ (1-q) * φ (M.ν x.val) := by
  obtain ⟨b,hb,hb'⟩ := exists_between Real.pi_div_two_pos
  obtain ⟨c,a,hc,hp⟩ := sphericalPower_data hF hq hφ hb hb'
  obtain ⟨_,_,_,_,_,M,_,_,_,he⟩ := theorem_3_2_sphere hF hi hp
  exact ⟨c,hc,M,he⟩

end ParabolicCurvature
