import ParabolicCurvature.DatumExtension
import ParabolicCurvature.EuclideanMotion

/-! # The prescribed motion with the original Euclidean data -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T q : ℝ} {F : (Fin n → ℝ) → ℝ} {P f : PrescribedData n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open LabelFlow Continuation Space

namespace EuclideanMotion

variable (W : EuclideanMotion F f a b) {t : ℝ}

/-- The minimum of the support is the radial distance to the point
of contact of the largest centered ball. -/
theorem support_bounds (ht : t ∈ Ici 0) (y : Directions n) :
    ⟪W.X t y.val,(W.ν t y).val⟫ ∈ Icc a b := by
  refine ⟨?_,?_⟩
  · have hs : Newton.Smooth (W.s t) := by
      rw [← W.model t ht]
      exact (W.B t).smooth
    have hc : Continuous (fun x : Directions n ↦ W.s t x.val) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (hs x).continuousAt.comp continuous_subtypeVal.continuousAt
    obtain ⟨x,_,hx⟩ :=
      isCompact_univ.exists_isMinOn (show (Set.univ : Set (Directions n)).Nonempty from
        ⟨y,trivial⟩) hc.continuousOn
    have hmin : IsLocalMin (W.s t) x.val := by
      refine Eventually.of_forall fun z ↦ ?_
      change W.s t x.val ≤ W.s t z
      rw [W.radial t ht z]
      exact hx (show directionOf z ∈ Set.univ from trivial)
    obtain ⟨z,hz⟩ := (W.labels t ht).bijective.2 x
    have hh := (W.annulus t ht z).1
    have hp : 0 < W.s t x.val := by
      rw [← W.model t ht]
      exact (W.B t).positive x
    rw [W.position _ ht,hz,WeakLimit.Support.gauss,WeakLimit.Support.sphericalGradient,
      W.model t ht,hmin.fderiv_eq_zero] at hh
    simp [norm_smul,abs_of_pos hp] at hh
    rw [W.support ht]
    exact hh.trans (hx (show W.ν t y ∈ Set.univ from trivial))
  have hi := real_inner_le_norm (W.X t y.val) (W.ν t y).val
  rw [unit_norm,mul_one] at hi
  exact hi.trans (W.annulus t ht y).2

def changeData {g : PrescribedData n} (he : EqOn f g (rangeSet n a b)) :
    EuclideanMotion F g a b :=
  { W with
    velocity := by
      intro t ht y
      have hh := W.velocity t ht y
      have hx : (⟪W.X t y.val,(W.ν t y).val⟫,W.X t y.val,(W.ν t y).val) ∈ rangeSet n a b :=
        ⟨W.support_bounds ht y,W.annulus t ht y,(W.ν t y).prop⟩
      rw [he hx] at hh
      exact hh }

end EuclideanMotion

theorem theorem_3_2_euclidean_of_lift (h : HasSpectralLift F)
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hs : SmoothAnnulus P a b) :
    ∃ S : EuclideanSurface n, ∀ x, ‖S.X x.val‖ ∈ Icc a b ∧
      F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ := by
  obtain ⟨f,G,Ω,E,hf⟩ := reciprocal_speed h hF hs hp
  exact theorem_3_2_euclidean E
    (h.matrixSpeed hF (fun _ hx ↦ (contDiffAt_id.inv hx.ne').neg)) hF hi hp hf

theorem theorem_3_2_motion_of_lift (h : HasSpectralLift F)
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hs : SmoothAnnulus P a b) :
    ∃ W : EuclideanMotion F P⁻¹ a b,
      (∀ Z : EuclideanMotion F P⁻¹ a b, ∀ t ∈ Ici 0,
        W.ν t = Z.ν t ∧ ∀ y : Directions n, W.X t y.val = Z.X t y.val) ∧
      (∀ y : Directions n, IntegrableOn (fun t ↦ dt W.X t y.val) (Ioi 0)) ∧
      ∃ (S : EuclideanSurface n) (v : Ambient n → ℝ) (Y : Directions n → Ambient n),
        Converges W.s v ∧ (∀ x, S.s x = v x.val) ∧
        IsClosedEmbedding Y ∧ range Y = range (fun x : Directions n ↦ S.X x.val) ∧
        TendstoUniformly (fun t (y : Directions n) ↦ W.X t y.val) Y atTop ∧
        ∀ x, S.s x ∈ Icc a b ∧ ‖S.X x.val‖ ∈ Icc a b ∧
          F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ := by
  obtain ⟨f,G,Ω,E,hf⟩ := reciprocal_speed h hF hs hp
  have he : EqOn f P⁻¹ (rangeSet n a b) :=
    fun z hz ↦ hf _ hz.1 _ hz.2.1 ⟨_,hz.2.2⟩
  obtain ⟨W,hW,hv,S,v,Y,hc,hx,hY,hY',hT,hS⟩ := theorem_3_2_motion E
    (h.matrixSpeed hF (fun _ hx ↦ (contDiffAt_id.inv hx.ne').neg)) hF hi hp hf
  exact ⟨W.changeData he,fun Z ↦ hW (Z.changeData he.symm),hv,S,v,Y,hc,hx,hY,hY',hT,
    fun x ↦ ⟨(hS x).1,(hS x).2.1,(hS x).2.2.2⟩⟩

end Analysis

end ParabolicCurvature
