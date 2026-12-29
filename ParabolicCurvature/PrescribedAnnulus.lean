import ParabolicCurvature.SpectralLocal
import ParabolicCurvature.SpectralExamples
import ParabolicCurvature.SpectralSchwarz
import ParabolicCurvature.Spectral
import ParabolicCurvature.DatumMotion

/-! # The Euclidean flow for the positive prescribed function f -/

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

variable {ψ : Ambient n → ℝ}


/-- Smoothness up to the boundary is expressed by a smooth representative
on a neighborhood of the closed annulus. -/
structure PrescribedAnnulus (f : PrescribedData n) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  positive : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, ‖x‖ ∈ Icc a b →
    ∀ u : Directions n, 0 < f (s,x,u.val)
  smooth : ∃ U : Set (Args (Ambient n)), IsOpen U ∧
    (∀ s : ℝ, 0 < s → ∀ x : Ambient n, ‖x‖ ∈ Icc a b →
      ∀ u : Directions n, (s,x,u.val) ∈ U) ∧ ContDiffOn ℝ ∞ f U
  hessian : ∀ s : ℝ, 0 < s → ∀ x : Ambient n, ‖x‖ ∈ Icc a b →
    ∀ u : Directions n, ∀ v : Ambient n, v ≠ 0 →
    0 < lineHessian (fun y => (f (s,y,u.val))⁻¹) x v
  lower : ∀ u : Directions n, n / a ≤ f (a,a • u.val,u.val)
  upper : ∀ u : Directions n, f (b,b • u.val,u.val) ≤ n / b

theorem PrescribedAnnulus.reciprocal (h : PrescribedAnnulus f a b) :
    EuclideanData f⁻¹ a b ∧ SmoothAnnulus f⁻¹ a b := by
  obtain ⟨U,hu,hsub,hc⟩ := h.smooth
  constructor
  · refine ⟨h.inner,h.order,fun s hs x hx u => inv_pos.mpr (h.positive s hs x hx u),
      ?_,h.hessian,?_,?_⟩
    · intro s hs x hx u
      exact (hc.contDiffAt (hu.mem_nhds (hsub s hs x hx u))).inv (h.positive s hs x hx u).ne'
    · simpa only [Pi.inv_apply,inv_inv] using h.lower
    simpa only [Pi.inv_apply,inv_inv] using h.upper
  let V := U ∩ f ⁻¹' Ioi 0
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have h' := (hc.contDiffAt (hu.mem_nhds hx.1)).continuousAt
    exact inter_mem (hu.mem_nhds hx.1) (h' (Ioi_mem_nhds hx.2))
  refine smoothAnnulus_of_open hv ?_ ((hc.mono inter_subset_left).inv fun z hz =>
    (show 0 < f z from hz.2).ne')
  rintro ⟨s,x,u⟩ ⟨hs,hx,hv⟩
  have hp := h.inner.trans_le hs.1
  exact ⟨hsub s hp x hx ⟨u,hv⟩,h.positive s hp x hx ⟨u,hv⟩⟩

def EuclideanConclusion (F : (Fin n → ℝ) → ℝ) (f : PrescribedData n) (a b : ℝ) : Prop :=
    ∃ W : EuclideanMotion F f a b,
      (∀ Z : EuclideanMotion F f a b, ∀ t ∈ Ici 0,
        W.ν t = Z.ν t ∧ ∀ y : Directions n, W.X t y.val = Z.X t y.val) ∧
      (∀ y : Directions n, IntegrableOn (fun t ↦ dt W.X t y.val) (Ioi 0)) ∧
      ∃ (S : EuclideanSurface n) (v : Ambient n → ℝ) (Y : Directions n → Ambient n),
        Converges W.s v ∧ (∀ x, S.s x = v x.val) ∧
        IsClosedEmbedding Y ∧ range Y = range (fun x : Directions n ↦ S.X x.val) ∧
        TendstoUniformly (fun t (y : Directions n) ↦ W.X t y.val) Y atTop ∧
        ∀ x, S.s x ∈ Icc a b ∧ ‖S.X x.val‖ ∈ Icc a b ∧
          F (S.κ x) = f (S.s x,S.X x.val,x.val)

theorem theorem_3_2_of_spectral_lift (h : HasSpectralLift F) (hF : Assumption31i F)
    (hi : Assumption31ii F) (hp : PrescribedAnnulus f a b) :
    EuclideanConclusion F f a b := by
  obtain ⟨h₁,h₂⟩ := hp.reciprocal
  have hff : (f⁻¹)⁻¹ = f := by funext z; simp
  have hh := theorem_3_2_motion_of_lift h hF hi h₁ h₂
  rw [hff] at hh
  simpa only [EuclideanConclusion,Pi.inv_apply,inv_inv] using hh

theorem theorem_3_2_of_collisions (h : HasCollisionLift F) (hF : Assumption31i F)
    (hi : Assumption31ii F) (hp : PrescribedAnnulus f a b) :
    EuclideanConclusion F f a b :=
  theorem_3_2_of_spectral_lift (h.spectralLift hF) hF hi hp

theorem theorem_3_2_root {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : PrescribedAnnulus f a b) : EuclideanConclusion (normalizedRoot k) f a b := by
  obtain ⟨hF,hi⟩ := normalizedRoot_structure hk hkn
  exact theorem_3_2_of_spectral_lift (normalizedRoot_lift hk hkn) hF hi hp

end Analysis
end ParabolicCurvature
