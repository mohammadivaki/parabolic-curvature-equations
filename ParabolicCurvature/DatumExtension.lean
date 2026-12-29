import ParabolicCurvature.MotionLift
import ParabolicCurvature.SpectralSpeed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth positive extension of the reciprocal data from the closed annulus -/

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


/-- Smoothness up to the boundary in the extension sense. Only the values of
P on the compact set of admissible arguments must agree with the extension. -/
def SmoothAnnulus (P : PrescribedData n) (a b : ℝ) : Prop :=
  ∃ (Q : PrescribedData n) (U : Set (Args (Ambient n))),
    IsOpen U ∧ rangeSet n a b ⊆ U ∧ ContDiffOn ℝ ∞ Q U ∧ EqOn Q P (rangeSet n a b)

theorem smoothAnnulus_of_open {U : Set (Args (Ambient n))} (hu : IsOpen U)
    (hi : rangeSet n a b ⊆ U) (hs : ContDiffOn ℝ ∞ P U) : SmoothAnnulus P a b :=
  ⟨P,U,hu,hi,hs,fun _ _ ↦ rfl⟩

theorem positive_reciprocal_extension {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K U : Set X} {Q : X → ℝ}
    (hk : IsClosed K) (hu : IsOpen U) (hi : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ Q U) (hp : ∀ x ∈ K, 0 < Q x) :
    ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      (∀ x ∈ K, f =ᶠ[𝓝 x] Q⁻¹) ∧ ∀ x ∉ U, f x = 1 := by
  let V := U ∩ Q ⁻¹' Ioi 0
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have h := (hs.contDiffAt (hu.mem_nhds hx.1)).continuousAt
    exact inter_mem (hu.mem_nhds hx.1) (h (Ioi_mem_nhds hx.2))
  have hkv : K ⊆ V := fun x hx ↦ ⟨hi hx,hp x hx⟩
  obtain ⟨W,hw,hkw,hwv⟩ := normal_exists_closure_subset hk hv hkv
  obtain ⟨D,hd,hkd,hdw⟩ := normal_exists_closure_subset hk hw hkw
  obtain ⟨χ,hχ,hχ',hW,hD⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=⊤) hw isClosed_closure hdw
  let f (x : X) := χ x * (Q x)⁻¹ + (1 - χ x)
  have he (x : X) (hx : x ∉ W) : f x = 1 := by
    have hz : χ x = 0 := Function.notMem_support.mp (by rw [hW]; exact hx)
    simp [f,hz]
  refine ⟨f,contDiff_iff_contDiffAt.mpr fun x ↦ ?_,fun x ↦ ?_,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ closure W
    · have hq : ContDiffAt ℝ ∞ Q x := hs.contDiffAt (hu.mem_nhds (hwv hx).1)
      have hr : 0 < Q x := (hwv hx).2
      exact (hχ.contDiffAt.mul (hq.inv hr.ne')).add (contDiffAt_const.sub hχ.contDiffAt)
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact he y (fun h ↦ hy (subset_closure h))
  · by_cases hx : x ∈ W
    · have ht := hχ' (mem_range_self x)
      have ht' : 0 < χ x := lt_of_le_of_ne ht.1 (Ne.symm (Function.mem_support.mp
        (by rwa [hW] : x ∈ Function.support χ)))
      have hr : 0 < Q x := (hwv (subset_closure hx)).2
      exact add_pos_of_pos_of_nonneg (mul_pos ht' (inv_pos.mpr hr)) (sub_nonneg.mpr ht.2)
    rw [he x hx]
    exact one_pos
  · filter_upwards [hd.mem_nhds (hkd hx)] with y hy
    simp [f,(hD y).mp (subset_closure hy)]
  exact he x fun h ↦ hx (hwv (subset_closure h)).1

theorem SmoothAnnulus.extension (hs : SmoothAnnulus P a b) (hp : EuclideanData P a b) :
    ∃ f : PrescribedData n, Agrees f P a b ∧ (∀ z, 0 < f z) ∧ ContDiff ℝ ∞ f := by
  obtain ⟨Q,U,hu,hi,hQ,h⟩ := hs
  have hpos (z) (hz : z ∈ rangeSet n a b) : 0 < Q z := by
    rw [h hz]
    exact hp.positive _ (hp.inner.trans_le hz.1.1) _ hz.2.1 ⟨_,hz.2.2⟩
  obtain ⟨f,hf,hf',he,_⟩ :=
    positive_reciprocal_extension (compact_rangeSet n a b).isClosed hu hi hQ hpos
  refine ⟨f,?_,hf',hf⟩
  intro s h₁ x h₂ u
  have hz : (s,x,u.val) ∈ rangeSet n a b := ⟨h₁,h₂,u.prop⟩
  rw [(he _ hz).eq_of_nhds,Pi.inv_apply,h hz]

theorem reciprocal_speed (h : HasSpectralLift F) (hF : Assumption31i F)
    (hs : SmoothAnnulus P a b) (hp : EuclideanData P a b) :
    ∃ f G Ω, ExtendedSpeed .reciprocal F f G Ω ∧ Agrees f P a b := by
  obtain ⟨f,hf,hf',hc⟩ := hs.extension hp
  obtain ⟨G,Ω,E⟩ := h.extended hF .reciprocal (f:=f)
    (fun s _ x _ v _ ↦ hf' (s,x,v)) (fun _ _ _ _ _ _ ↦ hc.contDiffAt)
  exact ⟨f,G,Ω,E,hf⟩

end Analysis

end ParabolicCurvature
