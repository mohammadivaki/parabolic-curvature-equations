import ParabolicCurvature.HeightBounds
import ParabolicCurvature.CurvatureHessian
import ParabolicCurvature.Analysis.Annulus

/-! # The estimates used for continuation of the Euclidean support flow -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

theorem concave_operator (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)) : Concave G Ω := by
  intro x z p
  have hc : Convex ℝ {A : Short.Endomorphism n | ((x.val,z,A),p) ∈ Ω} := by
    intro X hX Y hY a b ha hb hab
    have hx := E.spectral.strict (z:=((x.val,z,X),p)) hX
    have hy := E.spectral.strict (z:=((x.val,z,Y),p)) hY
    refine E.contains ((x.val,z,a • X + b • Y),p) ?_ ⟨hx.1,fun v hv => ?_⟩
    · exact unit_norm x
    have hp : 0 < ⟪v.val,X v.val⟫ := hx.2 v hv
    have hq : 0 < ⟪v.val,Y v.val⟫ := hy.2 v hv
    change 0 < ⟪v.val,a • X v.val + b • Y v.val⟫
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rcases ha.eq_or_lt with he|he
    · rw [← he,zero_add] at hab
      simpa [← he,hab] using hq
    exact add_pos_of_pos_of_nonneg (mul_pos he hp) (mul_nonneg hb hq.le)
  exact ⟨hc,fun _ hX _ hY _ _ ha hb hab =>
    E.spectral.hessian_concave hF hi ha hb hab hX hY (hc hX hY ha hb hab)⟩

def CurvatureControl (G : Point n → ℝ) (Ω : Set (Point n)) (a : ℝ) : Prop :=
  ∃ d D : ℝ, 0 < d ∧ 0 < D ∧
  ∀ T : ℝ, 0 < T → ∀ u, u 0 = (fun _ => a) → Flow G Ω (Icc 0 T) u →
    ∀ t ∈ Ico 0 T, ∀ x : Directions n, ∃ r, Radii (data (u t) x.val) r ∧
      ∀ i, r i ∈ Icc d D

theorem compact_of_control (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (A : CurvatureControl G Ω a) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ Ω ∧
    ∀ T : ℝ, 0 < T → ∀ u, u 0 = normalize (fun _ => a) → Flow G Ω (Icc 0 T) u →
      ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K := by
  obtain ⟨d,D,hd,hD,h⟩ := A
  refine ⟨_,compactRegion_compact n a b d D,?_,?_⟩
  · intro z hz
    have hi := controlled_admissible B.inner hd hz.2
    exact E.contains z hi.1 hi.2.1
  · intro T hT u hu H t ht x
    have hc : ContinuousOn (fun t => data (u t) x.val) (Icc 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact H.dataContinuous.comp (continuous_id.prodMk (continuous_const (y:=x)))
    have hh := hc.preimage_isClosed_of_isClosed isClosed_Icc
      (compactRegion_compact n a b d D).isClosed
    have h₀ : Ico 0 T ⊆ Icc 0 T ∩ (fun t => data (u t) x.val) ⁻¹' compactRegion n a b d D := by
      intro q hq
      have hq' := Ico_subset_Icc_self hq
      obtain ⟨r,hr,hb⟩ := h T hT u hu H q hq x
      obtain ⟨hs,hx⟩ := height_bounds E hF B H hu hq' x
      exact ⟨hq',compactRegion_mem B.inner hD hs hx hr hb⟩
    have h' := closure_minimal h₀ hh
    rw [closure_Ico hT.ne] at h'
    exact (h' ht).2

theorem support_flow (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (A : Estimates G Ω (fun _ => a)) :
    ∃ u v, u 0 = (fun _ => a) ∧ Global G Ω u ∧
      (∀ w, Global G Ω w → w 0 = (fun _ => a) → EqOn u w (Ici 0)) ∧
      Converges u v ∧ ∃ M : EuclideanSurface n, (∀ x, M.s x = v x.val) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,x.val) := by
  have he := E.spectral.parabolic hF E.domain E.smooth
  have hm := ball_mem E.contains B.inner
  have hs := initial_sign E.spectral.represents hF B.inner hm B.lower
  obtain ⟨u,v,hu,H,hv,hv'⟩ := existence_convergence E.domain E.smooth
    (fun _ => contDiffAt_const) hm he (Or.inr hs) A
  exact ⟨u,v,hu,H,fun w hw h₀ => H.unique hw E.domain E.smooth he (hu.trans h₀.symm),
    hv,solve_steady E.spectral.represents hv'⟩

end Analysis
end ParabolicCurvature
