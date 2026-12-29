import ParabolicCurvature.RayStationary
import ParabolicCurvature.ParabolicRegularity

/-! # Convergence by integration along a fixed radial direction -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open LabelFlow Continuation

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {x : Directions n}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

theorem radial_convergence (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (Q : MotionControl G Ω a) (A : Estimates G Ω (fun _ => a)) :
    ∃ u v, u 0 = (fun _ => a) ∧ Global G Ω u ∧ Converges u v ∧ Steady G Ω v := by
  have he := E.spectral.parabolic hF E.domain E.smooth
  have hm := ball_mem E.contains B.inner
  obtain ⟨u,hu,h⟩ := global_existence E.domain E.smooth (s:=fun _ => a)
    (fun _ => contDiffAt_const) hm he (fun T _ u hu F => by
      refine ⟨A.bounds hu fun t ht => ?_⟩
      obtain ⟨b,hb,hb',H⟩ := F.at_time ht
      exact ⟨b,hb.1,⟨ht.1,hb'.le⟩,H⟩)
  have H : Global G Ω u := h
  have h₀ : u 0 = fun _ => a := hu
  have D : Bounds Ω (Ici 0) u := A.bounds hu (fun t ht =>
    ⟨t+1,add_pos_of_nonneg_of_pos ht one_pos,⟨ht,(lt_add_one _).le⟩,
      H _ (add_pos_of_nonneg_of_pos ht one_pos)⟩)
  have hsign : Signed G u := fun x => Or.inr fun t ht =>
    (flow_sign Q (H (t+1) (by positivity)) h₀ (by positivity) x).2 _
      ⟨ht.le,(lt_add_one _).le⟩
  obtain ⟨s,hsm,hi,hlim,_⟩ := H.smooth_limit D hsign
  obtain ⟨C,hC,hC'⟩ := support_model hsm fun x => E.spectral.strict (hi x)
  subst s
  have hall (t : ℝ) : ∃ K : Ray.Body n, K.s = u (max t 0) ∧ K.Strict := by
    have ht := le_max_right t (0:ℝ)
    have hT := add_pos_of_nonneg_of_pos ht one_pos
    have ht' : max t 0 ∈ Icc 0 (max t 0+1) := ⟨ht,(lt_add_one _).le⟩
    exact support_model ((H _ hT).smooth ht') fun x =>
      E.spectral.strict ((H _ hT).eqn _ ht' x).1
  choose K heK hK using hall
  exact ⟨u,C.s,h₀,H,hlim,Ray.stationary_from_rays K
    (fun t ht => (heK t).trans (congrArg u (max_eq_left ht))) hK H E hF B h₀ Q C hC' hlim hi⟩

end ParabolicCurvature.Analysis
