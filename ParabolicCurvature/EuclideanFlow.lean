import ParabolicCurvature.MotionLift
import ParabolicCurvature.RayFlow
import ParabolicCurvature.Prescribed

/-! # The estimates used for continuation of the Euclidean support flow -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {P f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

theorem flow_of_control (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (B : Barriers f a b) (A : MotionControl G Ω a) :
    ∃ u v, u 0 = (fun _ => a) ∧ Global G Ω u ∧
      (∀ w, Global G Ω w → w 0 = (fun _ => a) → EqOn u w (Ici 0)) ∧
      Converges u v ∧ Steady G Ω v := by
  obtain ⟨K,hK,hsub,hmem⟩ := compact_of_control E hF B A.radii
  obtain ⟨A'⟩ := estimates_of_compact E.domain E.smooth (s:=fun _ => a)
    (fun _ => contDiffAt_const) (ball_mem E.contains B.inner)
    (E.spectral.parabolic hF E.domain E.smooth) (concave_operator E hF hi) hK hsub hmem
  have he := E.spectral.parabolic hF E.domain E.smooth
  obtain ⟨u,v,hu,H,hv,hv'⟩ := radial_convergence E hF B A A'
  exact ⟨u,v,hu,H,fun w hw h₀ => H.unique hw E.domain E.smooth he (hu.trans h₀.symm),
    hv,hv'⟩


theorem limit_height (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (B : Barriers f a b) (H : Global G Ω u) (hu : u 0 = fun _ => a)
    (h : Converges u s) (x : Directions n) :
    s x.val ∈ Icc a b ∧ ‖position (data s x.val)‖ ∈ Icc a b := by
  have hd := data_tendsto (f:=u) (g:=s) (x:=x.val) (fun m => (h m).tendsto_at x.prop)
  have hc : Continuous (fun z : Point n => (z.1.2.1,‖position z‖)) := by unfold position; fun_prop
  have hlim := (hc.tendsto _).comp hd
  refine ((isClosed_Icc (a:=a) (b:=b)).prod (isClosed_Icc (a:=a) (b:=b))).mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact height_bounds E hF B (H (t+1) (by linarith)) hu ⟨ht,(lt_add_one _).le⟩ x

theorem euclidean_support_flow (R : Realization F P a b)
    (hF : Assumption31i F) (hi : Assumption31ii F) (hp : EuclideanData P a b) :
    ∃ u v, u 0 = (fun _ => a) ∧ Global R.G R.Ω u ∧
      (∀ w, Global R.G R.Ω w → w 0 = (fun _ => a) → EqOn u w (Ici 0)) ∧
      Converges u v ∧ ∃ M : EuclideanSurface n, (∀ x, M.s x = v x.val) ∧
        ∀ x, ‖M.X x.val‖ ∈ Icc a b ∧ F (M.κ x) = (P (M.s x,M.X x.val,x.val))⁻¹ := by
  have E := R.extended
  have B := barriers_of_agrees hp R.agrees
  obtain ⟨u,v,hu,H,hunique,hv,hs⟩ :=
    flow_of_control E hF hi.inverse_concave B (R.control hF hi hp)
  obtain ⟨M,hM,hb⟩ := support_model hs.1
    (fun x => E.spectral.strict (hs.2 x).1)
  subst v
  refine ⟨u,M.s,hu,H,hunique,hv,fromSupport M hb,fromSupport_s M hb,fun x => ?_⟩
  have hh := limit_height E hF B H hu hv x
  rw [data_position] at hh
  have he := (hs.2 x).2
  rw [E.spectral.represents.value _ (hs.2 x).1 _ (data_radii M hb x),
    Law.zero,data_position] at he
  rw [fromSupport_s]
  exact ⟨hh.2,he.trans (R.agrees _ hh.1 _ hh.2 x)⟩

theorem euclidean_existence_of_realizations
    (H : ∀ F : (Fin n → ℝ) → ℝ, Assumption31i F → Assumption31ii F →
      ∀ P a b, EuclideanData P a b → Nonempty (Realization F P a b)) :
    EuclideanExistence n := by
  intro F hF hi P a b hp
  obtain ⟨R⟩ := H F hF hi P a b hp
  obtain ⟨_,_,_,_,_,_,M,_,hM⟩ := euclidean_support_flow R hF hi hp
  exact ⟨M,fun x => (hM x).2⟩

end Analysis
end ParabolicCurvature
