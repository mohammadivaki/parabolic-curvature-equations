import ParabolicCurvature.QuadPatch

/-! # Spatial derivatives in the transported graph charts -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Patch
variable {Q : Model Z} (P : Patch Q R u t x)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem restrict_D (r : ℝ) (v : Coord n) {f : FrameSpace n → V} {z : Coord n}
    (h : DifferentiableAt ℝ f (r,z)) :
    D v (fun a => f (r,a)) z = D (0,v) f (r,z) := by
  have he : HasFDerivAt (fun a : Coord n => (r,a))
      (ContinuousLinearMap.inr ℝ ℝ (Coord n)) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact congrArg (fun L : Coord n →L[ℝ] V => L v) (h.hasFDerivAt.comp z he).fderiv

def Spatial (z : FrameSpace n) : Prop :=
  ∀ v : Coord n, ∃ k ∈ Tangent (P.label z),
    D (0,v) P.X z = fderiv ℝ (Z.graph (u (sliceTime t z.1))) (P.label z).val k ∧
    D (0,v) P.N z = fderiv ℝ (Z.normal (u (sliceTime t z.1))) (P.label z).val k

theorem spatial (ht : Z.Tilt R) : ∀ᶠ z in 𝓝 (t,(0 : Coord n)), P.Spatial z := by
  let L (z) := (P.label z).val
  have hh : (fun y => (innerSL ℝ (L y)) (L y)) =ᶠ[𝓝 (t,0)] fun _ => 1 := by
    refine Eventually.of_forall fun y => ?_
    change ⟪(P.label y).val,(P.label y).val⟫ = 1
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  filter_upwards [nearby P.smoothX,nearby P.smoothN,nearby P.smoothL,
    hh.eventuallyEq_nhds,P.law.eventually_nhds] with z hX hN hL hunit hlaw
  intro v
  have hp := D_congr (0,v) hunit
  change DifferentiableAt ℝ L z at hL
  rw [D_pair _ _ hL hL,D_const] at hp
  change ⟪L z,D (0,v) L z⟫ + ⟪D (0,v) L z,L z⟫ = 0 at hp
  rw [real_inner_comm (L z)] at hp
  have hn : D (0,v) L z ∈ Tangent (P.label z) := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪L z,_⟫ = 0
    linarith
  have hc : Tendsto (fun a : Coord n => (z.1,a)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).tendsto z.2
  have hd : DifferentiableAt ℝ (fun a => L (z.1,a)) z.2 :=
    hL.comp (f:=fun a => (z.1,a)) _ (differentiableAt_const z.1 |>.prodMk differentiableAt_id)
  have he {f : FrameSpace n → Ambient (n+1)} {g : Ambient n → Ambient (n+1)}
      (hf : DifferentiableAt ℝ f z) (hg : ContDiffAt ℝ ∞ g (L z))
      (heq : (fun a => f (z.1,a)) =ᶠ[𝓝 z.2] g ∘ fun a => L (z.1,a)) :
      D (0,v) f z = fderiv ℝ g (L z) (D (0,v) L z) := by
    have hh := D_congr v heq
    rw [D_comp (f:=fun a => L (z.1,a)) v (diff hg) hd,restrict_D z.1 v hf,
      restrict_D z.1 v hL,Prod.mk.eta] at hh
    exact hh
  have hr := hlaw.self_of_nhds.1
  have h := Geometry.At.of_jet ht hr.smooth hr.admissible hr.height
  exact ⟨_,hn,he hX h.smooth_graph ((hc.eventually hlaw).mono fun _ hz => hz.2.1),
    he hN h.smooth_stationary_normal ((hc.eventually hlaw).mono fun _ hz => hz.2.2)⟩

theorem plane_D (v : Coord n) {f : FrameSpace n → Ambient (n+1)} {g : Coord n → Coord n}
    (hf : ContDiffAt ℝ ∞ f (t,0)) (h : (fun z => P.basis.proj (f (t,z))) =ᶠ[𝓝 0] g) :
    (fun z => P.basis.proj (D (0,v) f (t,z))) =ᶠ[𝓝 0] D v g := by
  have hc : Tendsto (fun z : Coord n => (t,z)) (𝓝 0) (𝓝 (t,0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  filter_upwards [h.eventuallyEq_nhds,hc.eventually (nearby hf)] with z he hz
  have hx : DifferentiableAt ℝ (fun a => f (t,a)) z :=
    hz.comp z (differentiableAt_const t |>.prodMk differentiableAt_id)
  have heq : P.basis.proj ∘ (fun a => f (t,a)) =ᶠ[𝓝 z] g := he
  have hh := D_congr v heq
  rw [D_comp _ P.basis.proj.differentiableAt hx,restrict_D t v hz] at hh
  simp only [D,ContinuousLinearMap.fderiv] at hh
  exact hh

theorem first (v : Coord n) :
    (fun z => P.basis.proj (D (0,v) P.X (t,z))) =ᶠ[𝓝 0] fun _ => v := by
  refine (P.plane_D v P.smoothX P.plane).trans (Eventually.of_forall fun z => ?_)
  exact congrArg (fun L : Coord n →L[ℝ] Coord n => L v)
    (((hasFDerivAt_id (𝕜:=ℝ) z).const_add (P.basis.proj (P.X (t,0)))).fderiv)

theorem plane_next {v : Coord n} {f : FrameSpace n → Ambient (n+1)} {C : Coord n}
    (hf : ContDiffAt ℝ ∞ f (t,0))
    (h : (fun z => P.basis.proj (f (t,z))) =ᶠ[𝓝 0] fun _ => C) :
    (fun z => P.basis.proj (D (0,v) f (t,z))) =ᶠ[𝓝 0] fun _ => 0 :=
  (P.plane_D v hf h).trans (Eventually.of_forall fun _ => D_const ..)

def axis (i : Fin n) : Coord n := Pi.single i 1

theorem center_pair (ht : Z.Tilt R) (i : Fin n) :
    D (0,axis i) P.X (t,0) = P.basis.E i ∧
    D (0,axis i) P.N (t,0) = R.curvature u t x i • P.basis.E i := by
  have hh := (P.spatial ht).self_of_nhds (axis i)
  simp only [P.center,GraphPatch.slice_self] at hh
  obtain ⟨k,hk,hx,hn⟩ := hh
  have he : P.basis.proj (fderiv ℝ (Z.graph (u t)) x.val k) = axis i := by
    rw [← hx]; exact (P.first _).self_of_nhds
  rw [hx,hn,P.basis.tangent_sum (P.basis.tangent_graph hk),P.basis.principal_component hk]
  simp [he,axis,Pi.single_apply,ite_smul]


end Patch

end ParabolicCurvature.Analysis.Polar
