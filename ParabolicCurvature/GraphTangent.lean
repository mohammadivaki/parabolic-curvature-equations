import ParabolicCurvature.GraphPatch
import ParabolicCurvature.EvolutionChart

/-! # The tangent identities in a transported graph chart -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis.GraphPatch
open ParabolicCurvature.Evolution

variable {n : ℕ} {u : ℝ → Ambient n → ℝ} {t : ℝ} {x : Directions n}
    {G : Point n → ℝ} (P : GraphPatch G u t x)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem restrict_D (r : ℝ) (v : Ambient n) {f : PatchSpace n → V} {z : Ambient n}
    (h : DifferentiableAt ℝ f (r,z)) :
    D v (fun a => f (r,a)) z = D (0,v) f (r,z) := by
  have he : HasFDerivAt (fun a : Ambient n => (r,a))
      (ContinuousLinearMap.inr ℝ ℝ (Ambient n)) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact congrArg (fun L : Ambient n →L[ℝ] V => L v) (h.hasFDerivAt.comp z he).fderiv

theorem plane_D {w : Ambient n} (v : Ambient n) {f : PatchSpace n → Ambient n} {g : Ambient n → ℝ}
    (hf : ContDiffAt ℝ ∞ f (t,0)) (h : (fun z => ⟪w,f (t,z)⟫) =ᶠ[𝓝 0] g) :
    (fun z => ⟪w,D (0,v) f (t,z)⟫) =ᶠ[𝓝 0] D v g := by
  have hc : Tendsto (fun z : Ambient n => (t,z)) (𝓝 0) (𝓝 (t,0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  filter_upwards [h.eventuallyEq_nhds,hc.eventually (nearby hf)] with z he hz
  have hx : DifferentiableAt ℝ (fun a => f (t,a)) z :=
    hz.comp z (differentiableAt_const t |>.prodMk differentiableAt_id)
  have heq : (innerSL ℝ w) ∘ (fun a => f (t,a)) =ᶠ[𝓝 z] g := he
  have hh := D_congr v heq
  rw [D_comp _ (innerSL ℝ w).differentiableAt hx,restrict_D t v hz] at hh
  simp only [D,ContinuousLinearMap.fderiv] at hh
  exact hh

theorem plane {w : Ambient n} (hw : ⟪x.val,w⟫ = 0) (v : Ambient n) :
    (fun z => ⟪w,D (0,v) P.X (t,z)⟫) =ᶠ[𝓝 0] fun _ => ⟪w,v⟫ := by
  have heq : (fun z => ⟪w,P.X (t,z)⟫) =ᶠ[𝓝 0]
      (fun z => ⟪w,P.X (t,0)⟫ + (innerSL ℝ w) z) := P.graph w hw
  refine (plane_D v P.smoothX heq).trans (Eventually.of_forall fun z => ?_)
  exact congrArg (fun L : Ambient n →L[ℝ] ℝ => L v)
    (((innerSL ℝ w).hasFDerivAt (x:=z)).const_add ⟪w,P.X (t,0)⟫).fderiv

theorem plane_next {w v : Ambient n} {f : PatchSpace n → Ambient n} {C : ℝ}
    (hf : ContDiffAt ℝ ∞ f (t,0))
    (h : (fun z => ⟪w,f (t,z)⟫) =ᶠ[𝓝 0] fun _ => C) :
    (fun z => ⟪w,D (0,v) f (t,z)⟫) =ᶠ[𝓝 0] fun _ => 0 :=
  (plane_D v hf h).trans (Eventually.of_forall fun _ => D_const ..)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

theorem tangent : ∀ᶠ y in 𝓝 (t,(0 : Ambient n)), ∀ z : Directions n, P.N y = z.val →
    ∀ B : WeakLimit.Support (Ambient n) n, B.s = u (sliceTime t y.1) → B.Strict →
    ∀ v : Ambient n, ⟪z.val,D (0,v) P.X y⟫ = 0 ∧ ⟪z.val,D (0,v) P.N y⟫ = 0 ∧
    ∀ i, ⟪Newton.direction B z i,D (0,v) P.X y⟫ =
      B.radii z i * ⟪Newton.direction B z i,D (0,v) P.N y⟫ := by
  have hh : (fun y => (innerSL ℝ (P.N y)) (P.N y)) =ᶠ[𝓝 (t,0)] fun _ => 1 := by
    filter_upwards [P.unit] with y hy
    change ⟪P.N y,P.N y⟫ = 1
    rw [real_inner_self_eq_norm_sq,hy,one_pow]
  filter_upwards [nearby P.smoothX,nearby P.smoothN,hh.eventuallyEq_nhds,
    P.image.eventually_nhds] with y hX hN hunit himage
  intro z hz B he _ v
  have hp := D_congr (0,v) hunit
  rw [D_pair _ _ hN hN,D_const] at hp
  change ⟪P.N y,D (0,v) P.N y⟫ + ⟪D (0,v) P.N y,P.N y⟫ = 0 at hp
  rw [hz,real_inner_comm z.val] at hp
  have hn : ⟪z.val,D (0,v) P.N y⟫ = 0 := by linarith
  let w : Tangent z := ⟨_,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
  have hc : Tendsto (fun a : Ambient n => (y.1,a)) (𝓝 y.2) (𝓝 y) :=
    (continuous_const.prodMk continuous_id).tendsto y.2
  have h : (fun a => P.X (y.1,a)) =ᶠ[𝓝 y.2] B.gauss ∘ (fun a => P.N (y.1,a)) := by
    filter_upwards [hc.eventually himage] with a ha
    simpa only [Function.comp_apply,LabelFlow.gauss_eq he] using ha
  have hg : DifferentiableAt ℝ B.gauss (P.N (y.1,y.2)) := by
    rw [Prod.mk.eta,hz]
    exact diff (B.gauss_smooth z)
  have hc' : DifferentiableAt ℝ (fun a => P.N (y.1,a)) y.2 :=
    hN.comp _ (differentiableAt_const y.1 |>.prodMk differentiableAt_id)
  have hd := D_congr v h
  rw [D_comp (f:=fun a => P.N (y.1,a)) v hg hc',restrict_D y.1 v hX,restrict_D y.1 v hN,Prod.mk.eta,hz] at hd
  rw [hd]
  exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B.derivative_tangent z w),
    hn, B.dGauss_component z w⟩

theorem slice_self (t : ℝ) : sliceTime t t = t := by by_cases h : t = 0 <;> simp [sliceTime,h]

theorem tangent_ext (B : WeakLimit.Support (Ambient n) n) {v w : Ambient n}
    (hv : ⟪x.val,v⟫ = 0) (hw : ⟪x.val,w⟫ = 0)
    (h : ∀ i, ⟪Newton.direction B x i,v⟫ = ⟪Newton.direction B x i,w⟫) : v = w := by
  have he := (Newton.Frame.of_basis B x).expansion
  have h₁ := he v
  simp only [h,he w,Newton.project,hv,hw,zero_smul,sub_zero] at h₁
  exact h₁.symm

theorem center_X (B : WeakLimit.Support (Ambient n) n) (he : B.s = u t) (hs : B.Strict)
    (i : Fin n) : D (0,Newton.direction B x i) P.X (t,0) = Newton.direction B x i := by
  have h := P.tangent.self_of_nhds x P.center B (by rw [slice_self,he]) hs
  have hf := Newton.Frame.of_basis B x
  exact tangent_ext B (h _).1 (hf.normal i) fun j =>
    (P.plane (hf.normal j) _).self_of_nhds

theorem center_N (B : WeakLimit.Support (Ambient n) n) (he : B.s = u t) (hs : B.Strict)
    (i : Fin n) : D (0,Newton.direction B x i) P.N (t,0) =
      (B.radii x i)⁻¹ • Newton.direction B x i := by
  have h := P.tangent.self_of_nhds x P.center B (by rw [slice_self,he]) hs
    (Newton.direction B x i)
  have hf := Newton.Frame.of_basis B x
  refine tangent_ext B h.2.1 (by rw [real_inner_smul_right,hf.normal,mul_zero]) ?_
  intro j
  have hd := h.2.2 j
  rw [P.center_X B he hs,hf.orth] at hd
  rw [real_inner_smul_right,hf.orth]
  apply (mul_left_cancel₀ (hs x j).ne')
  rw [← hd]
  by_cases hij : j = i
  · subst j
    simp [(hs x i).ne']
  · simp [hij]

end Analysis.GraphPatch
end ParabolicCurvature
