import ParabolicCurvature.QuadComponents

/-! # Graph coordinates over the principal tangent plane -/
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

namespace PrincipalBasis
variable {Q : Model Z} {κ : Coord n} (P : PrincipalBasis Q s x κ)

theorem graph_inverse (Y : Ambient n → Ambient (n+1)) (y : Directions n)
    (hy : Y y.val = Z.graph s x.val)
    (hs : ContDiffAt ℝ ∞ Y y.val)
    (hi : InjOn (fderiv ℝ Y y.val) (Tangent y : Set (Ambient n)))
    (ho : ∀ k ∈ Tangent y, Q.B (Z.normal s x.val) (fderiv ℝ Y y.val k) = 0)
    (hX : ∀ z : Directions n, Q.B (Y z.val) (Y z.val) = Q.K) :
    ∃ L : Coord n → Ambient n, L 0 = y.val ∧ ContDiffAt ℝ ∞ L 0 ∧
      (∀ᶠ v in 𝓝 (0 : Coord n), L v ∈ sphere (0 : Ambient n) 1) ∧
      ∀ᶠ v in 𝓝 (0 : Coord n), P.proj (Y (L v)) = P.proj (Y y.val) + v := by
  let U := fun z : Ambient n => Y (unit z)
  let W := fun z : Ambient n => (‖z‖, P.proj (U z))
  have hn : y.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : unit y.val = y.val := by simp [unit]
  have hc : ContDiffAt ℝ ∞ Y (unit y.val) := he.symm ▸ hs
  have hu := unit_smooth hn
  have hr : ContDiffAt ℝ ∞ (fun z => ‖z‖) y.val := contDiffAt_norm ℝ hn
  have hU : ContDiffAt ℝ ∞ U y.val := hc.comp y.val hu
  have hW : ContDiffAt ℝ ∞ W y.val := hr.prodMk (P.proj.contDiff.contDiffAt.comp _ hU)
  have hker (v : Ambient n) (hv : fderiv ℝ W y.val v = 0) : v = 0 := by
    let a := fderiv ℝ (fun z : Ambient n => ‖z‖) y.val v
    let w := fderiv ℝ unit y.val v
    have hz : ∀ᶠ r : ℝ in 𝓝 0, y.val + r • v ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually_ne
        (show y.val + (0 : ℝ) • v ≠ 0 by simpa)
    have hd : D v U y.val = fderiv ℝ Y y.val w := by
      change D v (Y ∘ unit) y.val = _
      rw [D_comp _ (diff hc) (diff hu),he]
      rfl
    have hg : HasDerivAt (fun r : ℝ => P.proj (U (y.val + r • v))) (P.proj (D v U y.val)) 0 :=
      P.proj.hasFDerivAt.comp_hasDerivAt 0 (Newton.along hU v)
    have hab : (a,P.proj (D v U y.val)) = 0 :=
      (((Newton.along hr v).prodMk hg).unique (Newton.along hW v)).trans hv
    have ha : a = 0 := congrArg Prod.fst hab
    have hp : P.proj (D v U y.val) = 0 := congrArg Prod.snd hab
    have hw : w ∈ Tangent y := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [← he]; exact Cone.unit_tangent hn v)
    have hrad : Q.B (Z.graph s x.val) (D v U y.val) = 0 := by
      have hh : (fun z => Q.B (U z) (U z)) =ᶠ[𝓝 y.val] fun _ => Q.K :=
        (eventually_ne_nhds hn).mono fun z hz => hX ⟨_,unit_mem hz⟩
      have h := D_congr v hh
      rw [D_pair _ _ (diff hU) (diff hU),D_const,Q.sym (D v U y.val),
        show U y.val = Z.graph s x.val by simp only [U,he,hy]] at h
      linarith
    have htan : tangential (Q:=Q) (s:=s) (x:=x) (D v U y.val) :=
      ⟨by rw [hd]; exact ho _ hw,hrad⟩
    have hh := P.tangent_sum htan
    simp only [hp,Pi.zero_apply,zero_smul,Finset.sum_const_zero] at hh
    rw [hd] at hh
    have hw' : w = 0 := hi hw ((Tangent y).zero_mem) (hh.trans (map_zero _).symm)
    have hv' : HasDerivAt (fun t : ℝ => y.val + t • v) v 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y.val
    have hh : ‖y.val + (0 : ℝ) • v‖ • w + a • unit (y.val + (0 : ℝ) • v) = v :=
      ((Newton.along hr v).smul (Newton.along hu v)).unique
        (hv'.congr_of_eventuallyEq (hz.mono fun _ h => Cone.norm_unit h))
    simpa [ha,hw'] using hh.symm
  let A := (fderiv ℝ W y.val).toLinearMap
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  have hdim : Module.finrank ℝ (Ambient n) = Module.finrank ℝ (FrameSpace n) := by
    simp [Ambient,FrameSpace,Coord,Module.finrank_prod,Nat.add_comm]
  let e := (LinearEquiv.ofBijective A ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    ).toContinuousLinearEquiv
  have hd : HasFDerivAt W (e : Ambient n →L[ℝ] FrameSpace n) y.val :=
    (diff hW).hasFDerivAt
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L := hW.localInverse hd hinfty
  let J := fun v : Coord n => W y.val + ((0:ℝ),v)
  let V := L ∘ J
  have hJ : J 0 = W y.val := add_zero _
  have hV : V 0 = y.val := by
    simp only [V,L,Function.comp_apply,hJ,hW.localInverse_apply_image hd hinfty]
  have hreg : ContDiffAt ℝ ∞ J 0 := contDiffAt_const.add (contDiffAt_const.prodMk contDiffAt_id)
  have hL : ContDiffAt ℝ ∞ V 0 := by
    have hh : ContDiffAt ℝ ∞ L (J 0) := by
      rw [hJ]
      exact hW.to_localInverse hd hinfty
    exact hh.comp _ hreg
  have hV' : ∀ᶠ v in 𝓝 (0 : Coord n), V v ≠ 0 :=
    hL.continuousAt.eventually_ne (by rw [hV]; exact hn)
  have hcont : Tendsto J (𝓝 0) (𝓝 (W y.val)) := hJ ▸ hreg.continuousAt
  have hr' : ∀ᶠ v in 𝓝 (0 : Coord n), W (V v) = J v :=
    hcont.eventually (hW.hasStrictFDerivAt hd hinfty).eventually_right_inverse
  refine ⟨unit ∘ V,by simp only [Function.comp_apply,hV,he],?_,hV'.mono fun _ h => unit_mem h,?_⟩
  · exact (unit_smooth (show V 0 ≠ 0 by rw [hV]; exact hn)).comp 0 hL
  filter_upwards [hr'] with v hv
  change P.proj (U (V v)) = _
  rw [← show U y.val = Y y.val by rw [show U y.val = Y (unit y.val) from rfl,he]]
  exact congrArg Prod.snd hv

end PrincipalBasis

end ParabolicCurvature.Analysis.Polar
