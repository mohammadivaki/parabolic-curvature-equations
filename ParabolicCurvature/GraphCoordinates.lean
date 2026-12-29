import ParabolicCurvature.GraphPatch
import ChristoffelMinkowski.ConeSupport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Graph coordinates for the normal motion

At the fixed time we extend the parametrization by adding the signed radial
displacement in the direction of the chosen normal. Its differential is an
isomorphism. The inverse function theorem then gives the labels to be held
fixed as time varies. -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {F : Point n → ℝ} {Ω : Set (Point n)} {s u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {T t : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


namespace NormalMotion

private theorem graph_inverse {Z : Ambient n → Ambient n} (x y : Directions n)
    (hs : ContDiffAt ℝ ∞ Z y.val)
    (hi : InjOn (fderiv ℝ Z y.val) (Tangent y : Set (Ambient n)))
    (ho : ∀ z : Directions n, ⟪Z z.val,x.val⟫ ≤ ⟪Z y.val,x.val⟫) :
    ∃ R : Ambient n → Ambient n, R 0 = y.val ∧ ContDiffAt ℝ ∞ R 0 ∧
      (∀ᶠ v in 𝓝 (0 : Ambient n), R v ∈ sphere (0 : Ambient n) 1) ∧
      ∀ w : Ambient n, ⟪x.val,w⟫ = 0 → ∀ᶠ v in 𝓝 (0 : Ambient n),
        ⟪w,Z (R v)⟫ = ⟪w,Z y.val⟫ + ⟪w,v⟫ := by
  let Y := fun z : Ambient n => Z (unit z) + (‖z‖-1) • x.val
  have hn : y.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hy : unit y.val = y.val := by simp [unit]
  have hc : ContDiffAt ℝ ∞ Z (unit y.val) := hy.symm ▸ hs
  have hu := unit_smooth hn
  have hr : ContDiffAt ℝ ∞ (fun z => ‖z‖) y.val := contDiffAt_norm ℝ hn
  have hY : ContDiffAt ℝ ∞ Y y.val :=
    (hc.comp y.val hu).add ((hr.sub contDiffAt_const).smul contDiffAt_const)
  have hker (v : Ambient n) (hv : fderiv ℝ Y y.val v = 0) : v = 0 := by
    let a := fderiv ℝ (fun z : Ambient n => ‖z‖) y.val v
    let w := fderiv ℝ unit y.val v
    have hz : ∀ᶠ r : ℝ in 𝓝 0, y.val + r • v ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually_ne
        (show y.val + (0 : ℝ) • v ≠ 0 by simpa)
    have hd : HasDerivAt (fun r : ℝ => Z (unit (y.val + r • v))) (fderiv ℝ Z y.val w) 0 := by
      have hh : HasFDerivAt Z (fderiv ℝ Z y.val) (unit (y.val + (0 : ℝ) • v)) := by
        rw [zero_smul,add_zero,hy]
        exact (hs.differentiableAt (by simp)).hasFDerivAt
      exact hh.comp_hasDerivAt 0 (Newton.along hu v)
    have he : fderiv ℝ Z y.val w + a • x.val = 0 :=
      ((hd.add (((Newton.along hr v).sub_const 1).smul_const x.val)).unique
        (Newton.along hY v)).trans hv
    have hm : IsLocalMax (fun r : ℝ => ⟪Z (unit (y.val + r • v)),x.val⟫) 0 := by
      filter_upwards [hz] with r h
      rw [zero_smul,add_zero,hy]
      exact ho ⟨_,unit_mem h⟩
    have he' : ⟪fderiv ℝ Z y.val w,x.val⟫ = 0 := by
      simpa using hm.hasDerivAt_eq_zero (hd.inner ℝ (hasDerivAt_const _ x.val))
    have ha : a = 0 := by
      have hh := congrArg (fun z => ⟪z,x.val⟫) he
      simpa [inner_add_left,he',real_inner_smul_left,real_inner_self_eq_norm_sq] using hh
    rw [ha,zero_smul,add_zero] at he
    have hw : w ∈ Tangent y := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [← hy]; exact Cone.unit_tangent hn v)
    have hw' : w = 0 := hi hw ((Tangent y).zero_mem) (he.trans (map_zero _).symm)
    have hv' : HasDerivAt (fun t : ℝ => y.val + t • v) v 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y.val
    have hh : ‖y.val + (0 : ℝ) • v‖ • w + a • unit (y.val + (0 : ℝ) • v) = v :=
      ((Newton.along hr v).smul (Newton.along hu v)).unique
        (hv'.congr_of_eventuallyEq (hz.mono fun _ h => Cone.norm_unit h))
    simpa [ha,hw'] using hh.symm
  let A := (fderiv ℝ Y y.val).toLinearMap
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  let e := (LinearEquiv.ofBijective A ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    ).toContinuousLinearEquiv
  have hd : HasFDerivAt Y (e : Ambient n →L[ℝ] Ambient n) y.val :=
    (hY.differentiableAt (by simp)).hasFDerivAt
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L := hY.localInverse hd hinfty
  let W := fun v => L (Y y.val + v)
  have hW : W 0 = y.val := by
    simp only [W,L,add_zero,hY.localInverse_apply_image hd hinfty]
  have hL : ContDiffAt ℝ ∞ W 0 := by
    have hh : ContDiffAt ℝ ∞ L (Y y.val + 0) := by
      rw [add_zero]
      exact hY.to_localInverse hd hinfty
    exact hh.comp (f:=fun v => Y y.val + v) 0 (contDiffAt_const.add contDiffAt_id)
  have hW' : ∀ᶠ v in 𝓝 (0 : Ambient n), W v ≠ 0 :=
    hL.continuousAt.eventually_ne (by rw [hW]; exact hn)
  have hcont : Tendsto (fun v => Y y.val + v) (𝓝 (0 : Ambient n)) (𝓝 (Y y.val)) := by
    simpa using! ((continuous_const (y := Y y.val)).add continuous_id).tendsto (0 : Ambient n)
  have he : ∀ᶠ v in 𝓝 (0 : Ambient n), Y (W v) = Y y.val + v :=
    hcont.eventually (hY.hasStrictFDerivAt hd hinfty).eventually_right_inverse
  refine ⟨fun v => unit (W v),by simp only [hW,hy],?_,hW'.mono fun _ h => unit_mem h,?_⟩
  · exact (unit_smooth (show W 0 ≠ 0 by rw [hW]; exact hn)).comp 0 hL
  intro w hw
  filter_upwards [he] with v hv
  have hw' : ⟪w,x.val⟫ = 0 := (real_inner_comm _ _).trans hw
  simpa only [Y,inner_add_right,real_inner_smul_right,hw',mul_zero,add_zero,hy] using
    congrArg (fun z => ⟪w,z⟫) hv

/-- Every immersed normal motion gives graph coordinates adapted to each
tangent plane. At the initial time we use only the spatial parametrization. -/
theorem graph_patch_of_motion (H : NormalMotion F (Icc 0 T) u) (t : ℝ)
    (ht : t ∈ Ico 0 T) (x : Directions n) : Nonempty (GraphPatch F u t x) := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le⟩
  obtain ⟨y,hy⟩ := (H.labels t ht').bijective.2 x
  obtain ⟨Z,hZ⟩ := H.immersed t ht'
  have he (z : Directions n) : Z z.val = H.X t z.val :=
    (hZ z).1.trans ((near_position (H.smooth t ht')).self_of_nhds z)
  have ho (z : Directions n) : ⟪Z z.val,x.val⟫ ≤ ⟪Z y.val,x.val⟫ := by
    rw [(hZ y).1,(hZ z).1,← hy]
    exact (H.outward t ht').supporting y z
  obtain ⟨R,hR,hs,hu,hg⟩ := graph_inverse x y (hZ y).2.1 (hZ y).2.2 ho
  let A := fun z : PatchSpace n => (sliceTime t z.1,R z.2)
  let X := H.X.uncurry ∘ A
  let N := H.M.uncurry ∘ A
  have hst : sliceTime t t = t := by by_cases h : t = 0 <;> simp [sliceTime,h]
  have hA : A (t,0) = (t,y.val) := by simp only [A,hst,hR]
  have hdiff : ContDiffAt ℝ ∞ A (t,0) := by
    refine ContDiffAt.prodMk ?_ (hs.comp (f := Prod.snd) (t,(0 : Ambient n)) contDiffAt_snd)
    by_cases hz : t = 0
    · simp only [sliceTime,hz,ite_true]
      exact contDiffAt_const
    simp only [sliceTime,hz,ite_false]
    exact contDiffAt_fst
  have hX : ContDiffAt ℝ ∞ X (t,0) := by
    exact ContDiffAt.comp (g:=H.X.uncurry) _ (by rw [hA]; exact H.smooth t ht' y) hdiff
  have hN : ContDiffAt ℝ ∞ N (t,0) := by
    exact ContDiffAt.comp (g:=H.M.uncurry) _ (by rw [hA]; exact H.smooth_labels t ht' y) hdiff
  have htime : ∀ᶠ z in 𝓝 (t,(0 : Ambient n)), sliceTime t z.1 ∈ Icc 0 T := by
    by_cases hz : t = 0
    · exact Eventually.of_forall fun z => by simpa [sliceTime,hz] using ht'
    have hm : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm hz)) ht.2
    simpa only [sliceTime,hz,ite_false] using
      (continuous_fst.tendsto (t,(0 : Ambient n))).eventually (eventually_mem_set.mpr hm)
  have hv : ∀ᶠ z in 𝓝 (t,(0 : Ambient n)), R z.2 ∈ sphere (0 : Ambient n) 1 :=
    (continuous_snd.tendsto (t,(0 : Ambient n))).eventually hu
  refine ⟨X,N,hX,hN,?_,?_,?_,?_,?_⟩
  · simp only [N,Function.comp_apply,hA,Function.uncurry,(H.labels _ ht').value,hy]
  · filter_upwards [htime,hv] with z hz hz'
    change ‖H.M (sliceTime t z.1) (R z.2)‖ = 1
    rw [(H.labels _ hz).value ⟨_,hz'⟩,norm_eq_of_mem_sphere]
  · filter_upwards [htime,hv] with z hz hz'
    change H.X (sliceTime t z.1) (R z.2) =
      G u (sliceTime t z.1) (H.M (sliceTime t z.1) (R z.2))
    rw [(H.labels _ hz).value ⟨_,hz'⟩,H.position _ hz ⟨_,hz'⟩]
  · intro w hw
    filter_upwards [hu,hg w hw] with v hv' hg'
    simp only [X,Function.comp_apply,A,Function.uncurry,hst,hR]
    rw [← he y,← he ⟨_,hv'⟩]
    exact hg'
  intro htpos
  have he' : ∀ r, sliceTime t r = r := fun r => ite_eq_right htpos.ne'
  filter_upwards [htime,hv,Evolution.nearby hX] with z hz hz' hd
  rw [he'] at hz
  let d : Directions n := ⟨_,hz'⟩
  have hh : N z = (H.ν z.1 d).val := by
    change H.M (sliceTime t z.1) (R z.2) = _
    rw [he']
    exact (H.labels _ hz).value d
  rw [hh]
  have hd' : HasDerivAt (fun r => X (r,z.2)) (Evolution.D (1,0) X z) z.1 :=
    hd.hasFDerivAt.comp_hasDerivAt (f:=fun r => (r,z.2)) z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _))
  apply hd'.unique
  simp only [X,Function.comp_apply,A,Function.uncurry,he']
  exact H.velocity _ hz d

theorem graph_patch (H : NormalMotion F (Icc 0 T) u) (_hT : 0 < T)
    (_hc : ∀ t ∈ Icc 0 T, ∃ B : WeakLimit.Support (Ambient n) n, B.s = u t ∧ B.Strict)
    (t : ℝ) (ht : t ∈ Ico 0 T) (x : Directions n) :
    Nonempty (GraphPatch F u t x) :=
  H.graph_patch_of_motion t ht x

end NormalMotion

end ParabolicCurvature.Analysis
