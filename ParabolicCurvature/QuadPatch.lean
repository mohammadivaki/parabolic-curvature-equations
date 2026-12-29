import ParabolicCurvature.QuadInverse

/-! # Transporting local coordinates by the normal motion -/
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

variable {Q : Model Z}

structure LocalData (Z : Geometry n m a b) (R : RadialEquation F m)
    (s : Ambient n → ℝ) (x : Directions n) : Prop where
  smooth : Newton.Smooth s
  admissible : data s x.val ∈ R.Ω
  height : s x.val ∈ Icc a b

structure Patch (Q : Model Z) (R : RadialEquation F m)
    (u : ℝ → Ambient n → ℝ) (t : ℝ) (x : Directions n) where
  X : FrameSpace n → Ambient (n+1)
  N : FrameSpace n → Ambient (n+1)
  label : FrameSpace n → Directions n
  basis : PrincipalBasis Q (u t) x (R.curvature u t x)
  smoothX : ContDiffAt ℝ ∞ X (t,0)
  smoothN : ContDiffAt ℝ ∞ N (t,0)
  smoothL : ContDiffAt ℝ ∞ (fun z => (label z).val) (t,0)
  center : label (t,0) = x
  law : ∀ᶠ z in 𝓝 (t,(0 : Coord n)),
    LocalData Z R (u (sliceTime t z.1)) (label z) ∧
    X z = Z.graph (u (sliceTime t z.1)) (label z).val ∧
    N z = Z.normal (u (sliceTime t z.1)) (label z).val
  plane : ∀ᶠ v in 𝓝 (0 : Coord n), basis.proj (X (t,v)) = basis.proj (X (t,0)) + v
  motion : 0 < t → ∀ᶠ z in 𝓝 (t,(0 : Coord n)),
    D (1,0) X z = (m.σ * R.residual (data (u z.1) (label z).val)) • N z

theorem Motion.patch (H : Motion Z R (Icc 0 T) u) (Q : Model Z)
    (A : Flow R.G R.Ω (Icc 0 T) u)
    (hr : ∀ r ∈ Icc 0 T, ∀ z : Directions n, u r z.val ∈ Icc a b)
    (htilt : Z.Tilt R) (hκ : Z.Principal R) (ht : t ∈ Ico 0 T) (x : Directions n) :
    Nonempty (Patch Q R u t x) := by
  classical
  have ht' : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  obtain ⟨P⟩ := Q.basis htilt hκ (A.smooth ht') (A.eqn t ht' x).1 (hr t ht' x)
  obtain ⟨y,hy⟩ := (H.labels t ht').bijective.2 x
  have hp := H.geometry t ht'
  have he : H.X t y.val = Z.graph (u t) x.val := by rw [hp.position,hy]
  have hs : ContDiffAt ℝ ∞ (H.X t) y.val :=
    (H.smooth t ht' y).comp (f:=fun v => (t,v)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have ho (k) (hk : k ∈ Tangent y) :
      Q.B (Z.normal (u t) x.val) (fderiv ℝ (H.X t) y.val k) = 0 := by
    have hh := hp.orthogonal y k hk
    rw [hp.normal,hy,Q.metric] at hh
    exact hh
  have hX (z : Directions n) : Q.B (H.X t z.val) (H.X t z.val) = Q.K := by
    rw [hp.position]; exact Q.pos _ _
  obtain ⟨L,hL,hreg,hu,hg⟩ := P.graph_inverse (H.X t) y he hs (hp.immersed y) ho hX
  let J := fun z : FrameSpace n => (sliceTime t z.1,L z.2)
  let d := fun v : Coord n => if h : L v ∈ sphere (0 : Ambient n) 1 then
    (⟨L v,h⟩ : Directions n) else y
  let l := fun z : FrameSpace n => H.η (sliceTime t z.1) (d z.2)
  let X := H.X.uncurry ∘ J
  let N := H.N.uncurry ∘ J
  have hst := GraphPatch.slice_self t
  have hJ : J (t,0) = (t,y.val) := by simp only [J,hst,hL]
  have hdiff : ContDiffAt ℝ ∞ J (t,0) := by
    refine ContDiffAt.prodMk ?_ (hreg.comp (f:=Prod.snd) (t,(0 : Coord n)) contDiffAt_snd)
    by_cases hz : t = 0
    · simp only [sliceTime,hz,ite_true]; exact contDiffAt_const
    simp only [sliceTime,hz,ite_false]; exact contDiffAt_fst
  have hX' : ContDiffAt ℝ ∞ X (t,0) :=
    ContDiffAt.comp (g:=H.X.uncurry) _ (by rw [hJ]; exact H.smooth t ht' y) hdiff
  have hN : ContDiffAt ℝ ∞ N (t,0) :=
    ContDiffAt.comp (g:=H.N.uncurry) _ (by rw [hJ]; exact H.smooth_normal t ht' y) hdiff
  have hM : ContDiffAt ℝ ∞ (H.M.uncurry ∘ J) (t,0) :=
    ContDiffAt.comp (g:=H.M.uncurry) _ (by rw [hJ]; exact H.smooth_labels t ht' y) hdiff
  have htime : ∀ᶠ z in 𝓝 (t,(0 : Coord n)), sliceTime t z.1 ∈ Icc 0 T := by
    by_cases hz : t = 0
    · exact Eventually.of_forall fun z => by simpa [sliceTime,hz] using ht'
    have hm : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm hz)) ht.2
    simpa only [sliceTime,hz,ite_false] using
      (continuous_fst.tendsto (t,(0 : Coord n))).eventually (eventually_mem_set.mpr hm)
  have hv : ∀ᶠ z in 𝓝 (t,(0 : Coord n)), (d z.2).val = L z.2 :=
    ((continuous_snd.tendsto (t,(0 : Coord n))).eventually hu).mono fun z hz => by
      simp only [d,dite_eq_left hz]
  refine ⟨X,N,l,P,hX',hN,?_,?_,?_,?_,?_⟩
  · apply hM.congr_of_eventuallyEq
    filter_upwards [htime,hv] with z hz hz'
    change (H.η _ (d z.2)).val = H.M _ (L z.2)
    rw [← hz',(H.labels _ hz).value]
  · have hh : d 0 = y := Subtype.ext (hv.self_of_nhds.trans hL)
    simp only [l,hh,hst,hy]
  · filter_upwards [htime,hv] with z hz hz'
    refine ⟨⟨A.smooth hz,(A.eqn _ hz _).1,hr _ hz _⟩,?_,?_⟩
    · change H.X _ (L z.2) = _
      rw [← hz',(H.geometry _ hz).position]
    change H.N _ (L z.2) = _
    rw [← hz',(H.geometry _ hz).normal]
  · filter_upwards [hg] with v h
    simp only [X,Function.comp_apply,J,Function.uncurry,hst,hL]
    exact h
  intro htpos
  have he' : ∀ r, sliceTime t r = r := fun r => ite_eq_right htpos.ne'
  filter_upwards [htime,hv,ParabolicCurvature.Evolution.nearby hX'] with z hz hz' hd
  rw [he'] at hz
  have hd' : HasDerivAt (fun r => X (r,z.2)) (D (1,0) X z) z.1 :=
    hd.hasFDerivAt.comp_hasDerivAt (f:=fun r => (r,z.2)) z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _))
  apply hd'.unique
  simp only [X,N,l,Function.comp_apply,J,Function.uncurry,he',← hz']
  exact H.velocity _ hz (d z.2)

namespace Patch
variable (P : Patch Q R u t x)

theorem position : P.X (t,0) = Z.graph (u t) x.val := by
  rw [P.law.self_of_nhds.2.1,P.center,GraphPatch.slice_self]

theorem normal : P.N (t,0) = Z.normal (u t) x.val := by
  rw [P.law.self_of_nhds.2.2,P.center,GraphPatch.slice_self]

include P in
theorem center_data : LocalData Z R (u t) x := by
  have h := P.law.self_of_nhds.1
  rwa [P.center,GraphPatch.slice_self] at h

end Patch

end ParabolicCurvature.Analysis.Polar
