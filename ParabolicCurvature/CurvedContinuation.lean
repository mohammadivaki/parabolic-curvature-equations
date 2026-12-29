import ParabolicCurvature.CurvedDual
import ParabolicCurvature.CurvedIntegral

/-! # Continuation and convergence for the radial equation

We continue the flow using the estimates in dual coordinates. The
radial integral and the positive lower bound for v give integrability
of the normal speed in each fixed direction. Its limit therefore
vanishes, as on page 19. -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


def CurvedLaw.orientation : CurvedLaw → ℝ
  | .deSitter => -1
  | _ => 1

namespace RadialEquation

variable {m : CurvedLaw} {R : RadialEquation F m}

/-- The sign supplied by the evolution of the normal speed on every
compact subinterval of strict convexity. -/
def Preserved (R : RadialEquation F m) (a b : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u, R.Finite a b T u → ∀ t ∈ Ioo 0 T, ∀ x : Directions n,
    0 ≤ m.orientation * R.G (data (u t) x.val)

private theorem Preserved.speed (hsign : R.Preserved a b) (H : Global R.G R.Ω u)
    (hu : u 0 = fun _ => m.initial a b) (t : ℝ) (ht : 0 < t) (x : Directions n) :
    0 ≤ m.orientation * R.G (data (u t) x.val) := by
  have hT := add_pos ht one_pos
  exact hsign (t+1) hT u ⟨hu,H _ hT⟩ t ⟨ht,lt_add_one _⟩ x

private theorem Preserved.signed (hsign : R.Preserved a b) (H : Global R.G R.Ω u)
    (hu : u 0 = fun _ => m.initial a b) : Signed R.G u := by
  intro x
  cases m with
  | riemannian | deSitterPower =>
    right
    intro t ht
    simpa [CurvedLaw.orientation] using hsign.speed H hu t ht x
  | deSitter =>
    left
    intro t ht
    simpa [CurvedLaw.orientation] using hsign.speed H hu t ht x

/-- The limit is a smooth strictly convex solution in the closed annulus. -/
structure Solution (R : RadialEquation F m) (a b : ℝ) (s : Ambient n → ℝ) : Prop where
  smooth : Newton.Smooth s
  admissible : ∀ x : Directions n, data s x.val ∈ R.Ω
  height : ∀ x : Directions n, s x.val ∈ Icc a b
  strict : ∀ x : Directions n, R.κ (data s x.val) ∈ gammaPlus n
  equation : ∀ x : Directions n, F (R.κ (data s x.val)) = R.f (data s x.val)

/-- The weighted integral is the total change of the radial coordinate.
The constant comparing the two integrals is independent of direction. -/
structure LongTime (R : RadialEquation F m) (a b : ℝ)
    (u : ℝ → Ambient n → ℝ) (s : Ambient n → ℝ) : Prop where
  initial : u 0 = (fun _ => m.initial a b)
  global : Global R.G R.Ω u
  unique : ∀ w, Global R.G R.Ω w → w 0 = (fun _ => m.initial a b) → EqOn u w (Ici 0)
  height : ∀ t ∈ Ici 0, ∀ x : Directions n, u t x.val ∈ Icc a b
  derivative : ∀ t, 0 < t → ∀ x : Directions n,
    HasDerivAt (fun r => u r x.val)
      (m.σ * (R.v (data (u t) x.val) * R.residual (data (u t) x.val))) t
  monotone : ∀ x : Directions n, MonotoneOn (fun t => m.orientation * u t x.val) (Ici 0)
  integral : ∀ t, 0 ≤ t → ∀ x : Directions n,
    |u t x.val - u 0 x.val| =
      ∫ r in (0:ℝ)..t, R.v (data (u r) x.val) * |R.residual (data (u r) x.val)|
  improper : ∃ C : ℝ, 0 < C ∧ ∀ x : Directions n,
    IntegrableOn (fun t => R.residual (data (u t) x.val)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), R.v (data (u t) x.val) * |R.residual (data (u t) x.val)|) =
      |s x.val-u 0 x.val| ∧
    (∫ t in Ioi (0:ℝ), |R.residual (data (u t) x.val)|) ≤ C * |s x.val-u 0 x.val|
  converges : Converges u s
  stationary : R.Solution a b s

private theorem monotone (hsign : R.Preserved a b) (H : Global R.G R.Ω u)
    (hu : u 0 = fun _ => m.initial a b) (x : Directions n) :
    MonotoneOn (fun t => m.orientation * u t x.val) (Ici 0) := by
  have hc : ContinuousOn (fun t => u t x.val) (Ici 0) := (data_continuous H x).fst.snd.fst
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => m.orientation *
    R.G (data (u t) x.val)) (convex_Ici _) (continuousOn_const.mul hc) ?_ ?_
  · rw [interior_Ici]
    exact fun r hr => ((H.derivative x r hr).const_mul _).hasDerivWithinAt
  rw [interior_Ici]
  exact fun t ht => hsign.speed H hu t ht x

private theorem continuation_of_estimates (A : R.Barriers a b)
    (h : Nonempty (Estimates R.G R.Ω (fun _ => m.initial a b)))
    (hsign : R.Preserved a b) :
    ∃ u s, R.LongTime a b u s := by
  obtain ⟨E⟩ := h
  obtain ⟨u,hu,H⟩ := global_existence R.domain R.smooth (s:=fun _ => m.initial a b)
    (fun _ => contDiffAt_const) A.initial R.elliptic
    (fun T _ v hv H => by
      refine ⟨E.bounds hv fun t ht => ?_⟩
      obtain ⟨r,hr,hr',H'⟩ := H.at_time ht
      exact ⟨r,hr.1,⟨ht.1,hr'.le⟩,H'⟩)
  have Hg : Global R.G R.Ω u := H
  have hT (t : ℝ) (ht : t ∈ Ici 0) : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  have hI (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  have hb (t : ℝ) (ht : t ∈ Ici 0) : ∀ x : Directions n, u t x.val ∈ Icc a b :=
    annulus A (u:=u) ⟨hu,H _ (hT t ht)⟩ (hI t ht)
  let B : Bounds R.Ω (Ici 0) u :=
    E.bounds hu (fun t ht => ⟨t+1,hT t ht,hI t ht,H _ (hT t ht)⟩)
  have hdir := hsign.signed Hg hu
  choose v hv using Hg.pointwise B hdir
  let s := fun z => v (directionOf z)
  have hp (z : Ambient n) : Tendsto (fun t => u t z) atTop (𝓝 (s z)) := by
    apply (hv (directionOf z)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ((H _ (hT t ht)).radial t (hI t ht) z).symm
  obtain ⟨hs,hlim⟩ := smooth_limit_of_pointwise B.isOpen B.contains
    (fun t ht => ((H _ (hT t ht)).spatial t (hI t ht)).mono B.avoids)
    B.derivatives (fun x _ => hp x)
  obtain ⟨δ,hd,hδ⟩ := B.compact.exists_forall_le' (R.continuous.mono B.inside)
    (fun z hz => R.tilt _ (B.inside hz))
  have hi (x : Directions n) := improper_integral Hg hdir hd
    (fun t ht y => hδ _ (B.data_mem t ht y)) x (hp x.val)
  have hk (x : Directions n) : data s x.val ∈ R.Ω := by
    have hh := data_tendsto (f:=u) (g:=s) (x:=x.val) (fun j => (hlim j).tendsto_at x.prop)
    exact B.inside (B.compact.isClosed.mem_of_tendsto hh
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => B.data_mem t ht x))
  refine ⟨u,s,hu,Hg,fun w hw h₀ => Hg.unique hw R.domain R.smooth R.elliptic
    (hu.trans h₀.symm),hb,?_,monotone hsign Hg hu,fun _ => radial_integral Hg hdir,
    ⟨δ⁻¹,inv_pos.mpr hd,hi⟩,hlim,fun x => hs x.val x.prop,hk,?_,
    fun x => R.convex _ (hk x),?_⟩
  · intro t ht x
    exact (Hg.derivative x t ht).congr_deriv (R.equation _ (data_mem Hg ht.le x))
  · intro x
    exact isClosed_Icc.mem_of_tendsto (hp x.val)
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => hb t ht x)
  intro x
  have hg := data_tendsto (f:=u) (g:=s) (x:=x.val) (fun j => (hlim j).tendsto_at x.prop)
  have hm : ∀ᶠ t in atTop, data (u t) x.val ∈ R.Ω :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ ht => data_mem Hg ht x
  apply (m.law.zero _ _).mp
  exact stationary (hi x).1
    ((R.continuous_residual _ (hk x)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg,hm⟩))

/-- The compactness and derivative estimates used for continuation are
consequences of curvature control and the duality identities. -/
theorem continuation {P : Type} [TopologicalSpace P] [CompactSpace P]
    (A : R.Barriers a b) (D : R.Duality a b P) (h : R.Pinched a b)
    (hsign : R.Preserved a b) :
    ∃ u s, R.LongTime a b u s := by
  exact continuation_of_estimates A (estimates A D h) hsign

/-- When the radial operator is itself concave only the expression for
the second jet in terms of the moving frame and curvatures is needed. -/
structure Primal (R : RadialEquation F m) (a b : ℝ) (P : Type) [TopologicalSpace P] where
  concave : Concave R.G R.Ω
  jet : P × (Fin n → ℝ) → Point n
  continuous : ContinuousOn jet (univ ×ˢ gammaPlus n)
  inside : MapsTo jet (univ ×ˢ gammaPlus n) R.Ω
  coordinates : ∀ T : ℝ, 0 < T → ∀ u, R.Finite a b T u →
    (∀ t ∈ Icc 0 T, ∀ x : Directions n, u t x.val ∈ Icc a b) →
    ∀ t ∈ Ico 0 T, ∀ x : Directions n,
      ∃ p, jet (p,R.curvature u t x) = data (u t) x.val

theorem continuation_concave {P : Type} [TopologicalSpace P] [CompactSpace P]
    (A : R.Barriers a b) (D : R.Primal a b P) (h : R.Pinched a b)
    (hsign : R.Preserved a b) :
    ∃ u s, R.LongTime a b u s := by
  obtain ⟨l,L,hl,_,hp⟩ := h
  let K : Set (P × (Fin n → ℝ)) := univ ×ˢ Icc (fun _ => l) (fun _ => L)
  have hk : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hsub : K ⊆ univ ×ˢ gammaPlus n := fun _ h => ⟨trivial,fun i => hl.trans_le (h.2.1 i)⟩
  have hK := hk.image_of_continuousOn (D.continuous.mono hsub)
  have hKΩ : D.jet '' K ⊆ R.Ω := (D.inside.mono_left hsub).image_subset
  refine continuation_of_estimates A ?_ hsign
  refine estimates_of_compact R.domain R.smooth (fun _ => contDiffAt_const)
    A.initial R.elliptic D.concave hK hKΩ ?_
  intro T hT u hu H
  have hv : R.Finite a b T u := ⟨hu,H⟩
  refine data_endpoint hT H hK fun t ht x => ?_
  obtain ⟨p,he⟩ := D.coordinates T hT u hv (fun _ h => annulus A hv h) t ht x
  exact ⟨(p,R.curvature u t x),⟨trivial,fun i => (hp T hT u hv t ht x i).1,
    fun i => (hp T hT u hv t ht x i).2⟩,he⟩

end RadialEquation

end ParabolicCurvature.Analysis
