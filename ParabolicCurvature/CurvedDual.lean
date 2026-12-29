import ParabolicCurvature.CurvedRadial

/-! # Dual regularity on curved space forms

The input from the dual parametrization consists of coordinate identities.
They express both second jets through the frame, position and principal
curvatures. For higher orders one differentiates the change of coordinates
and recovers derivatives of the radial function from derivatives on the
dual side. We use the concave interior estimate on the dual equation.
No derivative bounds occur in the coordinate hypotheses. -/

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


namespace RadialEquation

variable {m : CurvedLaw} {R : RadialEquation F m} {P : Type} [TopologicalSpace P]

/-- At each time strictly before the endpoint of a finite motion. -/
def Pinched (R : RadialEquation F m) (a b : ℝ) : Prop :=
  ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ T : ℝ, 0 < T → ∀ u, R.Finite a b T u →
    ∀ t ∈ Ico 0 T, ∀ x : Directions n, ∀ i, R.curvature u t x i ∈ Icc l L

abbrev Derivatives (n : ℕ) := ∀ j : ℕ, (Ambient n) [×j]→L[ℝ] ℝ

def derivatives (v : Ambient n → ℝ) (x : Ambient n) : Derivatives n :=
  fun j => iteratedFDeriv ℝ j v x

/-- The parameter space P records the geometric data other than principal
curvatures, including the radial variable, direction and moving frame.
It ranges over a compact space by the annulus and angle constraints.
The maps below are evaluated before the terminal time, so no extension
of the duality construction to a singular slice is required. -/
structure Duality (R : RadialEquation F m) (a b : ℝ) (P : Type) [TopologicalSpace P] where
  domain : Set (Point n)
  speed : Point n → ℝ
  openDomain : IsOpen domain
  smooth : ContDiffOn ℝ ∞ speed domain
  elliptic : Parabolic speed domain
  concave : Concave speed domain
  primal : P × (Fin n → ℝ) → Point n
  dual : P × (Fin n → ℝ) → Point n
  contPrimal : ContinuousOn primal (univ ×ˢ gammaPlus n)
  contDual : ContinuousOn dual (univ ×ˢ gammaPlus n)
  primalMem : MapsTo primal (univ ×ˢ gammaPlus n) R.Ω
  dualMem : MapsTo dual (univ ×ˢ gammaPlus n) domain
  U : Set (Ambient n)
  openU : IsOpen U
  contains : sphere (0 : Ambient n) 1 ⊆ U
  avoids : U ⊆ offZero n
  recover : ∀ j : ℕ, (P × (Fin n → ℝ)) × Derivatives n → (Ambient n) [×j]→L[ℝ] ℝ
  continuous : ∀ j, ContinuousOn (recover j) ((univ ×ˢ gammaPlus n) ×ˢ univ)
  coordinates : ∀ T : ℝ, 0 < T → ∀ u, R.Finite a b T u →
    (∀ t ∈ Icc 0 T, ∀ x : Directions n, u t x.val ∈ Icc a b) →
    ∃ w, Flow speed domain (Icc 0 T) w ∧
      (∀ t ∈ Ico 0 T, ∀ x : Directions n,
        ∃ p, primal (p,R.curvature u t x) = data (u t) x.val) ∧
      (∀ t ∈ Ico 0 T, ∀ y : Directions n,
        ∃ p x, dual (p,R.curvature u t x) = data (w t) y.val) ∧
      ∀ t ∈ Ico 0 T, ∀ z ∈ U, ∃ p x, ∃ y : Directions n, ∀ j,
        iteratedFDeriv ℝ j (u t) z = recover j ((p,R.curvature u t x),derivatives (w t) y.val)

theorem data_endpoint {G : Point n → ℝ} {Ω K : Set (Point n)} (hT : 0 < T)
    (H : Flow G Ω (Icc 0 T) u) (hk : IsCompact K)
    (h : ∀ t ∈ Ico 0 T, ∀ x : Directions n, data (u t) x.val ∈ K) :
    ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K := by
  intro t ht x
  have hc : ContinuousOn (fun t => data (u t) x.val) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact H.dataContinuous.comp (continuous_id.prodMk (continuous_const (y:=x)))
  have hh := hc.preimage_isClosed_of_isClosed isClosed_Icc hk.isClosed
  have hi : Ico 0 T ⊆ Icc 0 T ∩ (fun t => data (u t) x.val) ⁻¹' K :=
    fun r hr => ⟨Ico_subset_Icc_self hr,h r hr x⟩
  have he := closure_minimal hi hh
  rw [closure_Ico hT.ne] at he
  exact (he ht).2

variable [CompactSpace P]

theorem estimates (A : R.Barriers a b) (D : R.Duality a b P) (h : R.Pinched a b) :
    Nonempty (Estimates R.G R.Ω (fun _ => m.initial a b)) := by
  obtain ⟨l,L,hl,_,hp⟩ := h
  let K : Set (P × (Fin n → ℝ)) := univ ×ˢ Icc (fun _ => l) (fun _ => L)
  have hk : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hsub : K ⊆ univ ×ˢ gammaPlus n := fun _ h => ⟨trivial,fun i => hl.trans_le (h.2.1 i)⟩
  have hK := hk.image_of_continuousOn (D.contPrimal.mono hsub)
  have hJ := hk.image_of_continuousOn (D.contDual.mono hsub)
  have hKΩ : D.primal '' K ⊆ R.Ω := (D.primalMem.mono_left hsub).image_subset
  have hJΩ : D.dual '' K ⊆ D.domain := (D.dualMem.mono_left hsub).image_subset
  have hw (T : ℝ) (hT : 0 < T) (u : ℝ → Ambient n → ℝ) (H : R.Finite a b T u) := D.coordinates T hT u H
    (fun _ ht => annulus A H ht)
  have hm (T : ℝ) (hT : 0 < T) (u : ℝ → Ambient n → ℝ) (H : R.Finite a b T u) (t : ℝ) (ht : t ∈ Ico 0 T)
      (x : Directions n) (p : P) : (p,R.curvature u t x) ∈ K :=
    ⟨trivial,fun i => (hp T hT u H t ht x i).1,fun i => (hp T hT u H t ht x i).2⟩
  have hsph : sphere (0 : Ambient n) 1 ⊆ offZero n := fun x hx => offZero_dir ⟨x,hx⟩
  obtain ⟨V,hV,hSV,hVO⟩ := exists_compact_between (isCompact_sphere _ _) (offZero_open n) hsph
  obtain ⟨U,hU,hSU,hUV⟩ := exists_compact_between (isCompact_sphere _ _) D.openU D.contains
  obtain ⟨r,hr,v,hv,H₀⟩ := start R.domain R.smooth (s:=fun _ => m.initial a b)
    (fun _ => contDiffAt_const) A.initial (fun x => R.elliptic _ (A.initial x))
  have hr' : min r 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min hr one_pos,min_le_right _ _⟩
  choose C hC using EK.earlier R.domain R.smooth R.elliptic H₀ hU (hUV.trans D.avoids)
  choose E hE using EK.later D.openDomain D.smooth D.elliptic D.concave hJ hJΩ
    hV hVO (isCompact_sphere _ _) hSV hr'
  let B : Set (Derivatives n) := {y | ∀ j, y j ∈ closedBall 0 (E j)}
  have hB : IsCompact B := isCompact_pi_infinite (s:=fun j => closedBall (0 : (Ambient n) [×j]→L[ℝ] ℝ) (E j))
    (fun j => isCompact_closedBall _ _)
  have hkb : K ×ˢ B ⊆ (univ ×ˢ gammaPlus n) ×ˢ univ := prod_mono hsub (subset_univ _)
  choose Q hQ using fun j => (hk.prod hB).exists_bound_of_continuousOn
    ((D.continuous j).mono hkb)
  refine ⟨⟨D.primal '' K,hK,hKΩ,?_,interior U,isOpen_interior,hSU,
    interior_subset.trans (hUV.trans D.avoids),fun j => max (C j) (Q j),?_⟩⟩
  · intro T hT u hu H
    obtain ⟨w,_,hpr,_⟩ := hw T hT u ⟨hu,H⟩
    refine data_endpoint hT H hK fun t ht x => ?_
    obtain ⟨p,he⟩ := hpr t ht x
    exact ⟨_,hm T hT u ⟨hu,H⟩ t ht x p,he⟩
  intro T hT u hu H j t ht z hz
  have hz' := interior_subset hz
  refine EK.up_to_end H hT (D.avoids (hUV hz')) j ?_ t ht
  intro τ hτ
  rcases le_or_gt τ r with he|he
  · exact (hC j T u H (hu.trans hv.symm) τ (Ico_subset_Icc_self hτ) he z hz').trans
      (le_max_left _ _)
  obtain ⟨w,H',_,hd,hrec⟩ := hw T hT u ⟨hu,H⟩
  have hm' : ∀ t ∈ Icc 0 T, ∀ y : Directions n, data (w t) y.val ∈ D.dual '' K := by
    refine data_endpoint hT H' hJ fun r h' y => ?_
    obtain ⟨p,x,hp⟩ := hd r h' y
    exact ⟨_,hm T hT u ⟨hu,H⟩ r h' x p,hp⟩
  obtain ⟨p,x,y,hy⟩ := hrec τ hτ z (hUV hz')
  have hy' : derivatives (w τ) y.val ∈ B := by
    intro k
    change iteratedFDeriv ℝ k (w τ) y.val ∈ closedBall 0 (E k)
    rw [mem_closedBall,dist_zero_right]
    exact hE k T w H' hm' τ ⟨(min_le_left _ _).trans he.le,hτ.2⟩ y.val y.prop
  rw [hy j]
  exact (hQ j ((p,R.curvature u τ x),derivatives (w τ) y.val) ⟨hm T hT u ⟨hu,H⟩ τ hτ x p,hy'⟩).trans (le_max_right _ _)

end RadialEquation

end ParabolicCurvature.Analysis
