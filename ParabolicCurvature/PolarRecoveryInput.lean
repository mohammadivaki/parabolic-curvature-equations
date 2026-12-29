import ParabolicCurvature.PolarRecoverySeries

/-! # Differentiating a change of variables depending on a first jet -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar.Recovery

open OrderedFinpartition

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Type} [TopologicalSpace P] {S : Set P}

abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ℝ × (E →L[ℝ] ℝ)

abbrev Series (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ j : ℕ, E [×j]→L[ℝ] ℝ

def input (s : E → ℝ) (y : E) : Jet E :=
  (y,s y,fderiv ℝ s y)

def inputSeries (y : E) (D : Series E) : FormalMultilinearSeries ℝ E (Jet E) :=
  fun j => (iteratedFDeriv ℝ j id y).prod
    ((D j).prod (continuousMultilinearCurryRightEquiv' ℝ j E ℝ (D (j+1))))

theorem input_smooth {s : E → ℝ} {y : E} (hs : ContDiffAt ℝ ∞ s y) :
    ContDiffAt ℝ ∞ (input s) y :=
  contDiffAt_id.prodMk (hs.prodMk (hs.fderiv_right (m:=∞) (by simp)))

theorem input_series {s : E → ℝ} {y : E} (hs : ContDiffAt ℝ ∞ s y) :
    inputSeries y (ftaylorSeries ℝ s y) = ftaylorSeries ℝ (input s) y := by
  funext j
  have hd := hs.fderiv_right (m:=∞) (by simp)
  have hi : ContDiffAt ℝ ∞ (id : E → E) y := contDiffAt_id
  change _ = iteratedFDeriv ℝ j (fun y => (id y,s y,fderiv ℝ s y)) y
  rw [iteratedFDeriv_prodMk hi (hs.prodMk hd) (by simp),
    iteratedFDeriv_prodMk hs hd (by simp)]
  simp only [inputSeries,ftaylorSeries,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem prod_continuous {j : ℕ} {u : P → E [×j]→L[ℝ] F} {v : P → E [×j]→L[ℝ] G}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun p => (u p).prod (v p)) S :=
  (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).continuous.comp_continuousOn
    (hu.prodMk hv)

theorem input_continuous {y : P → E} {D : P → Series E}
    (hy : ContinuousOn y S) (hD : ContinuousOn D S) (j : ℕ) :
    ContinuousOn (fun p => inputSeries (y p) (D p) j) S := by
  have hi : Continuous (iteratedFDeriv ℝ j (id : E → E)) :=
    (contDiff_id (𝕜:=ℝ) (n:=∞)).continuous_iteratedFDeriv (by simp)
  exact prod_continuous (hi.comp_continuousOn hy)
    (prod_continuous (continuousOn_pi.mp hD j)
      ((continuousMultilinearCurryRightEquiv' ℝ j E ℝ).continuous.comp_continuousOn
        (continuousOn_pi.mp hD (j+1))))

def transformed (q : Jet E) (D : Series E) (X : Jet E → F) : FormalMultilinearSeries ℝ E F :=
  (ftaylorSeries ℝ X q).taylorComp (inputSeries q.1 D)

theorem transformed_series {s : E → ℝ} {y : E} {X : Jet E → F}
    (hs : ContDiffAt ℝ ∞ s y) (hX : ContDiffAt ℝ ∞ X (input s y)) :
    transformed (input s y) (ftaylorSeries ℝ s y) X = ftaylorSeries ℝ (X ∘ input s) y := by
  change (ftaylorSeries ℝ X (input s y)).taylorComp
    (inputSeries y (ftaylorSeries ℝ s y)) = _
  rw [input_series hs]
  funext j
  exact (iteratedFDeriv_comp hX (input_smooth hs) (i:=j) (by simp)).symm

theorem transformed_continuous {q : P → Jet E} {D : P → Series E} {X : Jet E → F}
    (hq : ContinuousOn q S) (hD : ContinuousOn D S)
    (hX : ∀ p ∈ S, ContDiffAt ℝ ∞ X (q p)) (j : ℕ) :
    ContinuousOn (fun p => transformed (q p) (D p) X j) S := by
  refine taylor_continuous (q:=fun p => ftaylorSeries ℝ X (q p))
    (p:=fun p => inputSeries (q p).1 (D p)) ?_ (input_continuous hq.fst hD) j
  intro i p hp
  exact ((hX p hp).continuousAt_iteratedFDeriv (k:=i) (by simp)).comp_continuousWithinAt
    (hq p hp)

/-- The factor r transfers the estimate from a unit direction to the
ambient annulus used for the parabolic estimates. -/
theorem recover_input {q : P → Jet E} {D : P → Series E} {X : Jet E → E} {T : Jet E → ℝ}
    {r : P → ℝ} {J : P → E →L[ℝ] E}
    (hq : ContinuousOn q S) (hD : ContinuousOn D S)
    (hX : ∀ p ∈ S, ContDiffAt ℝ ∞ X (q p)) (hT : ∀ p ∈ S, ContDiffAt ℝ ∞ T (q p))
    (hr : ContinuousOn r S) (hr' : ∀ p ∈ S, r p ≠ 0) (hJ : ContinuousOn J S)
    (j : ℕ) :
    ∃ R : P → E [×j]→L[ℝ] ℝ, ContinuousOn R S ∧
      ∀ p ∈ S, ∀ u s : E → ℝ, ∀ y : E, q p = input s y → D p = ftaylorSeries ℝ s y →
        ContDiffAt ℝ ∞ s y → ContDiffAt ℝ ∞ u (r p • X (q p)) →
        (u ∘ (r p • (X ∘ input s))) =ᶠ[𝓝 y] T ∘ input s →
        (∀ v, fderiv ℝ (X ∘ input s) y (J p v) = v) →
        iteratedFDeriv ℝ j u (r p • X (q p)) = R p := by
  let A (p : P) : FormalMultilinearSeries ℝ E E :=
    fun k => r p • transformed (q p) (D p) X k
  let B (p : P) := transformed (q p) (D p) T
  have ha (k) : ContinuousOn (fun p => A p k) S :=
    hr.smul (transformed_continuous hq hD hX k)
  have hb (k) : ContinuousOn (fun p => B p k) S :=
    transformed_continuous hq hD hT k
  obtain ⟨R,hR,he⟩ := recover_series (X:=A) (T:=B) (J:=fun p => (r p)⁻¹ • J p)
    ha hb ((hr.inv₀ hr').smul hJ) j
  refine ⟨R,hR,?_⟩
  intro p hp u s y hy hd hs hu hcomp hinv
  have hx : ContDiffAt ℝ ∞ X (input s y) := hy ▸ hX p hp
  have ht : ContDiffAt ℝ ∞ T (input s y) := hy ▸ hT p hp
  have hc := hx.comp y (input_smooth hs)
  have ha' : A p = ftaylorSeries ℝ (r p • (X ∘ input s)) y := by
    funext k
    simp only [A,hy,hd,transformed_series hs hx,ftaylorSeries]
    exact (iteratedFDeriv_const_smul_apply (hc.of_le (by simp))).symm
  have hb' : B p = ftaylorSeries ℝ (T ∘ input s) y := by
    rw [show B p = transformed (q p) (D p) T from rfl,hy,hd]
    exact transformed_series hs ht
  rw [hy] at hu ⊢
  let W := r p • (X ∘ input s)
  have hw : ContDiffAt ℝ ∞ W y := contDiffAt_const.smul hc
  change ContDiffAt ℝ ∞ u (W y) at hu
  symm
  apply he p (ftaylorSeries ℝ u (W y))
  · rw [ha',hb']
    funext k
    exact (iteratedFDeriv_comp hu hw (i:=k) (by simp)).symm.trans
      ((hcomp.iteratedFDeriv ℝ k).eq_of_nhds)
  intro v
  change (r p • transformed (q p) (D p) X 1) _ = v
  rw [hy,hd,transformed_series hs hx]
  simp only [ftaylorSeries,smul_apply,iteratedFDeriv_one_apply,
    map_smul,hinv,smul_inv_smul₀ (hr' p hp)]

end ParabolicCurvature.Analysis.Polar.Recovery
