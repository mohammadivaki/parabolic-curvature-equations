import ParabolicCurvature.EvolutionRound
import ParabolicCurvature.EvolutionGeodesic

/-! # Preservation of strict convexity up to the smooth existence time -/
noncomputable section

open Set Filter Topology

namespace ParabolicCurvature.Evolution

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {T ℓ : ℝ}

/-- The first time a principal curvature vanishes cannot be a time of
smooth existence. The compact parameter can include the principal index. -/
theorem strict_preserved {κ : ℝ → M → ℝ} (hℓ : 0 < ℓ)
    (hc : ContinuousOn κ.uncurry (Icc 0 T ×ˢ univ))
    (h₀ : ∀ x, 0 < κ 0 x)
    (hu : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ x, 0 < κ s x) → ∀ x, ℓ ≤ κ t x) :
    ∀ t ∈ Icc 0 T, ∀ x, ℓ ≤ κ t x := by
  let K := Icc 0 T ×ˢ (univ : Set M)
  let A := {z ∈ K | κ.uncurry z ≤ 0}
  have ha : IsClosed A :=
    (isClosed_Icc.prod isClosed_univ).isClosed_le hc continuousOn_const
  have hk : IsCompact A :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset ha (fun _ hx => hx.1)
  have he : ¬A.Nonempty := by
    intro hn
    obtain ⟨⟨t,x⟩,ht,hm⟩ := hk.exists_isMinOn hn continuous_fst.continuousOn
    have hs : t ∈ Icc 0 T := ht.1.1
    have hh : κ t x ≤ 0 := ht.2
    have hp : 0 < t := hs.1.lt_of_ne (by intro h; rw [← h] at hh; exact (h₀ x).not_ge hh)
    have hpos (s : ℝ) (hs : 0 ≤ s) (hst : s < t) (y : M) : 0 < κ s y := by
      by_contra! h
      have hy : (s,y) ∈ A := ⟨⟨⟨hs,hst.le.trans (show t ≤ T from ht.1.1.2)⟩,trivial⟩,h⟩
      exact hst.not_ge (hm hy)
    have hi : ∀ᶠ s in 𝓝[<] t, s ∈ Icc 0 T ∧ s < t := by
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hp).filter_mono
        nhdsWithin_le_nhds] with s hst h₁
      exact ⟨⟨h₁.le,(show s < t from hst).le.trans hs.2⟩,hst⟩
    have hv : Tendsto (fun s => (s,x)) (𝓝[<] t) (𝓝[K] (t,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.prodMk_nhds continuousAt_const).mono_left
        nhdsWithin_le_nhds,hi.mono fun _ h => ⟨h.1,trivial⟩⟩
    have hg : ℓ ≤ κ t x := by
      apply ge_of_tendsto ((hc (t,x) ht.1).tendsto.comp hv)
      filter_upwards [hi] with s h
      exact hu s h.1 (fun r hr => hpos r hr.1 (hr.2.trans_lt h.2)) x
    exact hℓ.not_ge (hg.trans hh)
  intro t ht
  apply hu t ht
  intro s hs x
  by_contra! h
  exact he ⟨(s,x),⟨⟨hs.1,hs.2.trans ht.2⟩,trivial⟩,h⟩

open ChristoffelMinkowski.Spherical

/-- A choice of the local charts on a strictly convex subinterval, with
the initial inner sphere and the specified principal values. -/
def AnnulusCharts (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} (F : (Fin n → ℝ) → ℝ) (P : PrescribedData n)
    (a b t : ℝ) (κ : ℝ → M → Fin n → ℝ) : Prop :=
  ∃ S : Slab (Icc (0:ℝ) t × M) U (Ambient n) F,
    S.Annulus P a b ∧ Nonempty (Slab.Timed S) ∧
    S.initial = {z | z.1.val = 0} ∧
    (∀ x ∈ S.initial, (S.chart x).X (S.chart x).z = a • (S.chart x).N (S.chart x).z) ∧
    ∀ z, S.κ z = κ z.1 z.2

/-- The uniform estimates persist until the end of every smooth time
interval. The charts are only assumed on strictly convex subintervals. -/
theorem annulus_strict {n : ℕ} {F : (Fin n → ℝ) → ℝ} {P : PrescribedData n} {a b : ℝ}
    (h₁ : Assumption31i F) (h₂ : Assumption31ii F) (hp : EuclideanData P a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (R : ℝ) (κ : ℝ → W → Fin n → ℝ),
      ContinuousOn (fun z : ℝ × W × Fin n => κ z.1 z.2.1 z.2.2) (Icc 0 R ×ˢ univ) →
      (∀ x i, κ 0 x i = a⁻¹) →
      (∀ t ∈ Icc 0 R, (∀ s ∈ Icc 0 t, ∀ x, κ s x ∈ gammaPlus n) →
        AnnulusCharts D F P a b t κ) →
      ∀ t ∈ Icc 0 R, ∀ x i, ℓ ≤ κ t x i ∧ κ t x i ≤ L := by
  obtain ⟨l,L,hl,hL,hest⟩ := Slab.annulus_estimate h₁ h₂ hp
  refine ⟨l,L,hl,hL,?_⟩
  intro W D _ _ _ _ R κ hc h₀ h
  have he (t) (ht : t ∈ Icc 0 R) (hu : ∀ s ∈ Icc 0 t, ∀ x, κ s x ∈ gammaPlus n)
      (x i) : l ≤ κ t x i ∧ κ t x i ≤ L := by
    obtain ⟨S,hS,⟨hs⟩,hi,hX,hκ⟩ := h t ht hu
    have hh (z) (hz : z ∈ S.initial) (j) : S.κ z j = a⁻¹ := by
      rw [hi] at hz
      rw [hκ,show z.1.val = 0 from hz,h₀]
    have hv := hest S hS hs hX hh (⟨t,ht.1,le_rfl⟩,x) i
    rwa [hκ] at hv
  have hm := strict_preserved (κ:=fun s z => κ s z.1 z.2) hl hc
    (fun z => by rw [h₀]; exact inv_pos.mpr hp.inner)
    (fun t ht hu z => (he t ht (fun s hs x i => hu s hs (x,i)) z.1 z.2).1)
  exact fun t ht => he t ht fun s hs x i => hl.trans_le
    (hm _ ⟨hs.1,hs.2.trans ht.2⟩ (x,i))

end ParabolicCurvature.Evolution
