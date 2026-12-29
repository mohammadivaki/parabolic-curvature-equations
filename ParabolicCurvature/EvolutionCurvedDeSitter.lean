import ParabolicCurvature.EvolutionCurvedDeSitterBounds

/-! # The estimates of Theorem 3.2 starting from the outer slice -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

open Real

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {φ : SphericalDatum n}

private theorem slice_positive (h : 0 < b) : 0 < tanh b := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr h) (cosh_pos _)

namespace Slab

variable {S : Slab M U (Ambient (n+1)) F}

variable {f : DeSitterDatum n}

theorem DeSitterReciprocal.initial
    (h : S.DeSitterReciprocal a b (DeSitterMotion.prescribed f))
    (h₁ : Assumption31i F) (hp : DeSitterData F f a b)
    (hi : S.StartsOuter b) (x : M) (hx : x ∈ S.initial) :
    S.support x = cosh b ∧ 0 ≤ S.speedValue x := by
  obtain ⟨⟨u,hu,hv⟩,hκ⟩ := hi x hx
  have hs := h.support_slice (u:=u) hu hv
  refine ⟨hs,?_⟩
  rw [speedValue,velocity,Curvature.speed,Function.comp_apply,h.outer,S.value,funext hκ]
  change 0 ≤ S.g x - _
  rw [h.value,args,show (S.radial x).s (S.chart x).z = cosh b from hs,hu,hv,
    DeSitterMotion.prescribed_eq _ (HyperbolicMotion.normal_unit b u)
      (HyperbolicMotion.point_unit b u),sub_nonneg,neg_le_neg_iff]
  exact inv_anti₀ (h₁.positive _ (fun _ => slice_positive (hp.inner.trans hp.order))) (hp.upper u)

theorem round_estimate_3_2_deSitter (h₁ : Assumption31i F) (h₄ : Assumption31iv F)
    (hp : DeSitterData F f a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient (n+1)) F),
      T.DeSitterReciprocal a b (DeSitterMotion.prescribed f) → Timed T → T.StartsOuter b →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L := by
  have hd := DeSitterMotion.data hp
  obtain ⟨ε,hε,he⟩ := hd.uniform_strict
  obtain ⟨C,hC,hb⟩ := hd.uniform
  let E := max C (max (cosh b) (n*C))
  have hE : C ≤ E := le_max_left _ _
  let B : ℝ := n * (tanh b)⁻¹
  have hk := slice_positive (hp.inner.trans hp.order)
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hk.le)
  let Q := weightedLimit n B ε E (traceFloor h₁ h₄) (sinh a/2) (sinh b)
  have hδ := half_pos (sinh_pos_iff.mpr hp.inner)
  have hq : 0 < Q :=
    weightedLimit_pos _ _ _ _ _ hδ (sinh_pos_iff.mpr (hp.inner.trans hp.order))
  obtain ⟨L,hL,hup⟩ := (h₄.inverse_properties h₁).upper_curvature h₁
    (inv_pos.mpr hq) (one_pos.trans_le hC)
  refine ⟨_,L,inv_pos.mpr hq,hL,?_⟩
  intro W D _ _ _ _ T h ht hi
  obtain ⟨had,hrad,hF⟩ := h.estimates ht h₁ hd hp.inner
    (fun x hx => (h.initial h₁ hp hi x hx).1.le)
    (fun x hx => (h.initial h₁ hp hi x hx).2) he hb E hE
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have h₀ : ∀ x ∈ T.initial, T.B x ≤ B := by
    intro x hx
    simp [B,T.B_eq,(hi x hx).2]
  have hl := T.lemma_5_2_deSitter h₁ h₄ h.K h.lorentzian hε (hC.trans hE) hB hδ
    had hrad h₀
  exact fun x i => ⟨hl x i,hup _ (hl x) (hF x) i⟩

end Slab

variable {f : DeSitterDatum n}

/-- On each closed subinterval of strict convexity the motion admits
principal graph coordinates. -/
def DeSitterCharts (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (F : (Fin n → ℝ) → ℝ) (f : DeSitterDatum n) (a b t : ℝ) (κ : ℝ → M → Fin n → ℝ) : Prop :=
  ∃ S : Slab (Icc (0:ℝ) t × M) D (Ambient (n+1)) F,
    S.DeSitterReciprocal a b (DeSitterMotion.prescribed f) ∧ Nonempty (Slab.Timed S) ∧
    S.StartsOuter b ∧ ∀ z, S.κ z = κ z.1 z.2

theorem deSitter_strict (h₁ : Assumption31i F) (h₄ : Assumption31iv F)
    (hp : DeSitterData F f a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (R : ℝ) (κ : ℝ → W → Fin n → ℝ),
      ContinuousOn (fun z : ℝ × W × Fin n => κ z.1 z.2.1 z.2.2) (Icc 0 R ×ˢ univ) →
      (∀ x i, κ 0 x i = tanh b) →
      (∀ t ∈ Icc 0 R, (∀ s ∈ Icc 0 t, ∀ x, κ s x ∈ gammaPlus n) →
        DeSitterCharts D F f a b t κ) →
      ∀ t ∈ Icc 0 R, ∀ x i, ℓ ≤ κ t x i ∧ κ t x i ≤ L := by
  obtain ⟨l,L,hl,hL,hest⟩ := Slab.round_estimate_3_2_deSitter h₁ h₄ hp
  refine ⟨l,L,hl,hL,?_⟩
  intro W D _ _ _ _ R κ hc h₀ h
  have he (t) (ht : t ∈ Icc 0 R) (hu : ∀ s ∈ Icc 0 t, ∀ x, κ s x ∈ gammaPlus n)
      (x i) : l ≤ κ t x i ∧ κ t x i ≤ L := by
    obtain ⟨S,hS,⟨hs⟩,hi,hκ⟩ := h t ht hu
    have hv := hest S hS hs hi (⟨t,ht.1,le_rfl⟩,x) i
    rwa [hκ] at hv
  have hm := strict_preserved (κ:=fun s z => κ s z.1 z.2) hl hc
    (fun z => by rw [h₀]; exact slice_positive (hp.inner.trans hp.order))
    (fun t ht hu z => (he t ht (fun s hs x i => hu s hs (x,i)) z.1 z.2).1)
  exact fun t ht => he t ht fun s hs x i => hl.trans_le
    (hm _ ⟨hs.1,hs.2.trans ht.2⟩ (x,i))



end ParabolicCurvature.Evolution
