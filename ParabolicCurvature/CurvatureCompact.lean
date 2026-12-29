import ParabolicCurvature.StructureMonotone

/-! # Uniform ellipticity on compact subsets of the positive cone -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ} {c C : ℝ}

theorem compact_positive_weights {K : Set (Fin n → ℝ)}
    {w : (Fin n → ℝ) → Fin n → ℝ} (hK : IsCompact K)
    (hw : ∀ κ ∈ K, ∀ i, 0 < w κ i)
    (hr : ∀ κ ∈ K, ∀ i, ContinuousAt (fun x ↦ w x i) κ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ κ ∈ K, ∀ i, w κ i ∈ Set.Icc a b := by
  let L := K ×ˢ (Set.univ : Set (Fin n))
  let W (p : (Fin n → ℝ) × Fin n) := w p.1 p.2
  have hc : IsCompact L := hK.prod isCompact_univ
  have hd : ContinuousOn W L := by
    intro p hp
    have hu : ∀ᶠ q : (Fin n → ℝ) × Fin n in 𝓝 p, q.2 = p.2 :=
      continuous_snd.continuousAt.eventually (show ∀ᶠ i in 𝓝 p.2, i = p.2 by simp)
    have hv := (hr p.1 hp.1 p.2).comp (x:=p) continuous_fst.continuousAt
    apply ContinuousAt.continuousWithinAt
    apply hv.congr
    filter_upwards [hu] with q hq
    simp [W,hq]
  by_cases he : L.Nonempty
  · obtain ⟨p,hp,ha⟩ := hc.exists_isMinOn he hd
    obtain ⟨q,hq,hb⟩ := hc.exists_isMaxOn he hd
    exact ⟨W p,W q,hw p.1 hp.1 p.2,hw q.1 hq.1 q.2,fun κ hκ i ↦
      ⟨ha (show (κ,i) ∈ L from ⟨hκ,trivial⟩),hb (show (κ,i) ∈ L from ⟨hκ,trivial⟩)⟩⟩
  exact ⟨1,1,one_pos,one_pos,fun κ hκ i ↦ (he ⟨(κ,i),hκ,trivial⟩).elim⟩

theorem Assumption31i.uniform_elliptic (h : Assumption31i F) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hΓ : K ⊆ gammaPlus n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ κ ∈ K, ∀ i, partialCurvature F κ i ∈ Set.Icc a b :=
  compact_positive_weights hK (fun κ hκ ↦ h.elliptic κ (hΓ hκ)) fun κ hκ i ↦
    ((h.smooth κ (hΓ hκ)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem Assumption31i.uniform_inverse_elliptic (h : Assumption31i F) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hΓ : K ⊆ gammaPlus n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ κ ∈ K, ∀ i,
      partialCurvature (inverseCurvature F) κ i ∈ Set.Icc a b :=
  compact_positive_weights hK (fun _ hκ ↦ h.inverse_elliptic (hΓ hκ)) fun _ hκ _ ↦
    ((h.inverse_smooth (hΓ hκ)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem Assumption31i.uniform_parabolic (h : Assumption31i F) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hΓ : K ⊆ gammaPlus n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ κ ∈ K, ∀ i,
      partialCurvature F κ i / F κ ^ 2 ∈ Set.Icc a b :=
  compact_positive_weights hK (fun κ hκ i ↦ div_pos (h.elliptic κ (hΓ hκ) i)
    (pow_pos (h.positive κ (hΓ hκ)) 2)) fun κ hκ i ↦
      (((h.smooth κ (hΓ hκ)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).div
        ((h.smooth κ (hΓ hκ)).continuousAt.pow 2) (pow_pos (h.positive κ (hΓ hκ)) 2).ne'

end ParabolicCurvature
