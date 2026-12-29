import ParabolicCurvature.EvolutionPower
import ParabolicCurvature.Euclidean
import ParabolicCurvature.NormalBounds

/-! # The uniform spatial Hessian inequality in Euclidean space -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

variable {n : ℕ} {a b C ε : ℝ} {P : PrescribedData n}

def phi (P : PrescribedData n) (p : Args (Ambient n)) :=
  -P (p.1,p.2.1,angle p.2.2)

def rangeSet (n : ℕ) (a b : ℝ) : Set (Args (Ambient n)) :=
  Icc a b ×ˢ ({x | ‖x‖ ∈ Icc a b} ×ˢ Metric.sphere 0 1)

theorem compact_spatial_annulus (n : ℕ) (a b : ℝ) :
    IsCompact {x : Ambient n | ‖x‖ ∈ Icc a b} :=
    (isCompact_closedBall (0 : Ambient n) b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]; exact hx.2)

theorem compact_rangeSet (n : ℕ) (a b : ℝ) : IsCompact (rangeSet n a b) :=
  isCompact_Icc.prod ((compact_spatial_annulus n a b).prod (isCompact_sphere _ _))

theorem phi_eq {s : ℝ} {x : Ambient n} (u : Directions n) :
    phi P (s,x,u.val) = -P (s,x,u.val) := by
  simp only [phi,angle,unit_norm,inv_one,one_smul]

theorem phi_neg (h : EuclideanData P a b) {p : Args (Ambient n)} (hp : p ∈ rangeSet n a b) :
    phi P p < 0 := by
  let u : Directions n := ⟨p.2.2,hp.2.2⟩
  rw [show p = (p.1,p.2.1,u.val) by rfl,phi_eq]
  exact neg_neg_of_pos (h.positive _ (h.inner.trans_le hp.1.1) _ hp.2.1 u)

theorem phi_smooth (h : EuclideanData P a b) {p : Args (Ambient n)} (hp : p ∈ rangeSet n a b) :
    ContDiffAt ℝ ∞ (phi P) p := by
  let u : Directions n := ⟨p.2.2,hp.2.2⟩
  have hv : p.2.2 ≠ 0 := norm_ne_zero_iff.mp
    (by change ‖u.val‖ ≠ 0; rw [unit_norm]; norm_num)
  have hs : ContDiffAt ℝ ∞ P (p.1,p.2.1,angle p.2.2) :=
    h.smooth _ (h.inner.trans_le hp.1.1) _ hp.2.1 ⟨_,angle_unit hv⟩
  exact (hs.comp (f:=fun y => (y.1,y.2.1,angle y.2.2)) p
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk
      ((angle_smooth hv).comp p (contDiffAt_snd.comp p contDiffAt_snd))))).neg

theorem phi_xx_neg (h : EuclideanData P a b) {p : Args (Ambient n)} (hp : p ∈ rangeSet n a b)
    {v : Ambient n} (hv : v ≠ 0) :
    fderiv ℝ (fderiv ℝ (phi P)) p (0,v,0) (0,v,0) < 0 := by
  let u : Directions n := ⟨p.2.2,hp.2.2⟩
  have he : (fun y : ℝ => phi P (p + y • (0,v,0))) =
      fun y => -P (p.1,p.2.1 + y • v,u.val) := by
    funext y
    rw [show p + y • (0,v,0) = (p.1,p.2.1+y • v,u.val) by ext <;> simp [u],phi_eq]
  have hh (g : ℝ → ℝ) : deriv (-g) = -deriv g := by funext t; exact deriv.neg
  rw [← second_line_zero _ (phi_smooth h hp),he]
  change deriv (deriv (-(fun y : ℝ => P (p.1,p.2.1 + y • v,u.val)))) 0 < 0
  rw [hh,deriv.neg]
  exact neg_neg_of_pos (h.hessian _ (h.inner.trans_le hp.1.1) _ hp.2.1 u v hv)

private theorem uniform_negative {X : Type} [TopologicalSpace X] {K : Set X} {g : X → ℝ}
    (hc : IsCompact K) (hg : ContinuousOn g K) (h : ∀ x ∈ K, g x < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, g x ≤ -ε := by
  rcases K.eq_empty_or_nonempty with he | he
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn he hg
  exact ⟨-g x,neg_pos.mpr (h x hx),fun y hy => by rw [neg_neg]; exact hm hy⟩

theorem uniform_strict (h : EuclideanData P a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ rangeSet n a b, ∀ v ∈ Metric.sphere (0 : Ambient n) 1,
      fderiv ℝ (fderiv ℝ (phi P)) p (0,v,0) (0,v,0) ≤ -ε := by
  let g (z : Args (Ambient n) × Ambient n) :=
    fderiv ℝ (fderiv ℝ (phi P)) z.1 (0,z.2,0) (0,z.2,0)
  have hc := (compact_rangeSet n a b).prod (isCompact_sphere (0 : Ambient n) 1)
  have hd : ContinuousOn g (rangeSet n a b ×ˢ Metric.sphere (0 : Ambient n) 1) := by
    intro z hz
    have hu := phi_smooth h hz.1
    have ht := ((hu.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
    have hv : ContinuousAt (fun y : Args (Ambient n) × Ambient n => ((0,y.2,0) : Args (Ambient n))) z := by
      fun_prop
    exact (((ht.comp continuousAt_fst).clm_apply hv).clm_apply hv).continuousWithinAt
  have hh (z) (hz : z ∈ rangeSet n a b ×ˢ Metric.sphere (0 : Ambient n) 1) : g z < 0 :=
    phi_xx_neg h hz.1 (by
      have hv := hz.2
      rw [Metric.mem_sphere,dist_zero_right] at hv
      exact norm_ne_zero_iff.mp (by rw [hv]; norm_num))
  obtain ⟨ε,he,hm⟩ := uniform_negative hc hd hh
  exact ⟨ε,he,fun p hp v hv => hm (p,v) ⟨hp,hv⟩⟩

/-- Lemma 5.1(ii) on the support interval, spatial annulus and sphere
of normals. The reciprocal is bounded separately by continuity. -/
theorem euclidean_datum_bounds {f g : Args (Ambient n) → ℝ}
    (hs : ∀ p ∈ rangeSet n a b, ContDiffAt ℝ ∞ f p)
    (hg : ContinuousOn g (rangeSet n a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ rangeSet n a b, |f p| ≤ C ∧
      g p ≤ C ∧ ‖fderiv ℝ f p‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C := by
  have hd := lemma_5_1_ii (l:=a) (L:=b) (compact_spatial_annulus n a b)
    (isCompact_sphere (0 : Ambient n) 1) hs
  obtain ⟨C₀,h₀,H₀⟩ := hd 0
  obtain ⟨C₁,_,H₁⟩ := hd 1
  obtain ⟨C₂,_,H₂⟩ := hd 2
  obtain ⟨B,hB⟩ := (compact_rangeSet n a b).bddAbove_image hg
  refine ⟨max (max C₀ B) (max C₁ C₂),lt_max_of_lt_left (lt_max_of_lt_left h₀),fun p hp => ?_⟩
  have ht := H₀ _ hp.1 _ hp.2.1 _ hp.2.2
  have hu := H₁ _ hp.1 _ hp.2.1 _ hp.2.2
  have hv := H₂ _ hp.1 _ hp.2.1 _ hp.2.2
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at ht
  rw [norm_iteratedFDeriv_one] at hu
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hv
  exact ⟨le_max_of_le_left (le_max_of_le_left ht),
    le_max_of_le_left (le_max_of_le_right (hB ⟨p,hp,rfl⟩)),
    le_max_of_le_right (le_max_of_le_left hu),le_max_of_le_right (le_max_of_le_right hv)⟩

theorem phi_bounds (h : EuclideanData P a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ rangeSet n a b, |phi P p| ≤ C ∧
      (-phi P p)⁻¹ ≤ C ∧ ‖fderiv ℝ (phi P) p‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (phi P)) p‖ ≤ C := by
  refine euclidean_datum_bounds (g:=fun p => (-phi P p)⁻¹) (fun _ hp => phi_smooth h hp) ?_
  intro p hp
  exact ((phi_smooth h hp).continuousAt.neg.inv₀
    (neg_pos.mpr (phi_neg h hp)).ne').continuousWithinAt

end ParabolicCurvature.Evolution
