import ParabolicCurvature.PolarRecoveryContact

/-! # All-order recovery of the original radial graph from its polar support -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

namespace Recovery

open LabelFlow Continuation Space
open Short (Endomorphism projection)

variable {ℓ L : ℝ} {w d χ : ℝ → ℝ} {J : Set ℝ}
    {u : Ambient n → ℝ} {t : JetParameters m w n a b ℓ L} {κ : Fin n → ℝ}

open RadialEquation DualSupport

abbrev Parameters (m : CurvedLaw) (w : ℝ → ℝ) (n : ℕ) (a b ℓ L : ℝ) :=
  JetParameters m w n a b ℓ L × Icc (1/2:ℝ) 2

def band (n : ℕ) : Set (Ambient n) := {z | ‖z‖ ∈ Ioo (1/2:ℝ) 2}

theorem band_open (n : ℕ) : IsOpen (band n) := isOpen_Ioo.preimage continuous_norm

theorem band_contains (n : ℕ) : sphere (0:Ambient n) 1 ⊆ band n := by
  intro z hz
  change ‖z‖ ∈ Ioo (1/2:ℝ) 2
  rw [mem_sphere_zero_iff_norm.mp hz]
  norm_num

theorem band_avoids (n : ℕ) : band n ⊆ offZero n := by
  intro z hz
  exact norm_pos_iff.mp ((show (0:ℝ) < 1 / 2 by norm_num).trans hz.1)

set_option maxRecDepth 3500 in
theorem recover_at (W : Projective m w d J) (hi : Icc a b ⊆ J) (hℓ : 0 < ℓ)
    (hχ : ∀ r ∈ Icc a b, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (j : ℕ) :
    ∃ R : (Parameters m w n a b ℓ L × (Fin n → ℝ)) × Derivatives n →
        (Ambient n) [×j]→L[ℝ] ℝ,
      ContinuousOn R ((univ ×ˢ gammaPlus n) ×ˢ univ) ∧
      ∀ u : Ambient n → ℝ, (∀ v, u v = u (directionOf v).val) →
      ContDiffOn ℝ ∞ u (offZero n) →
      (∀ x : Directions n, u x.val ∈ Icc a b) → Strict (ratio w d ∘ u) →
      ∀ x : Directions n, ∀ t : JetParameters m w n a b ℓ L, ∀ κ : Fin n → ℝ,
        κ ∈ gammaPlus n → JetParameters.primal d (t,κ) = data u x.val →
      ∀ r : Icc (1/2:ℝ) 2, iteratedFDeriv ℝ j u (r.val • x.val) =
        R (((t,r),κ),derivatives (dual (ratio w d ∘ u)) (ray (ratio w d ∘ u) x).val) := by
  let P := Parameters m w n a b ℓ L × (Fin n → ℝ)
  let A : Set P := univ ×ˢ gammaPlus n
  let q : P → Jet (Ambient n) := fun p => contact d p.1.1
  let r : P → ℝ := fun p => p.1.2.val
  let M : P → Endomorphism n := fun p => push d (p.1.1,p.2)
  have hc : ContinuousOn q A :=
    ((contact_continuous W.toWarping hi).comp (continuous_fst.comp continuous_fst)).continuousOn
  have hr : ContinuousOn r A :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).continuousOn
  have hm : ContinuousOn M A := ((push_continuous (n:=n) (m:=m) (L:=L) W.toWarping hi hℓ).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
  have hy (p : P) (_ : p ∈ A) : (q p).1 ≠ 0 :=
    norm_ne_zero_iff.mp ((p.1.1.dualDirection_unit W.toWarping hi).trans_ne one_ne_zero)
  have hs (p : P) (_ : p ∈ A) : position (q p) ≠ 0 := by
    rw [show q p = contact d p.1.1 from rfl,contact_position W.toWarping hi]
    exact smul_ne_zero (inv_pos.mpr (p.1.1.supportHeight_pos W.toWarping hi)).ne'
      (offZero_dir p.1.1.direction)
  have hd (p : P) (_ : p ∈ A) : ContDiffAt ℝ ∞ χ (‖position (q p)‖⁻¹) := by
    rw [show q p = contact d p.1.1 from rfl,contact_norm W.toWarping hi]
    exact (hχ _ p.1.1.height_mem).2
  have hr' (c : Icc (1/2:ℝ) 2) : 0 < c.val :=
    (show (0:ℝ) < 1 / 2 by norm_num).trans_le c.prop.1
  obtain ⟨R,hR,he⟩ := recover hc hy hs hd hr (fun p _ => (hr' p.1.2).ne') hm j
  refine ⟨R,hR,?_⟩
  intro u hu hdu hI H x t κ hκ ht c
  have hsu : Newton.Smooth u :=
    fun x => hdu.contDiffAt ((offZero_open n).mem_nhds (offZero_dir x))
  have hrx := hi (hI x)
  let p : P := ((t,c),κ)
  have hx : t.direction.val = x.val := congrArg (fun z : Point n => z.1.1) ht
  have he' : r p • direction (q p) = c.val • x.val := by
    change c.val • direction (contact d t) = _
    rw [contact_direction W.toWarping hi,hx]
  rw [← he']
  apply he p ⟨mem_univ _,hκ⟩ u _ _ (contact_data W hsu H hrx ht) (H.dual_smooth _)
  · rw [he']
    exact hdu.contDiffAt ((offZero_open n).mem_nhds (smul_ne_zero (hr' c).ne' (offZero_dir x)))
  · exact dual_composition H hu (hr' c) (fun x => (hχ _ (hI x)).1) _
  intro v
  have hM : M p = fderiv ℝ (DualSupport.angular (ratio w d ∘ u)) x.val :=
    push_data W hℓ hsu H hrx ht
  rw [hM]
  exact inverse_derivative H x v

theorem recover_jets (W : Projective m w d J) (hi : Icc a b ⊆ J) (hℓ : 0 < ℓ)
    (hχ : ∀ r ∈ Icc a b, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r)) :
    ∃ R : ∀ j : ℕ, (Parameters m w n a b ℓ L × (Fin n → ℝ)) × Derivatives n →
        (Ambient n) [×j]→L[ℝ] ℝ,
      (∀ j, ContinuousOn (R j) ((univ ×ˢ gammaPlus n) ×ˢ univ)) ∧
      ∀ u : Ambient n → ℝ, (∀ v, u v = u (directionOf v).val) →
      ContDiffOn ℝ ∞ u (offZero n) →
      (∀ x : Directions n, u x.val ∈ Icc a b) → Strict (ratio w d ∘ u) →
      (∀ x : Directions n, data u x.val ∈ admissible m w d J n) →
      (∀ x : Directions n, tilt m w (data u x.val) ∈ Icc ℓ L) →
      ∀ z ∈ band n, ∃ p, ∃ x y : Directions n, ∀ j,
        iteratedFDeriv ℝ j u z = R j ((p,eigen (shape m w d (data u x.val))),
          derivatives (dual (ratio w d ∘ u)) y.val) := by
  choose R hR he using recover_at (n:=n) (L:=L) W hi hℓ hχ
  refine ⟨R,hR,?_⟩
  intro u hu hdu hI H hz hv z h
  have hs : Newton.Smooth u :=
    fun x => hdu.contDiffAt ((offZero_open n).mem_nhds (offZero_dir x))
  let x := directionOf z
  let c : Icc (1/2:ℝ) 2 := ⟨‖z‖,Ioo_subset_Icc_self h⟩
  obtain ⟨t,_,_,_,_,_,ht⟩ := data_parameters W.toWarping hs (hI x) (hz x) (hv x)
  refine ⟨(t,c),x,ray (ratio w d ∘ u) x,fun j => ?_⟩
  have hh := he j u hu hdu hI H x t _ (eigen_frame (hz x).2).1 ht c
  rw [show c.val • x.val = z from norm_smul_directionOf z] at hh
  exact hh

end Recovery

end ParabolicCurvature.Analysis.Polar
