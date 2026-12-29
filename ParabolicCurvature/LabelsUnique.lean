module

public import ParabolicCurvature.Labels
import TauCeti.Analysis.ODE.ExistUnique

/-! # Uniqueness of the moving normals and of the normal parametrization -/

@[expose] public section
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

open TauCeti

namespace NormalMotion

variable {v : ℝ → Ambient n → ℝ} {J : Set ℝ}

theorem trajectory (P : NormalMotion F I u) (hT : 0 < T) (hi : Icc 0 T ⊆ I)
    (H : SupportPath (Icc 0 T) s) (he : EqOn s u (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, ∀ y : Directions n, dt s t y.val = F (data (u t) y.val))
    (ht : t ∈ Icc 0 T) (y : Directions n) :
    HasDerivAt (fun r => P.M r y.val) (field s t (P.ν t y).val) t := by
  let z := P.ν t y
  let w := dt P.M t y.val
  have hw : HasDerivAt (fun r => P.M r y.val) w t :=
    has_dt ((P.smooth_labels t (hi ht) y).differentiableAt (by simp))
  have hz : P.M t y.val = z.val := (P.labels t (hi ht)).value y
  have hu := uniqueDiffOn_Icc hT t ht
  have htang : ⟪z.val,w⟫ = 0 := by
    have hc : HasDerivWithinAt (fun r => ‖P.M r y.val‖^2) 0 (Icc 0 T) t := by
      have hh (r) (hr : r ∈ Icc 0 T) : ‖P.M r y.val‖^2 = (1:ℝ) := by
        rw [(P.labels r (hi hr)).value,norm_eq_of_mem_sphere,one_pow]
      exact (hasDerivWithinAt_const _ _ (1:ℝ)).congr hh (hh t ht)
    have h := (hw.norm_sq.hasDerivWithinAt.derivWithin hu).symm.trans (hc.derivWithin hu)
    rw [hz] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hg := (H.smooth_G ht z).differentiableAt (by simp)
  have hf : HasFDerivAt (G s).uncurry (fderiv ℝ (G s).uncurry (t,z.val)) (t,P.M t y.val) := by
    rw [hz]
    exact hg.hasFDerivAt
  have hh : HasDerivAt (fun r => G s r (P.M r y.val))
      (dt (G s) t z.val + dx (G s) t z.val w) t := by
    apply (hf.comp_hasDerivAt (f:=fun r => (r,P.M r y.val)) t
      ((hasDerivAt_id' t).prodMk hw)).congr_deriv
    rw [has_dx hg,dt,← map_add]
    simp
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) : P.X r y.val = G s r (P.M r y.val) := by
    rw [P.position r (hi hr),(P.labels r (hi hr)).value,G,G,he hr]
  have h := ((hh.hasDerivWithinAt.congr hv (hv t ht)).derivWithin hu).symm.trans
    ((P.velocity t (hi ht) y).hasDerivWithinAt.derivWithin hu)
  have hc := H.cancel ht z
  rw [hd t ht] at hc
  have hdx : dx (G s) t z.val w = dx (G s) t z.val (field s t z.val) :=
    add_left_cancel (h.trans hc.symm)
  have he' : L s t z.val w = L s t z.val (field s t z.val) := by
    simp only [L_apply,Newton.project,htang,field_tangent,zero_smul,sub_zero,add_zero,hdx]
  apply hw.congr_deriv
  have hinv := H.L_invertible ht z
  exact (hinv.inverse_apply_self w).symm.trans
    ((congrArg (L s t z.val).inverse he').trans (hinv.inverse_apply_self _))

theorem equal_on (P : NormalMotion F I u) (Q : NormalMotion F J v)
    (A : Flow F Ω (Icc 0 T) u) (hT : 0 < T) (hi : Icc 0 T ⊆ I) (hj : Icc 0 T ⊆ J)
    (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ F Ω)
    (hc : ∀ t ∈ Icc 0 T, ∃ B : WeakLimit.Support (Ambient n) n, B.s = u t ∧ B.Strict)
    (huv : EqOn u v (Icc 0 T)) :
    EqOn P.ν Q.ν (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ y : Directions n, P.X t y.val = Q.X t y.val := by
  obtain ⟨s,hs,he⟩ := A.extension hT ho hg
  have H : SupportPath (Icc 0 T) s := ⟨hs,fun {t} ht => by rw [he ht]; exact hc t ht⟩
  have hd := A.extension_speed hT he hs
  have hd' (t) (ht : t ∈ Icc 0 T) (y : Directions n) :
      dt s t y.val = F (data (v t) y.val) := by rw [← huv ht,hd t ht]
  obtain ⟨C⟩ := cutoff_exists (field_tangent s) (fun _ ht => H.field_smooth ht) 0
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hm (y : Directions n) : EqOn (fun t => P.M t y.val) (fun t => Q.M t y.val) (Icc 0 T) := by
    refine isPreconnected_Icc.ode_eqOn (V:=C.V.uncurry)
      (fun _ _ => ⟨C.K,univ,univ_mem,fun τ =>
        (lipschitzWith_of_lipschitzWith_timeDependentSuspension C.V C.lip τ).lipschitzOnWith⟩)
      h₀ ?_ ?_ ?_
    · simp only [(P.labels _ (hi h₀)).value,(Q.labels _ (hj h₀)).value,P.start,Q.start]
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      apply (P.trajectory hT hi H he hd ht y).congr_deriv
      rw [(P.labels _ (hi ht)).value]
      exact (C.agrees _ ht _).eq_of_nhds.symm
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    apply (Q.trajectory hT hj H (he.trans huv) hd' ht y).congr_deriv
    rw [(Q.labels _ (hj ht)).value]
    exact (C.agrees _ ht _).eq_of_nhds.symm
  have hν : EqOn P.ν Q.ν (Icc 0 T) := by
    intro t ht
    funext y
    exact Subtype.ext (((P.labels t (hi ht)).value y).symm.trans
      ((hm y ht).trans ((Q.labels t (hj ht)).value y)))
  refine ⟨hν,fun t ht y => ?_⟩
  rw [P.position _ (hi ht),Q.position _ (hj ht),hν ht,G,G,huv ht]

theorem unique (P : NormalMotion F (Ici 0) u) (Q : NormalMotion F (Ici 0) v)
    (A : Global F Ω u) (B : Global F Ω v) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ F Ω)
    (hp : Parabolic F Ω) (h₀ : u 0 = v 0)
    (hc : ∀ t ∈ Ici 0, ∃ B : WeakLimit.Support (Ambient n) n, B.s = u t ∧ B.Strict) :
    ∀ t ∈ Ici 0, P.ν t = Q.ν t ∧ ∀ y : Directions n, P.X t y.val = Q.X t y.val := by
  intro t ht
  have hT : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  obtain ⟨hν,hX⟩ := P.equal_on Q (A _ hT) hT Icc_subset_Ici_self Icc_subset_Ici_self
    ho hg (fun r hr => hc r hr.1) ((A.unique B ho hg hp h₀).mono Icc_subset_Ici_self)
  exact ⟨hν ⟨ht,(lt_add_one _).le⟩,hX t ⟨ht,(lt_add_one _).le⟩⟩

end NormalMotion

end ParabolicCurvature.Analysis
