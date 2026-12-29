import ParabolicCurvature.CurvedLimit
import TauCeti.Analysis.ODE.ExistUnique

/-! # Uniqueness of the angular trajectories and the normal embeddings -/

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

namespace Polar

open InnerProductSpace

variable {m : CurvedLaw} {I : Set ℝ} {w : ℝ → Ambient n → ℝ}
    {R : RadialEquation F m} {x : Directions n} {v : ℝ}


open TauCeti

namespace Motion

variable {Z : Geometry n m a b} {v : ℝ → Ambient n → ℝ} {J : Set ℝ}

theorem trajectory (P : Motion Z R I u) (hT : 0 < T) (hi : Icc 0 T ⊆ I)
    (H : Path Z R (Icc 0 T) u w) (ht : t ∈ Icc 0 T) (y : Directions n) :
    HasDerivAt (fun r => P.M r y.val) (Z.angular w t (P.η t y).val) t := by
  let z := P.η t y
  let d := dt P.M t y.val
  have hw : HasDerivAt (fun r => P.M r y.val) d t :=
    has_dt ((P.smooth_labels t (hi ht) y).differentiableAt (by simp))
  have hz : P.M t y.val = z.val := (P.labels t (hi ht)).value y
  have hu := uniqueDiffOn_Icc hT t ht
  have htang : ⟪z.val,d⟫ = 0 := by
    have hc : HasDerivWithinAt (fun r => ‖P.M r y.val‖^2) 0 (Icc 0 T) t := by
      have hh (r) (hr : r ∈ Icc 0 T) : ‖P.M r y.val‖^2 = (1:ℝ) := by
        rw [(P.labels r (hi hr)).value,norm_eq_of_mem_sphere,one_pow]
      exact (hasDerivWithinAt_const _ _ (1:ℝ)).congr hh (hh t ht)
    have h := (hw.norm_sq.hasDerivWithinAt.derivWithin hu).symm.trans (hc.derivWithin hu)
    rw [hz] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  let X := fun r => Z.graph (w r)
  have hg : DifferentiableAt ℝ X.uncurry (t,z.val) :=
    ((Z.smooth _ (H.regular ht z).height z).comp
      (f:=fun a : ℝ × Ambient n => (w.uncurry a,a.2)) (t,z.val)
      ((H.smooth t ht z).prodMk contDiffAt_snd)).differentiableAt (by simp)
  have derive {γ : ℝ → Ambient n} {l : Ambient n} (he : γ t = z.val)
      (hd : HasDerivAt γ l t) :
      HasDerivAt (fun r => X r (γ r)) (dt X t z.val + dx X t z.val l) t := by
    have hf : HasFDerivAt X.uncurry (fderiv ℝ X.uncurry (t,z.val)) (t,γ t) := by
      rw [he]; exact hg.hasFDerivAt
    apply (hf.comp_hasDerivAt (f:=fun r => (r,γ r)) t ((hasDerivAt_id' t).prodMk hd)).congr_deriv
    rw [has_dx hg,dt,← map_add]
    simp
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) : P.X r y.val = X r (P.M r y.val) := by
    unfold X
    rw [(P.geometry _ (hi hr)).position,(P.labels r (hi hr)).value,H.agrees hr]
  have h₁ := (((derive (γ:=fun r => P.M r y.val) hz hw).hasDerivWithinAt.congr hv
    (hv t ht)).derivWithin hu).symm.trans ((P.velocity t (hi ht) y).hasDerivWithinAt.derivWithin hu)
  let V := Z.angular w t z.val
  let γ := fun r => z.val + (r-t) • V
  have he : γ t = z.val := by simp [γ]
  have hd : HasDerivAt γ V t := by
    simpa [γ] using ((((hasDerivAt_id' t).sub_const t).smul_const V).const_add z.val)
  have h₂ := (derive he hd).unique (H.along ht he hd)
  rw [(P.geometry _ (hi ht)).normal,← H.agrees ht] at h₁
  rw [← H.agrees ht] at h₂
  apply hw.congr_deriv
  exact (H.regular ht z).injective (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr htang)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (H.tangent.tangent t z.val))
    (add_left_cancel (h₁.trans h₂.symm))

theorem equal_on (P : Motion Z R I u) (Q : Motion Z R J v)
    (A : Flow R.G R.Ω (Icc 0 T) u) (hT : 0 < T) (hi : Icc 0 T ⊆ I) (hj : Icc 0 T ⊆ J)
    (hz : Z.Tilt R) (hr : ∀ t ∈ Icc 0 T, ∀ x : Directions n, u t x.val ∈ Icc a b)
    (huv : EqOn u v (Icc 0 T)) :
    EqOn P.η Q.η (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ y : Directions n,
      P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val := by
  obtain ⟨w,hw,he⟩ := A.extension hT R.domain R.smooth
  have H : Path Z R (Icc 0 T) u w := ⟨hw,he,hr,
    fun t hs x => (A.eqn t hs x).1,hz,A.extension_speed hT he hw⟩
  have H' : Path Z R (Icc 0 T) v w := by
    refine ⟨hw,he.trans huv,fun t ht => ?_,fun t ht => ?_,hz,fun t ht => ?_⟩
    · rw [← huv ht]; exact hr t ht
    · rw [← huv ht]; exact H.admissible t ht
    · rw [← huv ht]; exact H.speed t ht
  obtain ⟨C⟩ := cutoff_exists H.tangent.tangent H.tangent.smooth 0
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hm (y : Directions n) : EqOn (fun t => P.M t y.val) (fun t => Q.M t y.val) (Icc 0 T) := by
    refine isPreconnected_Icc.ode_eqOn (V:=C.V.uncurry)
      (fun _ _ => ⟨C.K,univ,univ_mem,fun τ =>
        (lipschitzWith_of_lipschitzWith_timeDependentSuspension C.V C.lip τ).lipschitzOnWith⟩)
      h₀ ?_ ?_ ?_
    · simp only [(P.labels _ (hi h₀)).value,(Q.labels _ (hj h₀)).value,P.initial,Q.initial]
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      apply (P.trajectory hT hi H ht y).congr_deriv
      rw [(P.labels _ (hi ht)).value]
      exact (C.agrees _ ht _).eq_of_nhds.symm
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    apply (Q.trajectory hT hj H' ht y).congr_deriv
    rw [(Q.labels _ (hj ht)).value]
    exact (C.agrees _ ht _).eq_of_nhds.symm
  have hν : EqOn P.η Q.η (Icc 0 T) := by
    intro t ht
    funext y
    exact Subtype.ext (((P.labels t (hi ht)).value y).symm.trans
      ((hm y ht).trans ((Q.labels t (hj ht)).value y)))
  refine ⟨hν,fun t ht y => ?_⟩
  rw [(P.geometry _ (hi ht)).position,(Q.geometry _ (hj ht)).position,
    (P.geometry _ (hi ht)).normal,(Q.geometry _ (hj ht)).normal,hν ht,huv ht]
  exact ⟨rfl,rfl⟩

theorem unique (P : Motion Z R (Ici 0) u) (Q : Motion Z R (Ici 0) v)
    (H : R.LongTime a b u s) (A : Global R.G R.Ω v)
    (h₀ : v 0 = fun _ => m.initial a b) (hz : Z.Tilt R) :
    ∀ t ∈ Ici 0, P.η t = Q.η t ∧ ∀ y : Directions n,
      P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val := by
  intro t ht
  have hT : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  have ht' : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  obtain ⟨he,hp⟩ := equal_on P Q (H.global _ hT) hT Icc_subset_Ici_self Icc_subset_Ici_self hz
    (fun t hr => H.height t hr.1) ((H.unique v A h₀).mono Icc_subset_Ici_self)
  exact ⟨he ht',hp _ ht'⟩

end Motion

end Polar

end ParabolicCurvature.Analysis
