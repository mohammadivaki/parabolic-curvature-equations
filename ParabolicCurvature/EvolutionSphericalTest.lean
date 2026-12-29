import ParabolicCurvature.EvolutionContinuation
import ChristoffelMinkowski.RadiusLimit

/-! # The two intrinsic Hessian conditions in Theorem 3.13 -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

variable {n : ℕ} {a b C ε : ℝ} {P : PrescribedData n}

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {F : (Fin n → ℝ) → ℝ}

open ChristoffelMinkowski
variable {ψ : Ambient n → ℝ} {q c : ℝ}

/-- The radius on a great circle is the spherical Hessian plus the function. -/
def SphericalTest (ψ : Ambient n → ℝ) (q c : ℝ) : Prop :=
  ∀ u v : Directions n, ∀ ho : ⟪u.val,v.val⟫ = 0, ∃ d : ℝ,
    0 < d + (c-1) * ψ u.val ^ (1/q) ∧
    Homotopy.HasRadius u v ho (fun x => ψ x.val ^ (1/q)) d

def angular (ψ : Ambient n → ℝ) (u : Ambient n) := ψ (angle u)

theorem angular_val (ψ : Ambient n → ℝ) (u : Directions n) : angular ψ u.val = ψ u.val := by
  simp [angular,angle]

theorem angular_smooth (hψ : PositiveSmooth ψ) (u : Directions n) :
    ContDiffAt ℝ ∞ (angular ψ) u.val := by
  have he : angle u.val = u.val := by simp [angle]
  have hs : ContDiffAt ℝ ∞ ψ (angle u.val) := by rw [he]; exact hψ.smooth u
  exact hs.comp _ (angle_smooth (norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)))

def normalPower (ψ : Ambient n → ℝ) (q : ℝ) (u : Ambient n) := angular ψ u ^ (1/q)

theorem normalPower_val (ψ : Ambient n → ℝ) (q : ℝ) (u : Directions n) :
    normalPower ψ q u.val = ψ u.val ^ (1/q) := by rw [normalPower,angular_val]

theorem normalPower_pos (hψ : PositiveSmooth ψ) (q : ℝ) (u : Directions n) :
    0 < normalPower ψ q u.val :=
  (normalPower_val ψ q u).symm ▸ Real.rpow_pos_of_pos (hψ.positive u) _

theorem normalPower_smooth (hψ : PositiveSmooth ψ) (q : ℝ) (u : Directions n) :
    ContDiffAt ℝ ∞ (normalPower ψ q) u.val :=
  (angular_smooth hψ u).rpow_const_of_ne (by rw [angular_val]; exact (hψ.positive u).ne')

def normalTest (ψ : Ambient n → ℝ) (q c : ℝ) (p : Directions n × Directions n) :=
  c + fderiv ℝ (fderiv ℝ (normalPower ψ q)) p.1.val p.2.val p.2.val / normalPower ψ q p.1.val

theorem normalTest_pos (hψ : PositiveSmooth ψ) (h : SphericalTest ψ q c)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) : 0 < normalTest ψ q c (u,v) := by
  obtain ⟨d,hd,hh⟩ := h u v ho
  have he := normalPower_smooth hψ q u
  have hv := WeakLimit.hasRadius_ambient u v ho he
  simp only [normalPower_val] at hv
  have hd' := Spherical.radius_unique hh hv
  have hz : fderiv ℝ (normalPower ψ q) u.val u.val = 0 := by
    have hu := (hasDerivAt_id' (1:ℝ)).smul_const u.val
    rw [one_smul] at hu
    have ht := (diff he).hasFDerivAt.comp_hasDerivAt_of_eq 1 hu (one_smul _ _).symm
    apply ht.unique ((hasDerivAt_const _ (normalPower ψ q u.val)).congr_of_eventuallyEq _)
    filter_upwards [eventually_gt_nhds one_pos] with t hp
    simp only [Function.comp_apply,normalPower,angular,angle_smul u hp]
    simp [angle]
  rw [hd',WeakLimit.radius,hz,← normalPower_val] at hd
  have hp := normalPower_pos hψ q u
  unfold normalTest
  dsimp only
  field_simp
  linarith

set_option maxHeartbeats 600000 in
theorem uniform_spherical_test (hψ : PositiveSmooth ψ) (h : SphericalTest ψ q c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 →
      ε ≤ normalTest ψ q c (u,v) := by
  let K := {p : Directions n × Directions n | ⟪p.1.val,p.2.val⟫ = 0}
  have hh : Continuous (fun p : Directions n × Directions n => ⟪p.1.val,p.2.val⟫) := by
    fun_prop
  have hk : IsCompact K := (isClosed_eq hh continuous_const).isCompact
  have hc : Continuous (normalTest ψ q c) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hu : ContinuousAt (fun z : Directions n × Directions n => z.1.val) p :=
      continuousAt_subtypeVal.comp continuousAt_fst
    have hv : ContinuousAt (fun z : Directions n × Directions n => z.2.val) p :=
      continuousAt_subtypeVal.comp continuousAt_snd
    have he := normalPower_smooth hψ q p.1
    have hD := ((he.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
    exact continuousAt_const.add ((((hD.comp (f:=fun z : Directions n × Directions n => z.1.val) hu).clm_apply hv).clm_apply hv).div
      (he.continuousAt.comp (f:=fun z : Directions n × Directions n => z.1.val) hu) (normalPower_pos hψ q p.1).ne')
  rcases K.eq_empty_or_nonempty with he | he
  · exact ⟨1,one_pos,fun u v hv => (Set.notMem_empty (x:=(u,v)) (he ▸ (show (u,v) ∈ K from hv))).elim⟩
  obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn he hc.continuousOn
  exact ⟨_,normalTest_pos hψ h p.1 p.2 hp,fun u v hv => hm (show (u,v) ∈ K from hv)⟩

end ParabolicCurvature.Evolution
