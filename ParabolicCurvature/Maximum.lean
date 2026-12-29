import ParabolicCurvature.EvolutionOperator
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The maximum principle in a principal frame -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Evolution.Curvature

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {c : Chart n U V}

/-- A maximum relative to the past time ray and all the principal lines. -/
structure PastMax (c : Chart n U V) (g : U → ℝ) : Prop where
  time : ∀ᶠ t : ℝ in 𝓝[>] 0, g (c.z + t • (-c.t)) ≤ g c.z
  space : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, g (c.z + t • c.e i) ≤ g c.z

private theorem past_slope {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a 0)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ g 0) : a ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,hm] with t ht ht'
  simp only [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr ht')

/-- A one-dimensional second derivative test, using the mean value theorem. -/
private theorem test {g d : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (d t) t)
    (hdd : HasDerivAt d a 0) : d 0 = 0 ∧ a ≤ 0 := by
  have hd₀ := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨hd₀,?_⟩
  by_contra! h
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt g (d t) t ∧ 0 < d t ∧ g t ≤ g 0 := by
    have hm' : ∀ᶠ t in 𝓝 (0:ℝ), g t ≤ g 0 := hm
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hdd.tendsto_slope_zero_right.eventually_const_lt h,
      hm'.filter_mono nhdsWithin_le_nhds] with t ht ht' hdt hm₁
    simp only [zero_add, hd₀, sub_zero, smul_eq_mul] at hdt
    exact ⟨ht,pos_of_mul_pos_right hdt (inv_nonneg.mpr (le_of_lt ht')),hm₁⟩
  obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hg
  have hcont : ContinuousOn g (Icc 0 r) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hI ⟨hlt, ht.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g d hr hcont
    (fun _ ht => (hI (Ioo_subset_Ioc_self ht)).1)
  have hc := (hI (Ioo_subset_Ioc_self hx)).2.1
  rw [he] at hc
  exact hc.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hI ⟨hr,le_rfl⟩).2.2) (sub_nonneg.mpr hr.le))

private theorem line_deriv {g : U → ℝ} {x v : U} {t : ℝ}
    (hg : DifferentiableAt ℝ g (x + t • v)) :
    HasDerivAt (fun r : ℝ => g (x + r • v)) (D v g (x + t • v)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id' t).smul_const v).const_add x
    |>.congr_deriv (by simp))

private theorem line_cont (x v : U) : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
  have h : Continuous (fun r : ℝ => x + r • v) := by fun_prop
  simpa only [zero_smul,add_zero] using h.tendsto 0

private theorem line0 {g : U → ℝ} {x : U} (v : U) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun r : ℝ => g (x + r • v)) (D v g x) 0 := by
  simpa only [zero_smul,add_zero] using
    (line_deriv (g:=g) (x:=x) (v:=v) (t:=0) (by simpa using hg))

theorem maximum (f : Curvature c) {g : U → ℝ} (hp : 0 ≤ f.prime)
    (hw : ∀ i, 0 ≤ f.w i) (hg : ContDiffAt ℝ ∞ g c.z) (hm : PastMax c g) :
    0 ≤ f.L g ∧ ∀ i, D (c.e i) g c.z = 0 := by
  have ht := past_slope (line0 (-c.t) (diff hg)) (by simpa using hm.time)
  simp only [D,map_neg,neg_nonpos] at ht
  have hx (i : Fin n) : D (c.e i) g c.z = 0 ∧ D (c.e i) (D (c.e i) g) c.z ≤ 0 := by
    let d := fun r : ℝ => D (c.e i) g (c.z + r • c.e i)
    have h₁ : IsLocalMax (fun r : ℝ => g (c.z + r • c.e i)) 0 := by
      change ∀ᶠ r : ℝ in 𝓝 0, g (c.z + r • c.e i) ≤ g (c.z + (0:ℝ) • c.e i)
      simpa using hm.space i
    have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun r => g (c.z + r • c.e i)) (d t) t := by
      filter_upwards [(line_cont c.z (c.e i)).eventually (nearby hg)] with t h
      exact line_deriv h
    simpa [d] using test h₁ h₂ (line0 _ (diff (regD hg (c.e i))))
  refine ⟨sub_nonneg.mpr (le_trans ?_ ht),fun i => (hx i).1⟩
  exact mul_nonpos_of_nonneg_of_nonpos hp (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i) (hx i).2)


private theorem first_sub {g h : U → ℝ} {a : U} (v : U) (C δ : ℝ)
    (hg : DifferentiableAt ℝ g a) (hh : DifferentiableAt ℝ h a) :
    D v (fun y => g y - C * (h y - δ)) a = D v g a - C * D v h a := by
  have hd := hh.fun_sub (differentiableAt_const δ)
  rw [D_sub _ hg ((differentiableAt_const _).fun_mul hd),
    D_mul _ (differentiableAt_const _) hd, D_const, zero_mul, add_zero,
    D_sub _ hh (differentiableAt_const _), D_const, sub_zero]

theorem L_sub_const (f : Curvature c) {g h : U → ℝ}
    (hg : ContDiffAt ℝ ∞ g c.z) (hh : ContDiffAt ℝ ∞ h c.z) (C δ : ℝ) :
    f.L (fun y => g y - C * (h y - δ)) = f.L g - C * f.L h := by
  have hd (v : U) : D v (D v (fun y => g y - C * (h y - δ))) c.z =
      D v (D v g) c.z - C * D v (D v h) c.z := by
    have he : D v (fun y => g y - C * (h y - δ)) =ᶠ[𝓝 c.z]
        fun y => D v g y - C * D v h y := by
      filter_upwards [nearby hg,nearby hh] with y h₁ h₂
      exact first_sub v C δ h₁ h₂
    rw [D_congr v he]
    simpa only [sub_zero] using first_sub v C 0 (diff (regD hg v)) (diff (regD hh v))
  simp only [L,hd,first_sub _ _ _ (diff hg) (diff hh)]
  simp only [mul_sub, mul_left_comm (f.w _) C, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  ring

theorem weighted_maximum (f : Curvature c) {g h : U → ℝ} {δ : ℝ}
    (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i) (hg : ContDiffAt ℝ ∞ g c.z)
    (hh : ContDiffAt ℝ ∞ h c.z) (hd : δ < h c.z)
    (hm : PastMax c (fun y => g y / (h y - δ))) :
    (g c.z / (h c.z - δ)) * f.L h ≤ f.L g ∧
    ∀ i, D (c.e i) g c.z = (g c.z / (h c.z - δ)) * D (c.e i) h c.z := by
  let C := g c.z / (h c.z - δ)
  let u := fun y => g y - C * (h y - δ)
  have hc : u c.z = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (sub_pos.mpr hd).ne').symm
  have h₀ (y : U) (hy : δ < h y) (hb : g y / (h y - δ) ≤ C) : u y ≤ u c.z := by
    rw [hc]
    exact sub_nonpos.mpr ((div_le_iff₀ (sub_pos.mpr hy)).mp hb)
  have h₁ : ∀ᶠ y in 𝓝 c.z, δ < h y := hh.continuousAt.eventually (lt_mem_nhds hd)
  have h₂ : PastMax c u := by
    constructor
    · filter_upwards [hm.time,((line_cont c.z (-c.t)).eventually h₁).filter_mono
        nhdsWithin_le_nhds] with t ht ht'
      exact h₀ _ ht' ht
    · intro i
      filter_upwards [hm.space i,(line_cont c.z (c.e i)).eventually h₁] with t ht ht'
      exact h₀ _ ht' ht
  have hu : ContDiffAt ℝ ∞ u c.z := hg.sub (contDiffAt_const.mul (hh.sub contDiffAt_const))
  obtain ⟨hl,hi⟩ := f.maximum hp hw hu h₂
  unfold u at hl hi
  rw [f.L_sub_const hg hh] at hl
  refine ⟨sub_nonneg.mp hl,fun i => ?_⟩
  have he := hi i
  rw [first_sub _ _ _ (diff hg) (diff hh)] at he
  exact sub_eq_zero.mp he

end Evolution.Curvature
end ParabolicCurvature
