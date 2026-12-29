import ParabolicCurvature.PolarProjective

/-! # Tilt bounds for a general projective warping function -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {w d : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}

/-- The conserved quantity in the Lorentzian case. -/
theorem Projective.ratio_constant (W : Projective m w d J) (hm : m.σ = -1)
    {r t : ℝ} (hr : r ∈ J) (ht : t ∈ J) :
    1 / w r ^ 2 + ratio w d r ^ 2 = 1 / w t ^ 2 + ratio w d t ^ 2 := by
  let G := fun r => 1 / w r ^ 2 + ratio w d r ^ 2
  have hd (x : ℝ) (hx : x ∈ J) : HasDerivAt G 0 x := by
    have hw := (W.pos _ hx).1
    have h₁ := (hasDerivAt_const x (1:ℝ)).div ((W.derivative x hx).pow 2)
      (pow_ne_zero _ hw.ne')
    have h₂ := (W.quotient x hx).pow 2
    convert h₁.add h₂ using 1
    norm_num [Pi.pow_apply,hm,ratio]
    field_simp
    ring
  exact W.isOpen.is_const_of_deriv_eq_zero (f:=G) W.interval.isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hr ht

theorem tilt_upper_riemannian {r v P R M C : ℝ} (hr : 0 < r) (hrC : r ≤ C)
    (hp : 0 ≤ P) (he : r^2*v^2 = r^2 + 1 * P)
    (hb : R^2 + P/r^4 ≤ M^2) :
    v^2 ≤ 1 + C^2 * M^2 := by
  have heq : v^2 = 1 + r^2 * (P/r^4) := by
    field_simp
    linarith
  rw [heq]
  exact add_le_add_right (mul_le_mul (pow_le_pow_left₀ hr.le hrC _)
    ((le_add_of_nonneg_left (sq_nonneg _)).trans hb) (by positivity) (sq_nonneg _)) _

theorem tilt_lower_lorentzian {r v P R M c D : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hD : 0 < D) (hcr : c ≤ r)
    (he : r^2*v^2 = r^2 + -1 * P) (hb : R^2 + P/r^4 ≤ M^2)
    (hC : 1 / r^2 + R^2 = 1 / D^2 + M^2) :
    c / D ≤ v := by
  have heq : v^2 / r^2 = 1 / r^2 - P / r^4 := by
    field_simp
    linarith
  have hh : 1 / D^2 ≤ v^2 / r^2 := by linarith
  have hv' : (r/D)^2 ≤ v^2 := by
    rw [div_pow,← one_mul (r^2),div_le_iff₀ (sq_pos_of_pos hD)]
    exact (div_le_div_iff₀ (sq_pos_of_pos hD) (sq_pos_of_pos hr)).mp hh
  exact (div_le_div_of_nonneg_right hcr hD.le).trans (le_of_sq_le_sq hv' hv.le)

theorem exists_bounds (W : Projective m w d J) (hi : Icc a b ⊆ J) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ ∀ u : Ambient n → ℝ, Newton.Smooth u →
      (∀ x : Directions n, u x.val ∈ Icc a b) →
      (∀ x : Directions n, data u x.val ∈ admissible m w d J n) →
      ∀ x : Directions n, tilt m w (data u x.val) ∈ Icc ℓ L := by
  by_cases hn : (Icc a b).Nonempty
  · have hw : ContinuousOn w (Icc a b) :=
      fun r hr => (W.smooth _ (hi hr)).1.continuousAt.continuousWithinAt
    have hR : ContinuousOn (ratio w d) (Icc a b) :=
      fun r hr => (W.smooth_ratio (hi hr)).continuousAt.continuousWithinAt
    obtain ⟨r₀,h₀,hmin⟩ := isCompact_Icc.exists_isMinOn hn hw
    obtain ⟨r₁,h₁,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hw
    obtain ⟨t,ht,hM⟩ := isCompact_Icc.exists_isMaxOn hn hR
    have hc := (W.pos _ (hi h₀)).1
    have hD := (W.pos _ (hi ht)).1
    let B := 1 + w r₁ ^ 2 * ratio w d t ^ 2
    have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
    have hB' : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
    refine ⟨min 1 (w r₀ / w t), Real.sqrt B,lt_min one_pos (div_pos hc hD),?_⟩
    intro u hs hr hz x
    have hp : 0 ≤ ⟪(data u x.val).2,(data u x.val).2⟫ := real_inner_self_nonneg
    have hb := ratio_support_bound W hs hz (fun y => hM (hr y)) x
    have hv := tilt_pos W.toWarping (hz x).1
    have hw' := (W.pos _ (hi (hr x))).1
    have he := tilt_sq W.toWarping (hz x).1
    rw [tangential_data] at he
    have hsign : m.σ = 1 ∨ m.σ = -1 := by cases m <;> simp [CurvedLaw.σ]
    rcases hsign with hm | hm
    · rw [hm] at he
      constructor
      · refine (min_le_left _ _).trans (le_of_sq_le_sq ?_ hv.le)
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw')
        rw [one_pow,mul_one]
        exact le_trans (le_add_of_nonneg_right (mul_nonneg zero_le_one hp)) he.ge
      · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (zero_le_one.trans hB)]
        exact tilt_upper_riemannian hw' (hmax (hr x)) hp he hb
    · rw [hm] at he
      constructor
      · exact (min_le_right _ _).trans (tilt_lower_lorentzian hw' hv hD
          (hmin (hr x)) he hb (W.ratio_constant hm (hi (hr x)) (hi ht)))
      · refine le_trans (le_of_sq_le_sq ?_ one_pos.le) hB'
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw')
        rw [one_pow,mul_one]
        exact he.le.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr zero_le_one) hp))
  · exact ⟨1,1,one_pos,fun _ _ hr _ x => False.elim (hn ⟨_,hr x⟩)⟩

end ParabolicCurvature.Analysis.Polar
