import ParabolicCurvature.CurvedChordScale

/-! # Local second derivative bounds for the conformal graph -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space InnerProductSpace

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u w : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Chord

theorem height_smooth (H : R.LongTime a b u s) (Z : Geometry n m a b) (ht : 0 ≤ t)
    {z : Ambient n} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (Z.height (u t)) z := by
  have ht' : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  have A := H.global _ (add_pos_of_nonneg_of_pos ht one_pos)
  have he : u t z ∈ Icc a b := by rw [A.radial t ht' z]; exact H.height t ht _
  exact (Z.conformal_smooth he).comp z ((A.spatial _ ht').contDiffAt ((offZero_open n).mem_nhds hz))

theorem local_bound (H : R.LongTime a b u s) (Z : Geometry n m a b)
    {ρ M : ℝ} (hρ : ‖fderiv ℝ (Z.height s) x.val‖ < ρ)
    (hM : ‖fderiv ℝ (fderiv ℝ (Z.height s)) x.val‖ < M) :
    ∃ δ > 0, ∀ᶠ t in atTop, ∀ z ∈ Metric.ball x.val δ, z ≠ 0 →
      ‖fderiv ℝ (Z.height (u t)) z‖ ≤ ρ ∧ ‖fderiv ℝ (fderiv ℝ (Z.height (u t))) z‖ ≤ M := by
  by_contra hn
  simp only [eventually_atTop] at hn
  push Not at hn
  choose r hr z hz hne hbad using fun i : ℕ => hn (1/((i:ℝ)+1)) (by positivity) i
  have hz' : Tendsto z atTop (𝓝 x.val) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
      (fun i => (Metric.mem_ball.mp (hz i)).le))
  have hr' (i : ℕ) := (Nat.cast_nonneg _).trans (hr i)
  have hn' : Tendsto (fun i => ‖z i‖) atTop (𝓝 1) := by
    simpa only [norm_eq_of_mem_sphere] using hz'.norm
  have hdir (i : ℕ) : ‖z i‖⁻¹ • z i = (directionOf (z i)).val := by
    simpa only [inv_smul_smul₀ (norm_ne_zero_iff.mpr (hne i))] using
      congrArg (fun v => ‖z i‖⁻¹ • v) (norm_smul_directionOf (z i)).symm
  have hp : Tendsto (fun i => directionOf (z i)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hdir,inv_one,one_smul] using (hn'.inv₀ one_ne_zero).smul hz'
  have A := height_along H Z hr' (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop) hp
  have h₁ := A.derivative.values.norm.eventually_lt (hn'.mul_const ρ)
    (by simpa using hρ)
  have h₂ := A.derivative.derivative.values.norm.eventually_lt ((hn'.pow 2).mul_const M)
    (by simpa using hM)
  obtain ⟨i,hi,hj⟩ := (h₁.and h₂).exists
  have hi' := norm_pos_iff.mpr (hne i)
  have hs : ∀ {q : ℝ}, 0 < q → ∀ v, Z.height (u (r i)) (q • v) = Z.height (u (r i)) v :=
    height_radial Z H (hr' i)
  have he := Recovery.scale_derivative hs hi' (directionOf (z i)).val
  have he' := scale_second hs hi' (directionOf (z i)).val
  rw [norm_smul_directionOf] at he he'
  rw [← he,norm_smul,Real.norm_of_nonneg hi'.le] at hi
  rw [← he',norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hj
  exact (hbad i ((lt_of_mul_lt_mul_left hi hi'.le).le)).not_ge
    (lt_of_mul_lt_mul_left hj (sq_nonneg _)).le

theorem taylor {B : Set (Ambient n)} {g : Ambient n → ℝ} {M : ℝ} (hM : 0 < M)
    (hB : Convex ℝ B) (hs : ∀ z ∈ B, ContDiffAt ℝ ∞ g z)
    (hh : ∀ z ∈ B, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M)
    {p q : Ambient n} (hp : p ∈ B) (hq : q ∈ B) :
    |g p - g q - fderiv ℝ g q (p-q)| ≤ M * ‖p-q‖^2 := by
  let A := B ∩ Metric.closedBall q ‖p-q‖
  have hc : Convex ℝ A := hB.inter (convex_closedBall _ _)
  have he (z) (hz : z ∈ A) : ‖fderiv ℝ g z - fderiv ℝ g q‖ ≤ M * ‖p-q‖ :=
    (hB.norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ g)
      (fun z hz => ((hs z hz).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
      hh hq hz.1).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hz.2) hM.le)
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z (hz : z ∈ A) => (hs z hz.1).differentiableAt (by simp)) he
    ⟨hq,Metric.mem_closedBall_self (norm_nonneg _)⟩
    ⟨hp,Metric.mem_closedBall.mpr (dist_eq_norm _ _).le⟩

theorem near_limit (H : R.LongTime a b u s) (ht : Z.Tilt R)
    {p q : ℝ → Ambient n} (hp : Tendsto p atTop (𝓝 x.val)) (hq : Tendsto q atTop (𝓝 x.val)) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ t in atTop,
      let g := Z.height (u t)
      c * ‖p t - q t‖^2 ≤ ‖p t - q t‖^2 + m.σ * (g (p t) - g (q t))^2 ∧
      |g (p t) - g (q t) - fderiv ℝ g (q t) (p t - q t)| ≤ M * ‖p t - q t‖^2 ∧
      |g (q t) - g (p t) - fderiv ℝ g (p t) (q t - p t)| ≤ M * ‖p t - q t‖^2 := by
  obtain ⟨ρ,hρ,hρ'⟩ : ∃ ρ : ℝ, ‖fderiv ℝ (Z.height s) x.val‖ < ρ ∧ (m.σ = -1 → ρ < 1) := by
    by_cases hm : m.σ = -1
    · obtain ⟨ρ,h₁,h₂⟩ := exists_between (slope_lt_one H ht x hm)
      exact ⟨ρ,h₁,fun _ => h₂⟩
    exact ⟨_,lt_add_one _,fun h => (hm h).elim⟩
  let M := ‖fderiv ℝ (fderiv ℝ (Z.height s)) x.val‖ + 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨δ,hδ,he⟩ := local_bound H Z hρ (show _ < M from lt_add_one _)
  let c := if m.σ = -1 then 1 - ρ^2 else 1
  have hc : 0 < c := by
    unfold c
    split
    · next hm => exact sub_pos.mpr (pow_lt_one₀ ((norm_nonneg _).trans hρ.le) (hρ' hm) (by decide))
    · exact one_pos
  refine ⟨c,M,hc,hM,?_⟩
  let B := Metric.ball x.val (min δ 1)
  have hb : B ∈ 𝓝 x.val := Metric.ball_mem_nhds _ (lt_min hδ one_pos)
  have hv : Convex ℝ B := convex_ball _ _
  filter_upwards [he,hp.eventually hb,hq.eventually hb,eventually_ge_atTop (0:ℝ)]
    with t h₁ h₂ h₃ h₀
  have hn (z) (hz : z ∈ B) : z ≠ 0 := by
    intro he
    have := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [he,dist_zero_left,norm_eq_of_mem_sphere] at this
    exact this.false
  have h (z) (hz : z ∈ B) := h₁ z
    (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))) (hn z hz)
  have hs (z) (hz : z ∈ B) := height_smooth H Z h₀ (hn z hz)
  have hess (z) (hz : z ∈ B) := (h z hz).2
  have h₄ := taylor (p:=p t) (q:=q t) hM hv hs hess h₂ h₃
  have h₅ := taylor (p:=q t) (q:=p t) hM hv hs hess h₃ h₂
  rw [norm_sub_rev (q t)] at h₅
  refine ⟨?_,h₄,h₅⟩
  have hh := hv.norm_image_sub_le_of_norm_fderiv_le (f:=Z.height (u t))
    (fun z hz => (hs z hz).differentiableAt (by simp)) (fun z hz => (h z hz).1) h₃ h₂
  rw [Real.norm_eq_abs] at hh
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hu
  dsimp only [c]
  by_cases hm : m.σ = -1
  · rw [ite_eq_left hm,hm]
    linarith only [hu]
  have hm' : m.σ = 1 := by cases m <;> simp [CurvedLaw.σ] at hm ⊢
  rw [ite_eq_right hm,hm',one_mul,one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Chord

end ParabolicCurvature.Analysis.Polar
