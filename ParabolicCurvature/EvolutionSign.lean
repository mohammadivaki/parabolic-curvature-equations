import ParabolicCurvature.EvolutionSlab

/-! # Preservation of the sign of the normal speed by Lemma 4.1 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature

def potential (d : Datum r) (f : Curvature c) :=
  c.σ * f.prime * f.square + c.K * f.prime * f.tr + d.orderZero

structure Clock (c : Chart n U V) where
  time : U → ℝ
  smooth : ContDiffAt ℝ ∞ time c.z
  dt : D c.t time c.z = 1
  ds : ∀ i, D (c.e i) time c.z = 0
  dds : ∀ i, D (c.e i) (D (c.e i) time) c.z = 0

namespace Clock

variable (T : Clock c) (C : ℝ)

def weight := Real.exp ∘ (fun y => C * T.time y)

theorem weight_pos (y : U) : 0 < T.weight C y := Real.exp_pos _

theorem regular : ContDiffAt ℝ ∞ (T.weight C) c.z :=
  (contDiffAt_const.mul T.smooth).exp

theorem slope (v : U) :
    D v (T.weight C) c.z = T.weight C c.z * (C * D v T.time c.z) := by
  rw [weight,D_comp _ Real.differentiableAt_exp ((differentiableAt_const _).fun_mul
    (diff T.smooth)),D_mul _ (differentiableAt_const _) (diff T.smooth),D_const,zero_mul,add_zero]
  rw [D,(Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
  simp [mul_comm]

theorem operator (f : Curvature c) : f.L (T.weight C) = T.weight C c.z * C := by
  have he (i) : D (c.e i) (D (c.e i) (T.weight C)) c.z = 0 := by
    have hu : D (c.e i) (fun y => C * T.time y) =ᶠ[𝓝 c.z] fun y => C * D (c.e i) T.time y := by
      filter_upwards [nearby T.smooth] with y hy
      rw [D_mul _ (differentiableAt_const _) hy,D_const,zero_mul,add_zero]
    have hz : D (c.e i) (fun y => C * T.time y) c.z = 0 := by
      exact hu.self_of_nhds.trans (by simp only [T.ds,mul_zero])
    rw [weight,DD_comp _ _ Real.contDiff_exp.contDiffAt (contDiffAt_const.mul T.smooth),
      hz,D_congr _ hu,D_mul _ (differentiableAt_const _) (diff (regD T.smooth _)),
      D_const,T.dds]
    simp [D]
  simp [Curvature.L,he,T.slope,T.dt]

end Clock

theorem L_sign (f : Curvature c) (g : U → ℝ) (s : ℝ)
    (hg : ContDiffAt ℝ ∞ g c.z) :
    f.L (fun y => s * g y) = s * f.L g := by
  have he := f.L_sub_const (g:=fun _ => 0) contDiffAt_const hg (-s) 0
  have hh : f.L (fun _ => 0) = 0 := by
    have hc (v : U) : D v (fun _ : U => (0:ℝ)) = fun _ => 0 := by funext x; exact D_const _ _ _
    simp [L,hc]
  simpa [hh] using he

theorem signed_maximum (h : c.Motion (velocity d f)) (T : Clock c)
    {C s : ℝ} (hC : potential d f < C)
    (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i)
    (hm : PastMax c (fun y => (s * velocity d f y) / T.weight C y)) :
    s * velocity d f c.z ≤ 0 := by
  have hg : ContDiffAt ℝ ∞ (velocity d f) c.z :=
    (d.reg h.toFrame).sub (f.speed_reg h.toFrame)
  have he := T.weight_pos C c.z
  obtain ⟨hl,hd⟩ := f.weighted_maximum (g:=fun y => s * velocity d f y) hp hw
    (contDiffAt_const.mul hg) (T.regular C) he (by simpa using hm)
  rw [sub_zero,T.operator,← mul_assoc,div_mul_cancel₀ _ he.ne',L_sign f _ _ hg,
    lemma_4_1 d f h,mul_sub] at hl
  have ht (i) : s * D (c.e i) (velocity d f) c.z = 0 := by
    have hh := hd i
    rw [D_mul _ (differentiableAt_const _) (diff hg),D_const,zero_mul,add_zero,T.slope,T.ds] at hh
    simpa using hh
  rw [Finset.mul_sum] at hl
  simp only [← mul_assoc,ht,zero_mul,Finset.sum_const_zero,sub_zero] at hl
  by_contra! hpos
  unfold potential at hC
  linarith only [hl,mul_lt_mul_of_pos_left hC hpos]

namespace Slab

open Set
variable {M : Type} [TopologicalSpace M] {F : (Fin n → ℝ) → ℝ}
    {S : Slab M U V F}

def speedValue (S : Slab M U V F) (x : M) :=
  velocity (S.datum x) (S.speed x) (S.chart x).z

/-- Compatibility of the time and the speed on overlaps. The continuity
requirements are on a single compact subinterval of strict convexity. -/
structure Timed (S : Slab M U V F) where
  clock : ∀ x, Clock (S.chart x)
  time : M → ℝ
  time_cont : Continuous time
  center : ∀ x, (clock x).time (S.chart x).z = time x
  velocity_cont : Continuous S.speedValue
  potential_cont : Continuous (fun x => potential (S.datum x) (S.speed x))
  compatible : ∀ x ∉ S.initial, (S.chart x).InPast fun y =>
    (clock x).time y = time (S.patch x y) ∧
    velocity (S.datum x) (S.speed x) y = S.speedValue (S.patch x y)

theorem signed [CompactSpace M] (T : Timed S) (h₁ : Assumption31i F)
    (hp : ∀ x, 0 ≤ (S.speed x).prime) {s : ℝ}
    (h₀ : ∀ x ∈ S.initial, s * S.speedValue x ≤ 0) (y : M) :
    s * S.speedValue y ≤ 0 := by
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image T.potential_cont.continuousOn
  let C := L + 1
  let g (x) := s * S.speedValue x / Real.exp (C * T.time x)
  have hc : Continuous g := (continuous_const.mul T.velocity_cont).div
    (Real.continuous_exp.comp (continuous_const.mul T.time_cont)) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ hc.continuousOn
  have hh : s * S.speedValue x ≤ 0 := by
    by_cases hx : x ∈ S.initial
    · exact h₀ x hx
    have hC : potential (S.datum x) (S.speed x) < C := lt_of_le_of_lt (b:=L)
      (hL ⟨x,trivial,rfl⟩) (lt_add_one _)
    apply signed_maximum (s:=s) (S.motion x hx) (T.clock x) hC (hp x)
      (fun i => ((S.speed x).weight_pos (S.frame x) (S.spectral x) h₁ (S.convex x) i).le)
    apply (T.compatible x hx).maximum
    intro z hz
    simp only [Clock.weight,Function.comp_apply,hz.1,hz.2,T.center]
    exact hm (show S.patch x z ∈ univ from trivial)
  have ht : g y ≤ 0 := (hm (show y ∈ univ from trivial)).trans
    (div_nonpos_of_nonpos_of_nonneg hh (Real.exp_pos _).le)
  rw [show g y = s * S.speedValue y / Real.exp (C * T.time y) by rfl,
    div_le_iff₀ (Real.exp_pos _),zero_mul] at ht
  exact ht

theorem expanding [CompactSpace M] (T : Timed S) (h₁ : Assumption31i F)
    (hp : ∀ x, 0 ≤ (S.speed x).prime) (h₀ : ∀ x ∈ S.initial, 0 ≤ S.speedValue x) (y : M) :
    0 ≤ S.speedValue y := by
  simpa using signed (s:=-1) T h₁ hp (fun x hx => by simpa using h₀ x hx) y

end Slab

end ParabolicCurvature.Evolution
