import ParabolicCurvature.EvolutionChart

/-! # The evolution of the normal and the Weingarten operator

Differentiate the normal constraints and the Weingarten equation in time.
The spatial gradient of the speed enters through the mixed derivatives
of the immersion. -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem app_smul (x : ℝ) (L : V →L[ℝ] ℝ) (v : V) : (x • L) v = x * L v := rfl
theorem app_add (L M : V →L[ℝ] ℝ) (v : V) : (L + M) v = L v + M v := rfl
theorem app_sub (L M : V →L[ℝ] ℝ) (v : V) : (L - M) v = L v - M v := rfl

namespace Chart

variable {c : Chart n U V} {u : U → ℝ}

/-- Local normal motion with scalar speed u = φ − Φ. -/
structure Motion (c : Chart n U V) (u : U → ℝ) : Prop extends c.Frame where
  reg : ContDiffAt ℝ ∞ u c.z
  flow : D c.t c.X =ᶠ[𝓝 c.z] fun y => c.σ • (u y • c.N y)

theorem Motion.velocity (h : c.Motion u) : D c.t c.X c.z = (c.σ * u c.z) • c.N c.z := by
  rw [h.flow.self_of_nhds]
  exact (mul_smul _ _ _).symm

private theorem mixed {x : U} (h : ContDiffAt ℝ 2 c.X x) (v : U)
    (hu : DifferentiableAt ℝ u x) (hn : DifferentiableAt ℝ c.N x)
    (hf : D c.t c.X =ᶠ[𝓝 x] fun y => c.σ • (u y • c.N y)) :
    D c.t (D v c.X) x = c.σ • (u x • D v c.N x + D v u x • c.N x) := by
  rw [DD h, (h.isSymmSndFDerivAt (by simp)).eq, ← DD h, D_congr v hf]
  have hd : DifferentiableAt ℝ (fun y => u y • c.N y) x := hu.smul hn
  rw [D_smul _ (differentiableAt_const c.σ) hd,D_const,zero_smul,add_zero,D_smul _ hu hn]

theorem Motion.tangent_velocity (h : c.Motion u) (j : Fin n) :
    D c.t (D (c.e j) c.X) c.z =
      c.σ • (u c.z • (c.κ j • c.E j) + D (c.e j) u c.z • c.N c.z) := by
  rw [mixed (c:=c) (h.Xreg.of_le (by simp)) _ (diff h.reg) (diff h.Nreg) h.flow,h.toFrame.Ni]

theorem Motion.normal_tangent (h : c.Motion u) (i : Fin n) :
    (fun y => c.B (D (c.e i) c.X y) (D c.t c.N y)) =ᶠ[𝓝 c.z] fun y => -D (c.e i) u y := by
  have hh : ∀ᶠ y in 𝓝 c.z, ContDiffAt ℝ 2 c.X y :=
    (h.Xreg.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have he : (fun y => c.B (D (c.e i) c.X y) (c.N y)) =ᶠ[𝓝 c.z] fun _ => 0 := h.perp i
  have hu : (fun y => c.B (c.N y) (c.N y)) =ᶠ[𝓝 c.z] fun _ => c.σ := h.unit
  filter_upwards [hh,nearby h.reg,nearby h.Nreg,h.flow.eventuallyEq_nhds,
    he.eventuallyEq_nhds,hu.eventuallyEq_nhds,h.unit] with y hx hr hn hf hp hq hu'
  have hc := D_congr c.t hp
  have hh' : DifferentiableAt ℝ (D (c.e i) c.X) y :=
    ((hx.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [D_const,D_pair _ _ hh' hn,mixed (c:=c) hx _ hr hn hf] at hc
  have hb := D_congr (c.e i) hq
  rw [D_const,D_pair _ _ hn hn,h.sym (c.N y)] at hb
  have ht : c.B (D (c.e i) c.N y) (c.N y) = 0 := by linarith
  simp only [map_smul,map_add,app_smul,app_add,
    ht,hu',mul_zero,zero_add] at hc
  change c.B (D (c.e i) c.X y) (D c.t c.N y) = - D (c.e i) u y
  linear_combination hc - D (c.e i) u y * h.sign

theorem Motion.normal_N (h : c.Motion u) : c.B (c.N c.z) (D c.t c.N c.z) = 0 := by
  have hu : (fun y => c.B (c.N y) (c.N y)) =ᶠ[𝓝 c.z] fun _ => c.σ := h.unit
  have hh := D_congr c.t hu
  rw [D_const,D_pair _ _ (diff h.Nreg) (diff h.Nreg),h.sym (D c.t c.N c.z)] at hh
  linarith

theorem Motion.normal_X (h : c.Motion u) :
    c.K * c.B (c.X c.z) (D c.t c.N c.z) = -(c.K * u c.z) := by
  by_cases hk : c.K = 0
  · simp [hk]
  have hu : (fun y => c.B (c.X y) (c.N y)) =ᶠ[𝓝 c.z] fun _ => 0 := h.radial hk
  have hh := D_congr c.t hu
  rw [D_const,D_pair _ _ (diff h.Xreg) (diff h.Nreg),h.velocity,map_smul,
    app_smul,h.unit.self_of_nhds] at hh
  linear_combination c.K * hh - c.K * u c.z * h.sign

/-- Dual motion, with K = |K| times the sign of the radial normal. -/
theorem Motion.normal_velocity (h : c.Motion u) :
    D c.t c.N c.z = (∑ i, (-D (c.e i) u c.z) • c.E i) + (-(c.K * u c.z)) • c.X c.z := by
  have hp (i) : c.B (c.E i) (D c.t c.N c.z) = -D (c.e i) u c.z :=
    (h.normal_tangent i).self_of_nhds
  simpa only [hp,h.normal_N,mul_zero,zero_smul,add_zero,h.normal_X] using h.expand (D c.t c.N c.z)

theorem Motion.normal_mixed (h : c.Motion u) (i j : Fin n) :
    c.B (c.E i) (D c.t (D (c.e j) c.N) c.z) =
      - D (c.e j) (D (c.e i) u) c.z - c.K * u c.z * δ i j := by
  have hh := D_congr (c.e j) (h.normal_tangent i)
  rw [D_pair _ _ (diff (regD h.Xreg _)) (diff (regD h.Nreg _))] at hh
  have hd : D (c.e j) (fun y => -D (c.e i) u y) c.z = -D (c.e j) (D (c.e i) u) c.z := by
    rw [D,fderiv_fun_neg]
    rfl
  change c.B (c.E i) (D (c.e j) (D c.t c.N) c.z) +
    c.B (c.acc j i) (D c.t c.N c.z) = _ at hh
  rw [hd,commute h.Nreg,h.toFrame.gaussian,border] at hh
  simp only [map_smul,map_sub,app_smul,app_sub,
    h.normal_N,h.normal_X] at hh
  have he : δ j i = δ i j := by simp [δ,eq_comm]
  rw [he] at hh
  linear_combination hh

/-- Equation (4.2) in an orthonormal principal frame. -/
theorem Motion.shape_time (h : c.Motion u) (i j : Fin n) :
    D c.t (c.A i j) c.z =
      -D (c.e j) (D (c.e i) u) c.z - (c.σ * c.κ i ^ 2 + c.K) * u c.z * δ i j := by
  have hd (l : Fin n) : DifferentiableAt ℝ (fun y => c.A l j y • D (c.e l) c.X y) c.z :=
    (diff (h.Areg l j)).smul (diff (regD h.Xreg _))
  have he : D (c.e j) c.N =ᶠ[𝓝 c.z] fun y => ∑ l, c.A l j y • D (c.e l) c.X y :=
    h.weingarten j
  have hh := h.normal_mixed i j
  rw [D_congr c.t he,D_sum _ hd] at hh
  simp only [D_smul _ (diff (h.Areg _ _)) (diff (regD h.Xreg _)),h.principal,
    h.tangent_velocity,map_sum,map_add,map_smul,smul_eq_mul,
    show ∀ l, D (c.e l) c.X c.z = c.E l from fun _ => rfl,h.basis,h.toFrame.perpE] at hh
  simp [δ,ite_mul,mul_ite,Finset.sum_add_distrib] at hh
  by_cases hij : i = j
  · subst j; simp [δ] at hh ⊢; linarith
  · simp [δ,hij] at hh ⊢; exact hh

end Chart

end ParabolicCurvature.Evolution
