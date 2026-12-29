import ParabolicCurvature.EvolutionTime

/-! # Second derivatives of sums and matrix products -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {a : U}

variable {f g : U → ℝ} {M : MatrixField U n}

theorem DD_congr {f g : U → V} (u v : U) (he : f =ᶠ[𝓝 a] g) :
    D u (D v f) a = D u (D v g) a :=
  D_congr u (he.eventuallyEq_nhds.mono fun _ h => D_congr v h)

theorem DD_mul (u v : U) (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    D u (D v (fun y => f y * g y)) a =
      f a * D u (D v g) a + D u f a * D v g a + (D v f a * D u g a + D u (D v f) a * g a) := by
  have he : D v (fun y => f y * g y) =ᶠ[𝓝 a] fun y => f y * D v g y + D v f y * g y := by
    filter_upwards [nearby hf, nearby hg] with y hy hy'
    exact D_mul v hy hy'
  have d₁ : DifferentiableAt ℝ (fun y => f y * D v g y) a := (diff hf).mul (diff (regD hg v))
  have d₂ : DifferentiableAt ℝ (fun y => D v f y * g y) a := (diff (regD hf v)).mul (diff hg)
  have hsum {r t : U → ℝ} (hr : DifferentiableAt ℝ r a) (ht : DifferentiableAt ℝ t a) :
      D u (fun y => r y + t y) a = D u r a + D u t a := by
    rw [D,fderiv_fun_add hr ht]
    rfl
  rw [D_congr u he,hsum d₁ d₂,D_mul _ (diff hf) (diff (regD hg v)),
    D_mul _ (diff (regD hf v)) (diff hg)]

theorem DD_sum {g : Fin n → U → V} (u v : U) (h : ∀ i, ContDiffAt ℝ ∞ (g i) a) :
    D u (D v (fun x => ∑ i, g i x)) a = ∑ i, D u (D v (g i)) a := by
  have he : D v (fun x => ∑ i, g i x) =ᶠ[𝓝 a] fun y => ∑ i, D v (g i) y := by
    filter_upwards [eventually_all.mpr fun i => nearby (h i)] with y hy
    exact D_sum v hy
  rw [D_congr u he,D_sum _ (fun i => diff (regD (h i) v))]

theorem DD_sub (u v : U) (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    D u (D v (fun y => f y - g y)) a = D u (D v f) a - D u (D v g) a := by
  have he : D v (fun y => f y - g y) =ᶠ[𝓝 a] fun y => D v f y - D v g y := by
    filter_upwards [nearby hf,nearby hg] with _ hh hh'
    exact D_sub _ hh hh'
  rw [D_congr u he,D_sub _ (diff (regD hf _)) (diff (regD hg _))]

theorem D_eval {g : U → Fin n → V} (u : U) (h : DifferentiableAt ℝ g a) (i : Fin n) :
    D u g a i = D u (fun y => g y i) a := by
  have hd := (ContinuousLinearMap.proj i (φ:=fun _ : Fin n => V)).hasFDerivAt.comp a h.hasFDerivAt
  exact congrArg (fun L : U →L[ℝ] V => L u) hd.fderiv.symm

theorem reg_field (h : ∀ i j, ContDiffAt ℝ ∞ (M i j) a) :
    ContDiffAt ℝ ∞ (field M) a :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j

theorem field_D (u : U) (h : ∀ i j, ContDiffAt ℝ ∞ (M i j) a) (i j : Fin n) :
    D u (field M) a i j = D u (M i j) a := by
  rw [D_eval _ (diff (reg_field h)), D_eval _ (diff (contDiffAt_pi.mp (reg_field h) i))]
  rfl

theorem field_DD (u v : U) (h : ∀ i j, ContDiffAt ℝ ∞ (M i j) a) (i j : Fin n) :
    D u (D v (field M)) a i j = D u (D v (M i j)) a := by
  have hc := regD (reg_field h) v
  rw [D_eval _ (diff hc),D_eval _ (diff (contDiffAt_pi.mp hc i))]
  apply D_congr
  filter_upwards [nearby (reg_field h),nearby (contDiffAt_pi.mp (reg_field h) i)]
    with y hy hy'
  exact (congrFun (D_eval v hy i) j).trans (D_eval v hy' j)

end ParabolicCurvature.Evolution
