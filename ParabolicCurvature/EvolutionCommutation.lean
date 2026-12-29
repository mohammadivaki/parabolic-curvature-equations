import ParabolicCurvature.EvolutionMetric

/-! # The second derivative commutation used in (4.3)

We differentiate Codazzi in a principal frame, commute the two
covariant derivatives and use the Gauss equation. At the center of
the coordinates the Christoffel symbols vanish, but their derivatives
enter the two curvature terms. -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

private theorem swap {f : U → V} {x : U} (h : ContDiffAt ℝ ∞ f x) (a b : U) :
    D a (D b f) =ᶠ[𝓝 x] D b (D a f) := by
  filter_upwards [(h.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
    with y hy
  rw [DD hy, DD hy]
  exact (hy.isSymmSndFDerivAt (by simp)).eq _ _

namespace Chart
variable {c : Chart n U V}

/-- Derivative of the Christoffel symbol in normal coordinates at the center. -/
def dΓ (c : Chart n U V) (i j k : Fin n) :=
  D (c.e k) (fun y => c.B (D (c.e i) c.X y) (D (c.e k) (D (c.e j) c.X) y)) c.z

/-- The diagonal second covariant derivative of an endomorphism with
principal values λ in the chosen frame. -/
def covDD (c : Chart n U V) (M : MatrixField U n) (r : Fin n → ℝ) (i j k : Fin n) :=
  D (c.e k) (D (c.e k) (M i j)) c.z + (r j - r i) * c.dΓ i j k

theorem Frame.covDD_eq (h : c.Frame) (M : MatrixField U n) (r : Fin n → ℝ)
    (i j k : Fin n) :
    c.covDD M r i j k = D (c.e k) (D (c.e k) (M i j)) c.z := by
  rw [covDD, dΓ,D_pair _ _ (diff (regD h.Xreg _)) (diff (regD (regD h.Xreg _) _))]
  have hh : c.B (D (c.e i) c.X c.z)
      (D (c.e k) (D (c.e k) (D (c.e j) c.X)) c.z) = 0 := h.graph3 i k k j
  rw [hh,zero_add]
  change _ + _ * c.B (c.acc k i) (c.acc k j) = _
  rw [h.acc_pair]
  by_cases hk : k = i
  · subst k
    by_cases hj : i = j
    · subst j; simp
    · simp [δ,hj]
  · simp [δ,hk]


/-- The derivative of the Christoffel symbol Γᵐᵢⱼ at the center.
Raising its first index gives no derivative term there. -/
def connectionD (c : Chart n U V) (m i j l : Fin n) :=
  D (c.e l) (fun y => c.B (D (c.e m) c.X y) (D (c.e j) (D (c.e i) c.X) y)) c.z

theorem Frame.connectionD_eq (h : c.Frame) (m i j l : Fin n) :
    c.connectionD m i j l = c.B (c.acc l m) (c.acc j i) := by
  rw [connectionD,D_pair _ _ (diff (regD h.Xreg _)) (diff (regD (regD h.Xreg _) _))]
  exact (congrArg (· + c.B (c.acc l m) (c.acc j i)) (h.graph3 m l j i)).trans (zero_add _)

/-- The components of the second covariant derivative of the second
fundamental form. The index k denotes the first differentiation. -/
def covH (c : Chart n U V) (i j k l : Fin n) :=
  D (c.e l) (D (c.e k) (c.h i j)) c.z -
    c.κ j * c.connectionD j i k l - c.κ i * c.connectionD i j k l

private theorem Frame.h_symmetric (h : c.Frame) (i j : Fin n) :
    c.h i j =ᶠ[𝓝 c.z] c.h j i := by
  filter_upwards [h.second_form i j,h.second_form j i,swap h.Xreg (c.e j) (c.e i)]
    with y he hf hg
  rw [he,hf,hg]

theorem Frame.covH_symm (h : c.Frame) (i j k l : Fin n) :
    c.covH i j k l = c.covH j i k l := by
  rw [covH,covH,DD_congr _ _ (h.h_symmetric i j)]
  ring

/-- Codazzi before specializing to the center of the coordinates.
The two terms on the right are the connection terms in the covariant
derivatives of the second fundamental form. -/
theorem Frame.codazzi_near (h : c.Frame) (i j k : Fin n) :
    (fun y => D (c.e k) (c.h i j) y - D (c.e j) (c.h i k) y) =ᶠ[𝓝 c.z]
    fun y => c.B (D (c.e j) c.N y) (D (c.e k) (D (c.e i) c.X) y) -
      c.B (D (c.e k) c.N y) (D (c.e j) (D (c.e i) c.X) y) := by
  filter_upwards [nearby (regD h.Xreg (c.e i)),nearby (regD h.Nreg (c.e j)),
    nearby (regD h.Nreg (c.e k)),swap h.Nreg (c.e k) (c.e j)] with y hf hj hk he
  unfold Chart.h
  rw [D_pair _ _ hf hj,D_pair _ _ hf hk,he,h.sym _ (D (c.e j) c.N y),
    h.sym _ (D (c.e k) c.N y)]
  ring

private theorem Frame.christoffel_term (h : c.Frame) (i j k l : Fin n) :
    D (c.e l) (fun y => c.B (D (c.e j) c.N y) (D (c.e k) (D (c.e i) c.X) y)) c.z =
      c.κ j * c.connectionD j i k l := by
  rw [D_pair _ _ (diff (regD h.Nreg _)) (diff (regD (regD h.Xreg _) _)),
    h.Ni,h.normal_second,h.connectionD_eq]
  change c.B (c.κ j • c.E j) _ +
    c.B ((∑ m, D (c.e l) (c.A m j) c.z • c.E m) + c.κ j • c.acc l j) (c.acc k i) = _
  have ht (p : Fin n) : c.B (c.acc k i) (c.E p) = 0 := (h.sym _ _).trans (h.graph2 _ _ _)
  rw [h.sym _ (c.acc k i),h.sym (c.acc l j)]
  simp only [map_add,map_smul,map_sum,app_smul,smul_eq_mul,
    h.graph3,ht,mul_zero,Finset.sum_const_zero,zero_add]

private theorem Frame.reg_h (h : c.Frame) (i j : Fin n) :
    ContDiffAt ℝ ∞ (c.h i j) c.z :=
  (c.B.contDiff.contDiffAt.comp c.z (regD h.Xreg _)).clm_apply (regD h.Nreg _)

theorem Frame.codazzi_derivative (h : c.Frame) (i j k l : Fin n) :
    c.covH i j k l = c.covH i k j l := by
  have he := D_congr (c.e l) (h.codazzi_near i j k)
  have hd (p q : Fin n) : DifferentiableAt ℝ
      (fun y => c.B (D (c.e p) c.N y) (D (c.e q) (D (c.e i) c.X) y)) c.z :=
    (c.B.differentiableAt.comp c.z (diff (regD h.Nreg _))).clm_apply
      (diff (regD (regD h.Xreg _) _))
  rw [D_sub _ (diff (regD (h.reg_h i j) _)) (diff (regD (h.reg_h i k) _)),
    D_sub _ (hd j k) (hd k j),h.christoffel_term,h.christoffel_term] at he
  have hs : c.connectionD i j k l = c.connectionD i k j l := by
    rw [h.connectionD_eq,h.connectionD_eq,acc,acc,acc,commute h.Xreg (c.e k) (c.e j)]
  rw [covH,covH,hs]
  linarith only [he]

/-- The curvature in the Ricci commutation formula at the center,
where all products of undifferentiated Christoffel symbols vanish. -/
def Rm (c : Chart n U V) (m i k l : Fin n) :=
  c.connectionD m i l k - c.connectionD m i k l

theorem Frame.ricci_commute (h : c.Frame) (i j k l : Fin n) :
    c.covH i j k l = c.covH i j l k +
      c.Rm j i k l * c.κ j + c.Rm i j k l * c.κ i := by
  unfold covH Rm
  rw [commute (h.reg_h i j) (c.e l) (c.e k)]
  ring

/-- Gauss equation in an orthonormal principal frame. -/
theorem Frame.gauss_curvature (h : c.Frame) (m i k l : Fin n) :
    c.Rm m i k l =
      (δ k m * δ l i - δ l m * δ k i) * (c.σ * c.κ m * c.κ i + c.K) := by
  rw [Rm,h.connectionD_eq,h.connectionD_eq,h.acc_pair,h.acc_pair]
  ring

theorem Frame.raise_covH (h : c.Frame) (i j k l : Fin n) :
    c.covH i j k l = D (c.e l) (D (c.e k) (c.A i j)) c.z +
      (c.κ j - c.κ i) * c.connectionD i j k l := by
  rw [covH,h.DDh,h.DDg,h.connectionD_eq,h.connectionD_eq,h.sym (c.acc k i)]
  ring

/-- The order on page 15 is Codazzi, Ricci commutation, Codazzi and
Gauss. The index k is the principal direction being contracted. -/
theorem Frame.commutation (h : c.Frame) (i j k : Fin n) :
    D (c.e j) (D (c.e i) (c.A k k)) c.z =
      c.covDD c.A c.κ i j k +
      δ i j * (c.κ k - c.κ i) * (c.σ * c.κ k * c.κ i + c.K) := by
  have he : c.covH k k i j = c.covH i j k k +
      c.Rm i k k j * c.κ i + c.Rm k i k j * c.κ k := by
    rw [h.codazzi_derivative k k i j,h.ricci_commute k i k j,
      h.covH_symm k i j k,h.codazzi_derivative i k j k]
  rw [h.raise_covH k k,sub_self,zero_mul,add_zero,h.raise_covH i j,
    h.gauss_curvature,h.gauss_curvature] at he
  rw [he,covDD]
  change _ = _ + (c.κ j - c.κ i) * c.connectionD i j k k + _
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k; simp [δ]
    · simp [δ,hik,Ne.symm hik]; ring
  · by_cases hik : i = k
    · subst k; simp [δ,hij,Ne.symm hij]
    · simp [δ,hij,Ne.symm hij,Ne.symm hik]

end Chart

end ParabolicCurvature.Evolution
