import ParabolicCurvature.EvolutionMetric

/-! # The second derivative commutation used in (4.3)

In tangent graph coordinates the normal component of the fourth derivative
of the immersion cancels. Differentiating the metric accounts for raising
an index before the contraction. -/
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

private theorem fourth {f : U → V} {x : U} (h : ContDiffAt ℝ ∞ f x) (a b c d : U) :
    D a (D b (D c (D d f))) x = D c (D d (D a (D b f))) x := by
  rw [D_congr a (swap (regD h d) b c),commute (regD (regD h d) b) a c,
    DD_congr c a (swap h b d), D_congr c (swap (regD h b) a d)]

namespace Chart
variable {c : Chart n U V}

private theorem Frame.dd_lower (h : c.Frame) (i j k l : Fin n) :
    D (c.e l) (D (c.e k) (c.h i j)) c.z =
      -(c.κ k * c.B (c.acc j i) (c.acc l k) +
        c.B (D (c.e l) (D (c.e k) (D (c.e j) (D (c.e i) c.X))) c.z) (c.N c.z)) := by
  have he (f : U → ℝ) (u v : U) : D u (D v (fun y => -f y)) c.z = -D u (D v f) c.z := by
    have hh : D v (fun y => -f y) = fun y => -D v f y := by
      funext y
      rw [D,fderiv_fun_neg]
      rfl
    rw [hh,D,fderiv_fun_neg]
    rfl
  rw [DD_congr _ _ (h.second_form i j),he,DD_pair _ _ _ (regD (regD h.Xreg _) _) h.Nreg,
    h.normal_second,h.Ni,h.Ni]
  have ho (m : Fin n) :
      c.B (D (c.e j) (D (c.e i) c.X) c.z) (c.E m) = 0 :=
    (h.sym _ _).trans (h.graph2 _ _ _)
  have ht (a b : Fin n) :
      c.B (D (c.e a) (D (c.e j) (D (c.e i) c.X)) c.z) (c.E b) = 0 :=
    (h.sym _ _).trans (h.graph3 _ _ _ _)
  simp only [map_add,map_sum,map_smul,smul_eq_mul,ho,ht,mul_zero,
    Finset.sum_const_zero,add_zero,zero_add]
  rfl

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

/-- Difference between the two spatial second derivatives in Lemma 4.2. -/
theorem Frame.commutation (h : c.Frame) (i j k : Fin n) :
    D (c.e j) (D (c.e i) (c.A k k)) c.z =
      c.covDD c.A c.κ i j k +
      δ i j * (c.κ k - c.κ i) * (c.σ * c.κ k * c.κ i + c.K) := by
  have h₁ := h.dd_lower k k i j
  have h₂ := h.dd_lower i j k k
  rw [h.DDh,h.DDg,fourth h.Xreg (c.e j) (c.e i) (c.e k) (c.e k)] at h₁
  rw [h.DDh,h.DDg] at h₂
  rw [h.covDD_eq]
  simp only [h.acc_pair] at h₁ h₂
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k; ring
    · simp [δ,hik,Ne.symm hik] at h₁ h₂ ⊢
      linear_combination h₁ - h₂
  · by_cases hik : i = k
    · subst k
      simp [δ,hij,Ne.symm hij] at h₁ h₂ ⊢
      linear_combination h₁ - h₂
    · simp [δ,hij,Ne.symm hij,hik,Ne.symm hik] at h₁ h₂ ⊢
      linear_combination h₁ - h₂

end Chart

end ParabolicCurvature.Evolution
