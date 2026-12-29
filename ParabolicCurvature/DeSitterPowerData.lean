import ParabolicCurvature.EvolutionCurvedDeSitterGeometry
import ParabolicCurvature.DeSitterTest
import ParabolicCurvature.EvolutionGlobalPower

/-! # The uniform data estimates for Theorem 3.16 -/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution.Slab

open Real

variable {n : ℕ} {a b c q : ℝ} {ψ : Ambient (n+1) → ℝ} {F : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace DeSitterPower

/-- The support and the last coordinate of the future normal are equal.
The tangent directions are bounded in the ambient Euclidean norm. -/
def arguments (n : ℕ) (b : ℝ) : Set (Args (Ambient (n+1))) :=
  Icc 1 (cosh b) ×ˢ (Metric.closedBall 0 (1 + 2*cosh b) ×ˢ HyperbolicMotion.annulus n 0 b)

def evaluations (n : ℕ) (b : ℝ) : Set (Zone.Evaluation n) :=
  arguments n b ×ˢ Metric.closedBall 0 (1 + 2*cosh b)

theorem compact (n : ℕ) (b : ℝ) : IsCompact (evaluations n b) :=
  (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (HyperbolicMotion.compact n 0 b))).prod
    (isCompact_closedBall _ _)

theorem spacelike_bound {v : Ambient (n+1)} (hv : quad (-1) v v = 1)
    (ht : |axial v| ≤ cosh b) : v ∈ Metric.closedBall 0 (1 + 2*cosh b) := by
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _)
    (by linarith [cosh_pos b] : 0 ≤ 1 + 2 * cosh b)]
  rw [quad,real_inner_self_eq_norm_sq] at hv
  have hh : axial v ^ 2 ≤ cosh b ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  nlinarith only [hv,hh,cosh_pos b]

def angular (c : ℝ) (ψ : Ambient (n+1) → ℝ) (z : Ambient (n+1)) :=
  c * ψ (HyperbolicMotion.project (-1) z)

def datum (c q : ℝ) (ψ : Ambient (n+1) → ℝ) (p : Args (Ambient (n+1))) :=
  p.1 ^ (1-q) * angular c ψ p.2.2

theorem angular_reg (hc : 0 < c) (h : HyperbolicTest ψ q)
    {z : Ambient (n+1)} (hz : z ∈ futureUnit n) :
    0 < angular c ψ z ∧ ContDiffAt ℝ ∞ (angular c ψ) z := by
  have he : -1 * quad (-1) z z = 1 := by rw [hz.1]; norm_num
  have h₀ : 0 < ψ (HyperbolicMotion.project (-1) z) := by
    rw [HyperbolicMotion.project_eq he]
    exact h.positive _ hz
  have hs : ContDiffAt ℝ ∞ ψ (HyperbolicMotion.project (-1) z) := by
    rw [HyperbolicMotion.project_eq he]
    exact h.smooth _ hz
  exact ⟨mul_pos hc h₀,contDiffAt_const.mul
    (hs.comp z (f:=HyperbolicMotion.project (-1)) (HyperbolicMotion.project_smooth he))⟩

theorem datum_reg (hc : 0 < c) (h : HyperbolicTest ψ q)
    {p : Args (Ambient (n+1))} (hp : p ∈ arguments n b) :
    0 < datum c q ψ p ∧ ContDiffAt ℝ ∞ (datum c q ψ) p := by
  have hv : p.2.2 ∈ futureUnit n :=
    ⟨hp.2.2.1,(cosh_pos 0).trans_le hp.2.2.2.1⟩
  have hs := zero_lt_one.trans_le hp.1.1
  obtain ⟨h₁,h₂⟩ := angular_reg hc h hv
  exact ⟨mul_pos (rpow_pos_of_pos hs _) h₁,(contDiffAt_fst.rpow_const_of_ne hs.ne').mul
    (h₂.comp _ (f:=fun y : Args (Ambient (n+1)) ↦ y.2.2) contDiffAt_snd.snd)⟩

def linear (φ : SphericalDatum n) (p : Zone.Evaluation n) :=
  let D := fderiv ℝ φ p.1
  let H := fderiv ℝ (fderiv ℝ φ) p.1
  let x := ((0,p.2,0) : Args (Ambient (n+1)))
  let y := ((axial p.2,0,p.2) : Args (Ambient (n+1)))
  (-1:ℝ) * D (1,0,0) * axial p.1.2.1 - -1 * D (0,p.1.2.2,0) - 1 * D (0,0,p.1.2.1) +
    H x y + H y x

def constant (φ : SphericalDatum n) (p : Zone.Evaluation n) :=
  let y := ((axial p.2,0,p.2) : Args (Ambient (n+1)))
  fderiv ℝ (fderiv ℝ φ) p.1 y y - -1 * fderiv ℝ φ p.1 (1,0,0) * p.1.1

def drift (φ : SphericalDatum n) (p : Zone.Evaluation n) :=
  (-1:ℝ) * -axial p.2 * (fderiv ℝ φ p.1 (1,0,0) * axial p.2 +
    fderiv ℝ φ p.1 (0,0,p.2))

def majorant (φ : SphericalDatum n) (p : Zone.Evaluation n) :=
  max (max (φ p.1) (φ p.1)⁻¹) (max (max |linear φ p| (constant φ p)) |drift φ p|)

theorem coefficient_bounds (b : ℝ) (hc : 0 < c) (h : HyperbolicTest ψ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ evaluations n b, majorant (datum c q ψ) p ≤ C := by
  let φ := datum c q ψ
  obtain ⟨C,hC,hφ⟩ := compact_argument_bounds (a:=1) (b:=cosh b)
    (isCompact_closedBall (0 : Ambient (n+1)) (1 + 2*cosh b)) (HyperbolicMotion.compact n 0 b)
    (φ:=φ) (fun _ hp => (datum_reg hc h hp).2) (fun _ hp => (datum_reg hc h hp).1.ne')
  let g (p : Zone.Evaluation n) := max (max |linear φ p| (constant φ p)) |drift φ p|
  have hh : ContinuousOn g (evaluations n b) := by
    intro p hp
    obtain ⟨_,hs⟩ := datum_reg hc h hp.1
    have hv := hs.fderiv_right (m:=∞) (by simp)
    have hw := hv.fderiv_right (m:=∞) (by simp)
    have h₁ : ContinuousAt (fun z : Zone.Evaluation n ↦ fderiv ℝ φ z.1) p :=
      hv.continuousAt.comp continuousAt_fst
    have h₂ : ContinuousAt (fun z : Zone.Evaluation n ↦ fderiv ℝ (fderiv ℝ φ) z.1) p :=
      hw.continuousAt.comp continuousAt_fst
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun z : Zone.Evaluation n ↦
      max (max |linear φ z| (constant φ z)) |drift φ z|) p
    unfold linear constant drift axial
    dsimp only
    fun_prop
  obtain ⟨B,hB⟩ := (compact n b).bddAbove_image hh
  refine ⟨max C B,lt_max_of_lt_left (zero_lt_one.trans_le hC),fun p hp ↦ ?_⟩
  obtain ⟨hu,hv⟩ := hφ p.1 hp.1
  exact max_le (le_max_of_le_left (max_le ((le_abs_self _).trans hu) ((le_abs_self _).trans hv)))
    (le_max_of_le_right (hB ⟨p,hp,rfl⟩))

variable {M U : Type} [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {S : Slab M U (Ambient (n+1)) F}

theorem arguments_mem (d : S.DeSitter a b) (ha : 0 < a)
    (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b) (x : M) :
    args (S.radial x) (S.chart x).z ∈ arguments n b := by
  refine ⟨⟨d.support_ge x,d.support_le ha h₀ x⟩,
    spacelike_bound (d.base x) ?_,d.normal_unit x,?_⟩
  · change |axial ((S.chart x).X (S.chart x).z)| ≤ cosh b
    have hh := d.position x
    rw [abs_of_pos ((sinh_pos_iff.mpr ha).trans_le hh.1)]
    exact hh.2.trans (sinh_lt_cosh b).le
  change axial ((S.chart x).N (S.chart x).z) ∈ Icc (cosh 0) (cosh b)
  rw [← d.support_eq,cosh_zero]
  exact ⟨d.support_ge x,d.support_le ha h₀ x⟩

theorem evaluations_mem (d : S.DeSitter a b) (ha : 0 < a)
    (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b) (x : M) (i : Fin n) :
    (args (S.radial x) (S.chart x).z,(S.chart x).E i) ∈ evaluations n b := by
  refine ⟨arguments_mem d ha h₀ x,spacelike_bound (d.tangent_unit x i) ?_⟩
  rw [d.rho_eq]
  exact (d.rho_le x i).trans (d.support_le ha h₀ x)

omit [CompactSpace M] in
theorem linear_eq {φ : SphericalDatum n} (d : S.DeSitter a b)
    (hf : ∀ x, (S.datum x).φ = φ) (x : M) (i : Fin n) :
    (S.datum x).linearPart i =
      linear φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [Datum.linearPart,d.lorentzian,d.K,
    show (S.radial x).theta (S.chart x).z = _ from d.theta_eq x]
  simp only [linear,args,d.rho_eq,Datum.ds,D,Datum.dx,Datum.dn,Datum.H,hf]
  rfl

omit [CompactSpace M] in
theorem constant_eq {φ : SphericalDatum n} (d : S.DeSitter a b)
    (hf : ∀ x, (S.datum x).φ = φ) (x : M) (i : Fin n) :
    (S.datum x).constantPart i =
      constant φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [Datum.constantPart,d.lorentzian]
  simp only [constant,args,d.rho_eq,Datum.ds,D,Datum.yy,Datum.H,hf]
  rfl

omit [CompactSpace M] in
theorem drift_eq {φ : SphericalDatum n} (d : S.DeSitter a b)
    (hf : ∀ x, (S.datum x).φ = φ) (x : M) (i : Fin n) :
    D ((S.chart x).e i) (S.radial x).theta (S.chart x).z * (S.datum x).drift i =
      drift φ (args (S.radial x) (S.chart x).z,(S.chart x).E i) := by
  rw [d.tangent_derivative]
  simp only [drift,d.rho_eq,Datum.drift,Datum.ds,D,Datum.dn,hf]
  rfl

end DeSitterPower

/-- Uniformity in the compact time cylinder and the choice of local charts. -/
theorem deSitter_uniform (ha : 0 < a) (hab : a < b) (hc : 0 < c) (h : HyperbolicTest ψ q) :
    ∃ ℓ C : ℝ, 0 < ℓ ∧ 0 < C ∧
      ∀ {M U : Type} [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup U]
      [NormedSpace ℝ U] (S : Slab M U (Ambient (n+1)) F), S.DeSitter a b →
      (∀ x ∈ S.initial, S.support x ≤ cosh b) →
      (∀ x, (S.datum x).φ = fun p ↦ p.1 ^ (1-q) * (c * ψ (HyperbolicMotion.project (-1) p.2.2))) →
      (∀ x, (S.speed x).Φ = id) →
      S.PowerData q (fun z ↦ c * ψ (HyperbolicMotion.project (-1) z)) ℓ C ∧
        S.RadialData C (sinh a/2) (sinh b) := by
  obtain ⟨B,hB,hb⟩ := DeSitterPower.coefficient_bounds b hc h
  let C := max (max B (cosh b)) (n * B)
  have he : B ≤ C := le_max_of_le_left (le_max_left _ _)
  have hn : n * B ≤ C := le_max_right _ _
  have ht : cosh b ≤ C := le_max_of_le_left (le_max_right _ _)
  have hC := ((sinh_pos_iff.mpr (ha.trans hab)).trans (sinh_lt_cosh b)).trans_le ht
  refine ⟨B⁻¹,C,inv_pos.mpr hB,hC,?_⟩
  intro M U _ _ _ _ S d h₀ hf ho
  change ∀ x, (S.datum x).φ = DeSitterPower.datum c q ψ at hf
  have hw (x : M) : S.g x = DeSitterPower.datum c q ψ (args (S.radial x) (S.chart x).z) := by
    rw [g,Datum.value,Function.comp_apply,hf]
  have hv (x : M) : S.g x ≤ B ∧ (S.g x)⁻¹ ≤ B := by
    have hz : (0 : Ambient (n+1)) ∈ Metric.closedBall 0 (1 + 2*cosh b) := by
      rw [Metric.mem_closedBall,dist_self]
      linarith [cosh_pos b]
    have hm := hb (_,0) ⟨DeSitterPower.arguments_mem d ha h₀ x,hz⟩
    rw [hw]
    exact max_le_iff.mp (max_le_iff.mp hm).1
  have hD (x : M) (i : Fin n) :
      (|(S.datum x).linearPart i| ≤ B ∧ (S.datum x).constantPart i ≤ B) ∧
        |D ((S.chart x).e i) (S.radial x).theta (S.chart x).z * (S.datum x).drift i| ≤ B := by
    rw [DeSitterPower.linear_eq d hf,DeSitterPower.constant_eq d hf,DeSitterPower.drift_eq d hf]
    have hm := hb _ (DeSitterPower.evaluations_mem d ha h₀ x i)
    simp only [DeSitterPower.majorant,max_le_iff] at hm
    exact hm.2
  refine ⟨⟨ho,?_,?_,fun x ↦ (hv x).1.trans he,fun x i ↦ (hD x i).1.1.trans he,
    fun x i ↦ (hD x i).1.2.trans he⟩,?_,fun x ↦ (d.theta_mem x).2,?_,?_⟩
  · intro x
    have hν : (S.chart x).N (S.chart x).z ∈ futureUnit n := by
      refine ⟨d.normal_unit x,?_⟩
      rw [← d.support_eq]
      exact d.orientation x
    obtain ⟨hu,hr⟩ := DeSitterPower.angular_reg hc h hν
    exact ⟨fun p ↦ congrFun (hf x) p,hu,d.orientation x,hr⟩
  · intro x
    have hp : 0 < S.g x := by
      rw [hw]
      exact (DeSitterPower.datum_reg hc h (DeSitterPower.arguments_mem d ha h₀ x)).1
    exact (inv_le_comm₀ hB hp).mpr (hv x).2
  · intro x
    linarith only [(d.theta_mem x).1]
  · intro x
    rw [d.normal,abs_neg,abs_of_pos (d.orientation x)]
    exact (d.support_le ha h₀ x).trans ht
  intro x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ ↦ (hD x i).2)).trans ?_)
  simpa using hn


end ParabolicCurvature.Evolution.Slab
