import ParabolicCurvature.EvolutionCurvedData
import ParabolicCurvature.EvolutionContinuation

/-! # The estimates of Theorem 3.2 on the sphere and hyperbolic space -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere

variable {n : ℕ} {a b C ε : ℝ} {F : (Fin n → ℝ) → ℝ}

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {φ : SphericalDatum n}

variable {Z : Zone n}

/-- The inner geodesic sphere and the lower barrier inequality. -/
structure InnerSlice (F : (Fin n → ℝ) → ℝ) (Z : Zone n) (φ : SphericalDatum n) where
  point : Ambient n → Ambient (n+1)
  normal : Ambient n → Ambient (n+1)
  curvature : ℝ
  positive : 0 < curvature
  radial : ∀ u : Directions n,
    RoundSphere.radial (point u.val) = Z.m • normal u.val
  lower : ∀ u : Directions n,
    -(F (fun _ => curvature))⁻¹ ≤ φ (Z.m,point u.val,normal u.val)

namespace Slab

variable {S : Slab M U (Ambient (n+1)) F}

/-- The initial slice can be parametrized arbitrarily. -/
def Starts (S : Slab M U (Ambient (n+1)) F) (A : InnerSlice F Z φ) : Prop :=
  ∀ x ∈ S.initial, (∃ u : Directions n,
    (S.chart x).X (S.chart x).z = A.point u.val ∧
    (S.chart x).N (S.chart x).z = A.normal u.val) ∧
    ∀ i, S.κ x i = A.curvature

theorem Curved.initial (h : S.Curved Z φ) (A : InnerSlice F Z φ)
    (hi : S.Starts A) (x : M) (hx : x ∈ S.initial) :
    S.support x = Z.m ∧ 0 ≤ S.speedValue x := by
  obtain ⟨⟨u,hu,hv⟩,hκ⟩ := hi x hx
  have hw : (S.radial x).W (S.chart x).z = Z.m • (S.chart x).N (S.chart x).z := by
    rw [Chart.Radial.W,h.origin,h.north,add_comm (-((pole n).val)),← sub_eq_add_neg,
      show (S.radial x).theta (S.chart x).z = _ from h.theta_eq x,hu,hv]
    exact A.radial u
  have hs : S.support x = Z.m := by
    rw [support,Chart.Radial.s,hw,map_smul,app_smul,(S.frame x).unit.self_of_nhds,
      h.riemannian,one_mul,mul_one]
  refine ⟨hs,?_⟩
  rw [speedValue,velocity,Curvature.speed,Function.comp_apply,h.outer,S.value,funext hκ]
  change 0 ≤ S.g x - _
  rw [h.value,args,show (S.radial x).s (S.chart x).z = Z.m from hs,hu,hv]
  exact sub_nonneg.mpr (A.lower u)

/-- First apply (5.2), then use the vanishing of the inverse curvature
function on the boundary of the positive cone. -/
theorem round_estimate_3_2_curved (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (h₃ : Z.K = 1 → Assumption31iii F) (hp : Z.Data φ) (A : InnerSlice F Z φ) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient (n+1)) F),
      T.Curved Z φ → Timed T → T.Starts A →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L := by
  obtain ⟨ε,hε,he⟩ := hp.uniform_strict
  obtain ⟨C,hC,hb⟩ := hp.uniform
  let E := max C (max Z.H (n*C))
  have hE : C ≤ E := le_max_left _ _
  let B : ℝ := n * A.curvature⁻¹
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr A.positive.le)
  let R := traceLimit n B ε E
  let Q := weightedLimit n B ε E n (Z.l/2) Z.L
  have hd := half_pos Z.north
  have hr : 0 < R := traceLimit_pos _ _ _ _
  have hq : 0 < Q := weightedLimit_pos _ _ _ _ _ hd Z.top
  have ht := lt_min (inv_pos.mpr hr) (inv_pos.mpr hq)
  obtain ⟨L,hL,hup⟩ := h₂.upper_curvature h₁ ht (one_pos.trans_le hC)
  refine ⟨_,L,ht,hL,?_⟩
  intro W D _ _ _ _ T h ht' hi
  obtain ⟨had,hrad,hF⟩ := h.estimates ht' h₁ hp (fun x hx => (h.initial A hi x hx).1)
    (fun x hx => (h.initial A hi x hx).2) he hb E hE
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have h₀ : ∀ x ∈ T.initial, T.B x ≤ B := by
    intro x hx
    simp [B,T.B_eq,(hi x hx).2]
  have hl (x : W) (i : Fin n) : min R⁻¹ Q⁻¹ ≤ T.κ x i := by
    rcases Z.sign with hs|hs
    · exact (min_le_right _ _).trans (T.lemma_5_2_sphere h₁ (h₃ hs)
        (fun y => (h.K y).trans hs) h.riemannian hε (hC.trans hE) hB hd had hrad h₀ x i)
    exact (min_le_left _ _).trans (T.lemma_5_2_nonpos h₁ h₂
      (fun y => by rw [h.K,hs]; norm_num) h.riemannian hε
      (zero_le_one.trans (hC.trans hE)) had h₀ x i)
  exact fun x i => ⟨hl x i,hup _ (hl x) (hF x) i⟩

end Slab

/-- On each closed subinterval of strict convexity the motion admits
principal graph coordinates. -/
def CurvedCharts (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : InnerSlice F Z φ) (t : ℝ) (κ : ℝ → M → Fin n → ℝ) : Prop :=
  ∃ S : Slab (Icc (0:ℝ) t × M) D (Ambient (n+1)) F,
    S.Curved Z φ ∧ Nonempty (Slab.Timed S) ∧ S.Starts A ∧ ∀ z, S.κ z = κ z.1 z.2

theorem curved_strict (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (h₃ : Z.K = 1 → Assumption31iii F) (hp : Z.Data φ) (A : InnerSlice F Z φ) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (R : ℝ) (κ : ℝ → W → Fin n → ℝ),
      ContinuousOn (fun z : ℝ × W × Fin n => κ z.1 z.2.1 z.2.2) (Icc 0 R ×ˢ univ) →
      (∀ x i, κ 0 x i = A.curvature) →
      (∀ t ∈ Icc 0 R, (∀ s ∈ Icc 0 t, ∀ x, κ s x ∈ gammaPlus n) →
        CurvedCharts D A t κ) →
      ∀ t ∈ Icc 0 R, ∀ x i, ℓ ≤ κ t x i ∧ κ t x i ≤ L := by
  obtain ⟨l,L,hl,hL,hest⟩ := Slab.round_estimate_3_2_curved h₁ h₂ h₃ hp A
  refine ⟨l,L,hl,hL,?_⟩
  intro W D _ _ _ _ R κ hc h₀ h
  have he (t) (ht : t ∈ Icc 0 R) (hu : ∀ s ∈ Icc 0 t, ∀ x, κ s x ∈ gammaPlus n)
      (x i) : l ≤ κ t x i ∧ κ t x i ≤ L := by
    obtain ⟨S,hS,⟨hs⟩,hi,hκ⟩ := h t ht hu
    have hv := hest S hS hs hi (⟨t,ht.1,le_rfl⟩,x) i
    rwa [hκ] at hv
  have hm := strict_preserved (κ:=fun s z => κ s z.1 z.2) hl hc
    (fun z => by rw [h₀]; exact A.positive)
    (fun t ht hu z => (he t ht (fun s hs x i => hu s hs (x,i)) z.1 z.2).1)
  exact fun t ht => he t ht fun s hs x i => hl.trans_le
    (hm _ ⟨hs.1,hs.2.trans ht.2⟩ (x,i))

end ParabolicCurvature.Evolution
