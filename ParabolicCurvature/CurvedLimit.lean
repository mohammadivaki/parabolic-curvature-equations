import ParabolicCurvature.CurvedMotion

/-! # Smooth convergence of the parametrized graphs

At moving points on the compact sphere, each term of the higher chain
rule converges separately. Thus the convergence of radial functions
gives convergence of all derivatives of the embeddings.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Polar

open InnerProductSpace

variable {m : CurvedLaw} {I : Set ℝ} {w : ℝ → Ambient n → ℝ}
    {R : RadialEquation F m} {x : Directions n} {v : ℝ}


section Smooth

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {y : E} {p : ℕ → E} {g : E → V} {v : ℕ → E → V}
    {h : E → W} {z : ℕ → E → W}

structure Along (p : ℕ → E) (y : E) (v : ℕ → E → V) (g : E → V) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (v i) (p i)
  limit : ContDiffAt ℝ ∞ g y
  derivatives : ∀ j, Tendsto (fun i => iteratedFDeriv ℝ j (v i) (p i)) atTop
    (𝓝 (iteratedFDeriv ℝ j g y))

theorem Along.values (A : Along p y v g) : Tendsto (fun i => v i (p i)) atTop (𝓝 (g y)) := by
  have H := A.derivatives 0
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at H
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryFin0 ℝ E V).continuous.tendsto _).comp H

theorem Along.id (hp : Tendsto p atTop (𝓝 y)) :
    Along p y (fun _ => _root_.id) _root_.id :=
  ⟨fun _ => contDiffAt_id,contDiffAt_id,fun _ =>
    (contDiff_id.continuous_iteratedFDeriv (n:=∞) (by simp)).continuousAt.tendsto.comp hp⟩

theorem Along.pair (A : Along p y v g) (B : Along p y z h) :
    Along p y (fun i x => (v i x,z i x)) (fun x => (g x,h x)) := by
  refine ⟨fun i => (A.smooth i).prodMk (B.smooth i),A.limit.prodMk B.limit,?_⟩
  intro j
  simp only [iteratedFDeriv_prodMk (A.smooth _) (B.smooth _) (show (j:WithTop ℕ∞) ≤ ∞ by simp),
    iteratedFDeriv_prodMk A.limit B.limit (show (j:WithTop ℕ∞) ≤ ∞ by simp)]
  exact ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) V W).continuous.tendsto _).comp
    ((A.derivatives j).prodMk_nhds (B.derivatives j))

theorem Along.derivative (A : Along p y v g) :
    Along p y (fun i => fderiv ℝ (v i)) (fderiv ℝ g) := by
  refine ⟨fun i => (A.smooth i).fderiv_right (by simp),A.limit.fderiv_right (by simp),?_⟩
  intro j
  have H := A.derivatives (j+1)
  simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply] at H
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryRightEquiv' ℝ j E V).continuous.tendsto _).comp H

theorem Along.comp (A : Along p y v g) (Q : V → W)
    (hq : ∀ i, ContDiffAt ℝ ∞ Q (v i (p i))) (hl : ContDiffAt ℝ ∞ Q (g y)) :
    Along p y (fun i => Q ∘ v i) (Q ∘ g) := by
  refine ⟨fun i => (hq i).comp _ (A.smooth i),hl.comp _ A.limit,?_⟩
  intro j
  simp only [iteratedFDeriv_comp (hq _) (A.smooth _) (show (j:WithTop ℕ∞) ≤ ∞ by simp),
    iteratedFDeriv_comp hl A.limit (show (j:WithTop ℕ∞) ≤ ∞ by simp),
    FormalMultilinearSeries.taylorComp]
  apply tendsto_finsetSum
  intro c _
  have hh := (hl.continuousAt_iteratedFDeriv (k:=c.length) (by simp)).tendsto.comp A.values
  have hp : Tendsto (fun i k => iteratedFDeriv ℝ (c.partSize k) (v i) (p i)) atTop
      (𝓝 (fun k => iteratedFDeriv ℝ (c.partSize k) g y)) :=
    tendsto_pi_nhds.mpr fun k => A.derivatives _
  exact (((c.compAlongOrderedFinpartitionL ℝ E V W).continuous.tendsto _).comp hh).eval hp

theorem uniformly_of_along {f : ℝ → E → V} {K : Set E} (hc : IsCompact K)
    (ha : ∀ φ : ℕ → ℝ, (∀ i, 0 ≤ φ i) → Tendsto φ atTop atTop → ∀ p : ℕ → E,
      (∀ i, p i ∈ K) → ∀ y ∈ K, Tendsto p atTop (𝓝 y) → Along p y (f ∘ φ) g) (j : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (f t)) (iteratedFDeriv ℝ j g) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose r hr x hx hx' using fun i : ℕ => hn (i:ℝ)
  obtain ⟨y,hy,φ,hφ,hp⟩ := hc.tendsto_subseq hx
  have H := ha (r ∘ φ) (fun i => (Nat.cast_nonneg _).trans (hr (φ i)))
    ((tendsto_atTop_mono hr tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
    (x ∘ φ) (fun i => hx (φ i)) y hy hp
  have hh := ((H.limit.continuousAt_iteratedFDeriv (by simp)).tendsto.comp hp).dist
    (H.derivatives j)
  rw [dist_self] at hh
  obtain ⟨i,hi⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  exact (hx' (φ i)).not_gt hi

end Smooth

theorem radial_along (H : R.LongTime a b u s) (φ : ℕ → ℝ)
    (hφ : ∀ i, 0 ≤ φ i) (hlim : Tendsto φ atTop atTop)
    (p : ℕ → Ambient n) (hp : ∀ i, p i ∈ sphere (0 : Ambient n) 1) (y : Ambient n)
    (hy : y ∈ sphere (0 : Ambient n) 1) (hp' : Tendsto p atTop (𝓝 y)) :
    Along p y (u ∘ φ) s := by
  refine ⟨fun i => ?_,H.stationary.smooth ⟨y,hy⟩,?_⟩
  · have hT := add_pos_of_nonneg_of_pos (hφ i) one_pos
    exact (H.global _ hT).smooth (t:=φ i) ⟨hφ i,(lt_add_one _).le⟩ ⟨p i,hp i⟩
  intro j
  exact ((H.converges j).seq_tendstoUniformlyOn φ hlim).tendsto_comp
    ((H.stationary.smooth ⟨y,hy⟩).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hp',Eventually.of_forall hp⟩)

theorem graph_limit (H : R.LongTime a b u s) (Z : Geometry n m a b) (j : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (Z.graph (u t)))
      (iteratedFDeriv ℝ j (Z.graph s)) atTop (sphere (0 : Ambient n) 1) := by
  refine uniformly_of_along (f:=fun t => Z.graph (u t)) (isCompact_sphere _ _) ?_ j
  intro φ hφ hlim p hp y hy hp'
  have A := radial_along H φ hφ hlim p hp y hy hp'
  exact (A.pair (Along.id hp')).comp Z.chart
    (fun i => Z.smooth _ (H.height _ (hφ i) ⟨_,hp i⟩) ⟨_,hp i⟩)
    (Z.smooth _ (H.stationary.height ⟨_,hy⟩) ⟨_,hy⟩)

namespace Geometry

variable {Z : Geometry n m a b}

def normalJet (Z : Geometry n m a b) (p : (ℝ × Ambient n) × Ambient n) :=
  let v := Real.sqrt (Z.θ p.1.1 ^ 2 + m.σ * ⟪p.2,p.2⟫) / Z.θ p.1.1
  fderiv ℝ Z.chart p.1 (v⁻¹,(-m.σ / (v * Z.θ p.1.1^2)) • p.2)

theorem At.normalJet (h : Z.At s x) :
    ContDiffAt ℝ ∞ Z.normalJet ((s x.val,x.val),grad s x.val) := by
  let p := ((s x.val,x.val),grad s x.val)
  have hc := ((Z.smooth _ h.height x).fderiv_right (m:=∞) (by simp)).comp
    (f:=Prod.fst) p contDiffAt_fst
  have hθ := (Z.smoothθ _ h.height).comp (f:=fun a => a.1.1) p contDiffAt_fst.fst
  have hv := (((hθ.pow 2).add (contDiffAt_const.mul (contDiffAt_snd.inner ℝ contDiffAt_snd))).sqrt
    h.spacelike.ne').div hθ (Z.positive _ h.height).ne'
  exact hc.clm_apply ((hv.inv h.pos.ne').prodMk ((contDiffAt_const.div (hv.mul (hθ.pow 2))
    (mul_ne_zero h.pos.ne' (pow_ne_zero 2 (Z.positive _ h.height).ne'))).smul contDiffAt_snd))

theorem Tilt.regular (ht : Z.Tilt R) (hs : Newton.Smooth s)
    (hx : data s x.val ∈ R.Ω) (hr : s x.val ∈ Icc a b) : Z.At s x := by
  refine ⟨hr,hs x,?_⟩
  rw [ht s hs x hx hr]
  exact mul_pos (pow_pos (Z.positive _ hr) _) (pow_pos (R.tilt _ hx) _)

end Geometry

theorem normal_limit (H : R.LongTime a b u s) {Z : Geometry n m a b} (ht : Z.Tilt R) (j : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (Z.normal (u t)))
      (iteratedFDeriv ℝ j (Z.normal s)) atTop (sphere (0 : Ambient n) 1) := by
  refine uniformly_of_along (f:=fun t => Z.normal (u t)) (isCompact_sphere _ _) ?_ j
  intro φ hφ hlim p hp y hy hp'
  have A := radial_along H φ hφ hlim p hp y hy hp'
  have B := Along.id hp'
  let Q := fun p : Ambient n × (Ambient n →L[ℝ] ℝ) =>
    ⟪p.1,p.1⟫ • ((toDual ℝ (Ambient n)).symm p.2) - p.2 p.1 • p.1
  have hQ : ContDiff ℝ ∞ Q := by
    let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
    exact ((contDiff_fst.inner ℝ contDiff_fst).smul (L.contDiff.comp contDiff_snd)).sub
      ((contDiff_snd.clm_apply contDiff_fst).smul contDiff_fst)
  have C := (B.pair A.derivative).comp Q (fun _ => hQ.contDiffAt) hQ.contDiffAt
  have hs (i : ℕ) : Newton.Smooth (u (φ i)) := by
    have hT := add_pos_of_nonneg_of_pos (hφ i) one_pos
    exact (H.global _ hT).smooth (t:=φ i) ⟨hφ i,(lt_add_one _).le⟩
  exact ((A.pair B).pair C).comp Z.normalJet
    (fun i => (ht.regular (x:=⟨_,hp i⟩) (hs i)
      (RadialEquation.data_mem H.global (hφ i) _) (H.height _ (hφ i) _)).normalJet)
    (ht.regular (x:=⟨_,hy⟩) H.stationary.smooth (H.stationary.admissible _) (H.stationary.height _)
      ).normalJet

end Polar

end ParabolicCurvature.Analysis
