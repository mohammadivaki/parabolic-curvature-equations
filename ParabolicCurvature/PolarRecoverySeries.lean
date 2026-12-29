import ParabolicCurvature.CurvedDual

/-! # Recovering derivatives from a smooth change of angular coordinates -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar.Recovery

open OrderedFinpartition

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Type} [TopologicalSpace P] {S : Set P}

/-- Only the partition into singletons involves the top derivative. -/
private theorem top_unique (n : ℕ) (c d : OrderedFinpartition n)
    (hc : c.length = n) (hd : d.length = n) : c = d := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨⟨c,i⟩,rfl⟩ := (extendEquiv n).surjective c
    obtain ⟨⟨d,j⟩,rfl⟩ := (extendEquiv n).surjective d
    cases i with
    | some i =>
      change c.length = n+1 at hc
      have := c.length_le
      omega
    | none =>
      cases j with
      | some j =>
        change d.length = n+1 at hd
        have := d.length_le
        omega
      | none =>
        change c.length + 1 = n+1 at hc
        change d.length + 1 = n+1 at hd
        rw [ih c d (Nat.succ.inj hc) (Nat.succ.inj hd)]

private theorem length_lt {n : ℕ} (c : OrderedFinpartition n)
    (hc : c ∈ Finset.univ.erase (atomic n)) : c.length < n :=
  lt_of_le_of_ne c.length_le fun he =>
    (Finset.mem_erase.mp hc).1 (top_unique n c (atomic n) he rfl)

theorem block_continuous {n : ℕ} (c : OrderedFinpartition n)
    {q : P → F [×c.length]→L[ℝ] G} (hq : ContinuousOn q S)
    {p : P → ∀ i, E [×c.partSize i]→L[ℝ] F} (hp : ∀ i, ContinuousOn (fun x => p x i) S) :
    ContinuousOn (fun x => c.compAlongOrderedFinpartition (q x) (p x)) S :=
  ((c.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp_continuousOn hq).eval
    (continuousOn_pi.mpr hp)

theorem taylor_continuous {q : P → FormalMultilinearSeries ℝ F G}
    {p : P → FormalMultilinearSeries ℝ E F}
    (hq : ∀ j, ContinuousOn (fun x => q x j) S) (hp : ∀ j, ContinuousOn (fun x => p x j) S)
    (j : ℕ) : ContinuousOn (fun x => (q x).taylorComp (p x) j) S := by
  unfold FormalMultilinearSeries.taylorComp
  exact continuousOn_finsetSum _ fun c _ => block_continuous c (hq _) (fun i => hp _)

theorem reindex_continuous {n : ℕ} {q : P → F [×n]→L[ℝ] G} {J : P → E →L[ℝ] F}
    (hq : ContinuousOn q S) (hJ : ContinuousOn J S) :
    ContinuousOn (fun x => (q x).compContinuousLinearMap (fun _ => J x)) S := by
  let L := (continuousMultilinearCurryFin1 ℝ E F).symm
  have hh := block_continuous (E:=E) (atomic n) (q:=q) hq
    (p:=fun x _ => L (J x)) (fun _ => L.continuous.comp_continuousOn hJ)
  exact hh

theorem recover_series {X : P → FormalMultilinearSeries ℝ E E}
    {T : P → FormalMultilinearSeries ℝ E G} {J : P → E →L[ℝ] E}
    (hX : ∀ j, ContinuousOn (fun x => X x j) S)
    (hT : ∀ j, ContinuousOn (fun x => T x j) S)
    (hJ : ContinuousOn J S) (j : ℕ) :
    ∃ R : P → E [×j]→L[ℝ] G, ContinuousOn R S ∧
      ∀ p : P, ∀ q : FormalMultilinearSeries ℝ E G,
        q.taylorComp (X p) = T p → (∀ v, X p 1 (fun _ => J p v) = v) → R p = q j := by
  classical
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let q₀ : P → FormalMultilinearSeries ℝ E G :=
      fun x i => if hi : i < j then (ih i hi).choose x else 0
    have hc (i) : ContinuousOn (fun x => q₀ x i) S := by
      by_cases hi : i < j
      · simp only [q₀,dite_eq_left hi]
        exact (ih i hi).choose_spec.1
      simp only [q₀,dite_eq_right hi]
      exact continuousOn_const
    let B : P → E [×j]→L[ℝ] G := fun x =>
      ∑ c ∈ Finset.univ.erase (atomic j), (q₀ x).compAlongOrderedFinpartition (X x) c
    have hb : ContinuousOn B S :=
      continuousOn_finsetSum _ fun c _ => block_continuous c (hc _) (fun i => hX _)
    refine ⟨fun x => (T x j - B x).compContinuousLinearMap (fun _ => J x),
      reindex_continuous ((hT j).sub hb) hJ,?_⟩
    intro p q he hv
    have he' : T p j - B p = q.compAlongOrderedFinpartition (X p) (atomic j) := by
      rw [← he,sub_eq_iff_eq_add,FormalMultilinearSeries.taylorComp,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (atomic j))]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hl := length_lt c hc
      have hh : q₀ p c.length = q c.length := by
        simp only [q₀,dite_eq_left hl]
        exact (ih c.length hl).choose_spec.2 p q he hv
      rw [FormalMultilinearSeries.compAlongOrderedFinpartition,
        FormalMultilinearSeries.compAlongOrderedFinpartition,hh]
    dsimp only
    rw [he']
    ext v
    change q j (fun i => X p 1 (fun _ => J p (v i))) = q j v
    simp only [hv]

end ParabolicCurvature.Analysis.Polar.Recovery
