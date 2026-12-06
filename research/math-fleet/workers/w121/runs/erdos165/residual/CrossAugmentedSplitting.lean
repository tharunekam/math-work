import RamseySignedPartialSplitting

namespace Erdos165.CrossAugmentedSplitting

open Erdos165.SignedPartialSplitting

variable {V : Type*} [DecidableEq V]

/-- All disjoint-neighborhood opposite-label pairs are joined. Outside
vertices retain the base relation. The bit c(x,u) is the forbidden label
at x for the exterior vertex u. -/
def augRel (E : V → V → Prop) (X : Finset V) (c : V → V → Bool)
    (p q : V × Bool) : Prop :=
  if p.1 ∈ X then
    if q.1 ∈ X then
      p.2 ≠ q.2 ∧ ¬ ∃ z, z ∉ X ∧ E p.1 z ∧ E q.1 z ∧
        p.2 = c p.1 z ∧ q.2 = c q.1 z
    else E p.1 q.1 ∧ p.2 = c p.1 q.1
  else
    if q.1 ∈ X then E q.1 p.1 ∧ q.2 = c q.1 p.1
    else E p.1 q.1

theorem aug_symm (E : V → V → Prop) (X : Finset V) (c : V → V → Bool)
    (hE : TriangleFree E) : ∀ p q, augRel E X c p q → augRel E X c q p := by
  intro p q h
  by_cases hp : p.1 ∈ X <;> by_cases hq : q.1 ∈ X
  · simp only [augRel, hp, hq, if_true] at h ⊢
    refine ⟨Ne.symm h.1, ?_⟩
    rintro ⟨z,hz,hqz,hpz,hql,hpl⟩
    exact h.2 ⟨z,hz,hpz,hqz,hpl,hql⟩
  · simpa [augRel,hp,hq] using h
  · simpa [augRel,hp,hq] using h
  · have he : E p.1 q.1 := by simpa [augRel,hp,hq] using h
    simpa [augRel,hp,hq] using hE.symm _ _ he

/-- This augmentation is triangle-free even for arbitrary X, since its
induced copy relation is bipartite and cross edges exclude common neighbors. -/
theorem aug_triangleFree (E : V → V → Prop) (X : Finset V) (c : V → V → Bool)
    (hE : TriangleFree E) : TriangleFree (augRel E X c) := by
  constructor
  · exact aug_symm E X c hE
  · intro p h
    by_cases hp : p.1 ∈ X
    · simp [augRel,hp] at h
    · exact hE.irrefl _ (by simpa [augRel,hp] using h)
  · intro p q r hpq hqr hrp
    by_cases hp : p.1 ∈ X <;> by_cases hq : q.1 ∈ X <;> by_cases hr : r.1 ∈ X
    all_goals simp only [augRel,hp,hq,hr,if_true,if_false] at hpq hqr hrp
    · have h1 := hpq.1
      have h2 := hqr.1
      have h3 := hrp.1
      have hbool : ∀ a b d : Bool, a ≠ b → b ≠ d → d ≠ a → False := by decide
      exact hbool p.2 q.2 r.2 h1 h2 h3
    · exact hpq.2 ⟨r.1,hr,hrp.1,hqr.1,hrp.2,hqr.2⟩
    · exact hrp.2 ⟨q.1,hq,hqr.1,hpq.1,hqr.2,hpq.2⟩
    · exact hE.noTriangle _ _ _ hpq.1 hqr (hE.symm _ _ hrp.1)
    · exact hqr.2 ⟨p.1,hp,hpq.1,hrp.1,hpq.2,hrp.2⟩
    · exact hE.noTriangle _ _ _ hqr.1 hrp (hE.symm _ _ hpq.1)
    · exact hE.noTriangle _ _ _ hrp.1 hpq (hE.symm _ _ hqr.1)
    · exact hE.noTriangle _ _ _ hpq hqr hrp

theorem fiber_edge (E : V → V → Prop) (X : Finset V) (c : V → V → Bool)
    (p q : V × Bool) (hp : p.1 ∈ X) (he : p.1 = q.1) (hl : p.2 ≠ q.2) :
    augRel E X c p q := by
  have hq : q.1 ∈ X := he ▸ hp
  simp only [augRel,hp,hq,if_true]
  refine ⟨hl,?_⟩
  rintro ⟨z,_,_,_,hpl,hql⟩
  apply hl
  calc
    p.2 = c p.1 z := hpl
    _ = c q.1 z := by rw [he]
    _ = q.2 := hql.symm

theorem aug_projection_inj (E : V → V → Prop) (X : Finset V) (c : V → V → Bool)
    (W Y : Finset V) (D : Finset (V × Bool))
    (hD : D ⊆ splitVertices W X Y) (hi : Independent (augRel E X c) D) :
    Set.InjOn Prod.fst (↑D : Set (V × Bool)) := by
  classical
  intro p hp q hq he
  have hpD : p ∈ D := hp
  have hqD : q ∈ D := hq
  by_cases hl : p.2 = q.2
  · exact Prod.ext he hl
  · have hx : p.1 ∈ X := by
      by_contra hn
      have hqn : q.1 ∉ X := by rw [← he]; exact hn
      exact hl ((unsplit_label W X Y (hD hpD) hn).trans
        (unsplit_label W X Y (hD hqD) hqn).symm)
    exact False.elim (hi p hpD q hqD (fiber_edge E X c p q hx he hl))

theorem aug_unsplit_independent (E : V → V → Prop) (X : Finset V)
    (c : V → V → Bool) (D : Finset (V × Bool))
    (hi : Independent (augRel E X c) D) :
    Independent E (D.image Prod.fst \ X) := by
  classical
  intro u hu v hv he
  obtain ⟨p,hp,hpu⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1
  obtain ⟨q,hq,hqv⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
  have hpX : p.1 ∉ X := by rw [hpu]; exact (Finset.mem_sdiff.mp hu).2
  have hqX : q.1 ∉ X := by rw [hqv]; exact (Finset.mem_sdiff.mp hv).2
  apply hi p hp q hq
  simp only [augRel,hpX,hqX,if_false]
  rw [hpu,hqv]
  exact he

/-- With coordinated exterior labels every opposite-label pair of split
copies is adjacent. Thus any independent set has uniform split label. -/
theorem global_uniform (E : V → V → Prop) (X : Finset V) (c : V → Bool)
    (D : Finset (V × Bool))
    (hi : Independent (augRel E X (fun _ u => c u)) D)
    {p q : V × Bool} (hp : p ∈ D) (hq : q ∈ D)
    (hpX : p.1 ∈ X) (hqX : q.1 ∈ X) : p.2 = q.2 := by
  by_contra h
  apply hi p hp q hq
  simp only [augRel,hpX,hqX,if_true]
  refine ⟨h,?_⟩
  rintro ⟨z,_,_,_,hpc,hqc⟩
  exact h (hpc.trans hqc.symm)

/-- All exterior vertices incident to selected split vertices avoid one
common label (equivalently, their nonempty trace is monochromatic). -/
def Compatible (E : V → V → Prop) (X : Finset V) (c : V → Bool)
    (I : Finset V) (i : Bool) : Prop :=
  ∀ x ∈ I, x ∈ X → ∀ u ∈ I, u ∉ X → E x u → c u ≠ i

theorem global_projection (E : V → V → Prop) (X : Finset V) (c : V → Bool)
    (W Y : Finset V) (D : Finset (V × Bool))
    (hX : X ⊆ W \ Y) (hD : D ⊆ splitVertices W X Y)
    (hi : Independent (augRel E X (fun _ u => c u)) D) :
    ∃ I ⊆ W \ Y, Independent E (I \ X) ∧ I.card = D.card ∧
      ∃ i : Bool, Compatible E X c I i := by
  classical
  let I := D.image Prod.fst
  have hI : I ⊆ W \ Y := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact projection_mem W X Y hX (hD hp)
  have hc : I.card = D.card := by
    unfold I
    exact Finset.card_image_of_injOn (aug_projection_inj E X (fun _ u => c u) W Y D hD hi)
  refine ⟨I,hI,aug_unsplit_independent E X (fun _ u => c u) D hi,hc,?_⟩
  by_cases hex : ∃ p ∈ D, p.1 ∈ X
  · obtain ⟨p₀,hp₀,hp₀X⟩ := hex
    refine ⟨p₀.2,?_⟩
    intro x hx hxX u hu huX he hcol
    obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,hqu⟩ := Finset.mem_image.mp hu
    have hpX : p.1 ∈ X := by rw [hpx]; exact hxX
    have hqX : q.1 ∉ X := by rw [hqu]; exact huX
    have hl := global_uniform E X c D hi hp hp₀ hpX hp₀X
    apply hi p hp q hq
    simp only [augRel,hpX,hqX,if_true,if_false]
    refine ⟨?_,?_⟩
    · rw [hpx,hqu]; exact he
    · rw [hqu]; exact hl.trans hcol.symm
  · refine ⟨false,?_⟩
    intro x hx hxX u hu huX he hcol
    obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
    exact hex ⟨p,hp,by rw [hpx]; exact hxX⟩

theorem global_lift (E : V → V → Prop) (X : Finset V) (c : V → Bool)
    (W Y I : Finset V) (i : Bool) (hI : I ⊆ W \ Y)
    (hIo : Independent E (I \ X)) (hc : Compatible E X c I i) :
    ∃ D ⊆ splitVertices W X Y, Independent (augRel E X (fun _ u => c u)) D ∧
      D.card = I.card := by
  classical
  let f : V → V × Bool := fun x => (x, if x ∈ X then i else false)
  let D := I.image f
  have hD : D ⊆ splitVertices W X Y := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    change (x, if x ∈ X then i else false) ∈ splitVertices W X Y
    by_cases hxX : x ∈ X
    · rw [if_pos hxX]
      cases i
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hI hx,rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hxX,rfl⟩))
    · rw [if_neg hxX]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hI hx,rfl⟩))
  have hDi : Independent (augRel E X (fun _ u => c u)) D := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    change ¬ augRel E X (fun _ u => c u)
      (x, if x ∈ X then i else false) (y, if y ∈ X then i else false)
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · simp [augRel,hxX,hyX]
    · simp only [augRel,hxX,hyX,if_true,if_false]
      exact fun h => hc x hx hxX y hy hyX h.1 h.2.symm
    · simp only [augRel,hxX,hyX,if_true,if_false]
      exact fun h => hc y hy hyX x hx hxX h.1 h.2.symm
    · simp only [augRel,hxX,hyX,if_true,if_false]
      exact hIo x (Finset.mem_sdiff.mpr ⟨hx,hxX⟩)
        y (Finset.mem_sdiff.mpr ⟨hy,hyX⟩)
  refine ⟨D,hD,hDi,?_⟩
  unfold D
  exact Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h)

/-- Exact coordinated augmented rank criterion, with no extremal assumption. -/
theorem global_rankLE_iff (E : V → V → Prop) (X : Finset V) (c : V → Bool)
    (W Y : Finset V) (a : ℕ) (hX : X ⊆ W \ Y) :
    RankLE (augRel E X (fun _ u => c u)) (splitVertices W X Y) a ↔
      ∀ I ⊆ W \ Y, Independent E (I \ X) →
        ∀ i : Bool, Compatible E X c I i → I.card ≤ a := by
  constructor
  · intro h I hI hi i hc
    obtain ⟨D,hD,hDi,hcard⟩ := global_lift E X c W Y I i hI hi hc
    have hb := h D hD hDi
    omega
  · intro h D hD hi
    obtain ⟨I,hI,hIo,hcard,i,hc⟩ := global_projection E X c W Y D hX hD hi
    have hb := h I hI hIo i hc
    omega

/-- An oversized projected witness has nonempty exterior trace whenever
the original split set is independent and the base rank is at most a. -/
theorem nonempty_trace (E : V → V → Prop) (X W I : Finset V) (a : ℕ)
    (hE : TriangleFree E) (hXi : Independent E X) (hbase : RankLE E W a)
    (hI : I ⊆ W) (hIo : Independent E (I \ X)) (hlarge : a < I.card) :
    ∃ x ∈ I, x ∈ X ∧ ∃ u ∈ I, u ∉ X ∧ E x u := by
  by_contra hn
  have hi : Independent E I := by
    intro u hu v hv he
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · exact hXi u huX v hvX he
    · exact hn ⟨u,hu,huX,v,hv,hvX,he⟩
    · exact hn ⟨v,hv,hvX,u,hu,huX,hE.symm _ _ he⟩
    · exact hIo u (Finset.mem_sdiff.mpr ⟨hu,huX⟩)
        v (Finset.mem_sdiff.mpr ⟨hv,hvX⟩) he
  exact (Nat.not_lt_of_ge (hbase I hI hi)) hlarge

theorem oversized_global_witness (E : V → V → Prop) (X W Y : Finset V)
    (c : V → Bool) (a n : ℕ) (hE : TriangleFree E) (hX : X ⊆ W \ Y)
    (hXi : Independent E X) (hbase : RankLE E (W \ Y) a)
    (horder : ∀ (R : (V × Bool) → (V × Bool) → Prop)
      (T : Finset (V × Bool)), TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < (W \ Y).card + X.card) :
    ∃ I ⊆ W \ Y, Independent E (I \ X) ∧ a < I.card ∧
      (∃ x ∈ I, x ∈ X ∧ ∃ u ∈ I, u ∉ X ∧ E x u) ∧
      ∃ i : Bool, Compatible E X c I i := by
  classical
  have hr : ¬ RankLE (augRel E X (fun _ u => c u)) (splitVertices W X Y) a := by
    intro h
    have hb := horder _ _ (aug_triangleFree E X (fun _ u => c u) hE) h
    rw [splitVertices_card] at hb
    omega
  by_contra hn
  apply hr
  apply (global_rankLE_iff E X c W Y a hX).mpr
  intro I hI hIo i hc
  by_contra hle
  have hlarge : a < I.card := by omega
  exact hn ⟨I,hI,hIo,hlarge,nonempty_trace E X (W \ Y) I a hE hXi hbase hI hIo hlarge,i,hc⟩

end Erdos165.CrossAugmentedSplitting

#print axioms Erdos165.CrossAugmentedSplitting.aug_symm
#print axioms Erdos165.CrossAugmentedSplitting.aug_triangleFree
#print axioms Erdos165.CrossAugmentedSplitting.fiber_edge
#print axioms Erdos165.CrossAugmentedSplitting.aug_projection_inj
#print axioms Erdos165.CrossAugmentedSplitting.aug_unsplit_independent
#print axioms Erdos165.CrossAugmentedSplitting.global_uniform
#print axioms Erdos165.CrossAugmentedSplitting.global_projection
#print axioms Erdos165.CrossAugmentedSplitting.global_lift
#print axioms Erdos165.CrossAugmentedSplitting.global_rankLE_iff
#print axioms Erdos165.CrossAugmentedSplitting.nonempty_trace
#print axioms Erdos165.CrossAugmentedSplitting.oversized_global_witness
