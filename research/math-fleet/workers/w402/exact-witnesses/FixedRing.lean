import RowCertificate

namespace W402.FixedRing

open SimpleGraph

/-- A row for a graph whose enumeration already contains every vertex. -/
inductive Action where
  | earlier (index permutation : ℕ)
  | cycle (path : List ℕ)
  deriving Inhabited

structure Row where
  chords : EdgeList
  pivot : ℕ
  seen : List ℕ
  actions : List Action
  deriving Inhabited

def quota (marked vertex : ℕ) : ℕ := if vertex < marked then 2 else 3

def consecutive (length : ℕ) : EdgeList :=
  (List.range length).map fun i => (i, (i+1) % length)

def Holds {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList) : Prop :=
  ∀ e ∈ E, G.Adj (f e.1) (f e.2)

private theorem bit_of_holds {V : Type*} {G : SimpleGraph V} {f : ℕ → V}
    {E : EdgeList} (h : Holds G f E) {u v : ℕ} (edge : edgeBit E u v = true) :
    G.Adj (f u) (f v) := by
  have either : (u,v) ∈ E ∨ (v,u) ∈ E := by simpa [edgeBit] using edge
  rcases either with first | second
  · exact h _ first
  · exact (h _ second).symm

/-- The permutation preserves the exceptional labels and the edges of the reference cycle. -/
def permOK (n marked : ℕ) (base : EdgeList) (p : ℕ → ℕ) : Bool :=
  decide ((∀ i : Fin n, p i.val < n ∧ (i.val < marked ↔ p i.val < marked)) ∧
    (∀ i j : Fin n, p i.val = p j.val → i = j) ∧
    (∀ j : Fin n, ∃ i : Fin n, p i.val = j.val)) &&
  base.all fun e => edgeBit base (p e.1) (p e.2)

def actionOK (db : ℕ → Row) (perms : ℕ → ℕ → ℕ) (total idx n : ℕ) (E : EdgeList)
    (u v : ℕ) : Action → Bool
  | .cycle path => closed n E u v path && decide (path.length = 4 ∨ path.length = 8)
  | .earlier i k => decide (i < idx ∧ k < total) &&
      (db i).chords.all fun e => edgeBit E (perms k e.1) (perms k e.2)

def rowOK (n marked : ℕ) (base : EdgeList) (db : ℕ → Row) (perms : ℕ → ℕ → ℕ)
    (total idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < n ∧ r.seen.length < quota marked r.pivot) &&
    (List.range n).all fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      actionOK db perms total idx n ((r.pivot,j) :: (r.chords ++ base)) r.pivot j
        (r.actions[j]?.getD (.earlier idx 0))

private theorem cycle_holds {V : Type*} {G : SimpleGraph V} {f : ℕ → V} {n : ℕ}
    {E : EdgeList} (holds : Holds G f E)
    (inj : ∀ i < n, ∀ j < n, f i = f j → i = j) {u v : ℕ} (p : List ℕ)
    (valid : closed n E u v p = true) : cycleGraph p.length ⊑ G := by
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨len, distinct⟩, bound⟩, chain⟩, first⟩, last⟩, endEdge⟩ := valid
  have nonempty : p ≠ [] := by intro eq; simp [eq] at len
  have hfirst : p.head nonempty = u := by simpa [List.head?_eq_some_head nonempty] using first
  have hlast : p.getLast nonempty = v := by simpa [List.getLast?_eq_some_getLast nonempty] using last
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro i j hi hj ne eq
    exact ne (inj i (bound _ hi) j (bound _ hj) eq)
  have cycle := cycle_of_ring G (p.map f) (by rw [List.length_map]; omega) mapped
    ((List.isChain_map f).mpr (chain.imp (fun _ _ e => bit_of_holds holds e)))
    (fun hne => by simpa only [List.getLast_map, List.head_map, hfirst, hlast] using bit_of_holds holds endEdge)
  rw [List.length_map] at cycle
  exact cycle

/-- Cover every permitted next edge using either a shorter dyadic cycle or an earlier embedded row. -/
theorem checked_rows {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n marked : ℕ} (base : EdgeList) (db : ℕ → Row) (perms : ℕ → ℕ → ℕ) (total count : ℕ)
    (permutations : ∀ k : Fin total, permOK n marked base (perms k.val) = true)
    (verified : ∀ i : Fin count, rowOK n marked base db perms total i.val = true)
    (noFour : ¬ cycleGraph 4 ⊑ G) (noEight : ¬ cycleGraph 8 ⊑ G) :
    ∀ i < count, ∀ f : ℕ → V,
      (∀ w, ∃ j < n, f j = w) → (∀ u < n, ∀ v < n, f u = f v → u = v) →
      (∀ j < n, quota marked j ≤ G.degree (f j)) →
      Holds G f base → Holds G f (db i).chords → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih within f onto injective degree root chords
  let r := db i
  have checked := verified ⟨i,within⟩
  change (decide (r.pivot < n ∧ r.seen.length < quota marked r.pivot) &&
      (List.range n).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
        actionOK db perms total i n ((r.pivot,j)::(r.chords ++ base)) r.pivot j
          (r.actions[j]?.getD (.earlier i 0)))) = true at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨pivot, few⟩, branches⟩ := checked
  have small : (r.seen.map f).length < G.degree (f r.pivot) := by
    rw [List.length_map]
    exact lt_of_lt_of_le few (degree _ pivot)
  obtain ⟨w, edge, outside⟩ := missing_neighbor G (f r.pivot) (r.seen.map f) small
  obtain ⟨j, hj, value⟩ := onto w
  have adj : G.Adj (f r.pivot) (f j) := by simpa only [value] using edge
  have ne : j ≠ r.pivot := by rintro rfl; exact adj.ne rfl
  have unseen : j ∉ r.seen := fun h => outside (List.mem_map.mpr ⟨j,h,value⟩)
  have branch := branches j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at branch
  have good := branch.resolve_left (fun h => h.elim ne unseen)
  let E := (r.pivot,j) :: (r.chords ++ base)
  have holds : Holds G f E := by
    intro e he
    rcases List.mem_cons.mp he with rfl | more
    · exact adj
    · rcases List.mem_append.mp more with prior | fixed
      · exact chords e prior
      · exact root e fixed
  cases result : r.actions[j]?.getD (.earlier i 0) with
  | cycle p =>
    rw [result] at good
    change (closed n E r.pivot j p && decide (p.length = 4 ∨ p.length = 8)) = true at good
    have ⟨valid, len⟩ := Bool.and_eq_true_iff.mp good
    have ring := cycle_holds holds injective p valid
    rcases of_decide_eq_true len with four | eight
    · exact noFour (four ▸ ring)
    · exact noEight (eight ▸ ring)
  | earlier child k =>
    rw [result] at good
    change (decide (child < i ∧ k < total) &&
      (db child).chords.all (fun e => edgeBit E (perms k e.1) (perms k e.2))) = true at good
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
    obtain ⟨⟨prior, permutation⟩, copied⟩ := good
    have valid := permutations ⟨k,permutation⟩
    simp only [permOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
    obtain ⟨⟨bounds, embedding, covers⟩, fixed⟩ := valid
    apply ih child prior (lt_trans prior within) (fun t => f (perms k t))
    · intro target
      obtain ⟨index,hi,hval⟩ := onto target
      obtain ⟨original,preimage⟩ := covers ⟨index,hi⟩
      exact ⟨original.val,original.isLt, by simpa only [preimage] using hval⟩
    · intro x hx y hy eq
      have same := injective _ (bounds ⟨x,hx⟩).1 _ (bounds ⟨y,hy⟩).1 eq
      exact congrArg Fin.val (embedding ⟨x,hx⟩ ⟨y,hy⟩ same)
    · intro index hi
      have bound := bounds ⟨index,hi⟩
      have eq : (index < marked) = (perms k index < marked) := propext bound.2
      simpa only [quota, eq] using degree _ bound.1
    · intro e he
      exact bit_of_holds root (fixed e he)
    · intro e he
      exact bit_of_holds holds (copied e he)

/-- Join two consecutive intervals of pointwise checks without reducing their contents again. -/
theorem append_checks {P : ℕ → Prop} {a l r : ℕ}
    (left : ∀ j : Fin l, P (a + j.val)) (right : ∀ j : Fin r, P ((a+l) + j.val)) :
    ∀ j : Fin (l+r), P (a + j.val) := by
  intro j
  by_cases low : j.val < l
  · exact left ⟨j.val,low⟩
  · have room : j.val-l < r := by have := j.isLt; omega
    have step := right ⟨j.val-l,room⟩
    change P ((a+l) + (j.val-l)) at step
    rwa [show (a+l) + (j.val-l) = a+j.val by omega] at step

end W402.FixedRing

#print axioms W402.FixedRing.checked_rows
