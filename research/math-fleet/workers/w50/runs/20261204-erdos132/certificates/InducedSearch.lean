module
public import CoverageCore
public section
namespace Erdos132.Coverage.InducedSearch

abbrev Edge (n : Nat) := Fin n → Fin n → Fin 4
abbrev Vertices (m n : Nat) := List (Fin m × Fin n)
abbrev Colours := List (Fin 4 × Fin 4)

@[expose] def compatible (colours : Colours) (s l : Fin 4) : Bool :=
  colours.all fun p => decide (p.1 = s ↔ p.2 = l)

/-- Extend the partial colour correspondence by every edge to one newly assigned vertex. -/
@[expose] def addEdges {m n} (small : Edge m) (large : Edge n) (i : Fin m) (j : Fin n) :
    Vertices m n → Colours → Option Colours
  | [], cs => some cs
  | (p,q) :: rest, cs =>
    if p = i then
      if q = j then addEdges small large i j rest cs else none
    else
      let a := small p i
      let b := large q j
      if q ≠ j ∧ compatible cs a b then addEdges small large i j rest ((a,b) :: cs)
      else none

@[expose] def run {m n} (small : Edge m) (large : Edge n) :
    List (Fin m) → Vertices m n → Colours → Bool
  | [], _, _ => true
  | i :: rest, assigned, cs =>
      (List.finRange n).any fun j =>
        match addEdges small large i j assigned cs with
        | none => false
        | some ds => run small large rest ((i,j) :: assigned) ds

def Tracks {α β} (f : α → β) (pairs : List (α × β)) : Prop :=
  ∀ p ∈ pairs, p.2 = f p.1

private theorem tracks_cons {α β} {f : α → β} {pairs : List (α × β)} {a : α} {b : β}
    (rest : Tracks f pairs) (key : b = f a) : Tracks f ((a,b) :: pairs) := by
  intro p hp
  rcases List.mem_cons.mp hp with eq | mem
  · subst p
    exact key
  · exact rest _ mem

private theorem addEdges_sound {m n} (s : Edge m) (l : Edge n) (v : Fin m → Fin n)
    (c : Fin 4 → Fin 4) (vi : ∀ a b, v a = v b → a = b)
    (ci : ∀ a b, c a = c b → a = b)
    (edge : ∀ a b, a ≠ b → l (v a) (v b) = c (s a b))
    (i : Fin m) (assigned : Vertices m n) (pv : Tracks v assigned)
    (cs : Colours) (pc : Tracks c cs) :
    ∃ ds, addEdges s l i (v i) assigned cs = some ds ∧ Tracks c ds := by
  induction assigned generalizing cs with
  | nil => exact ⟨cs,rfl,pc⟩
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    have head : b = v a := pv _ List.mem_cons_self
    subst b
    have tail : Tracks v rest := fun q h => pv q (List.mem_cons_of_mem _ h)
    by_cases eq : a = i
    · subst a
      simpa only [addEdges, if_pos rfl] using ih tail cs pc
    · have neq : v a ≠ v i := fun h => eq (vi _ _ h)
      have ledge := edge a i eq
      have compatibleNow : compatible cs (s a i) (l (v a) (v i)) = true := by
        apply List.all_eq_true.mpr
        intro q hq
        apply decide_eq_true
        rw [pc _ hq, ledge]
        exact ⟨congrArg c, ci _ _⟩
      simpa only [addEdges, if_neg eq, if_pos (And.intro neq compatibleNow)] using
        ih tail ((s a i,l (v a) (v i)) :: cs) (tracks_cons pc ledge)

theorem run_of_maps {m n} (s : Edge m) (l : Edge n) (v : Fin m → Fin n) (c : Fin 4 → Fin 4)
    (vi : ∀ a b, v a = v b → a = b) (ci : ∀ a b, c a = c b → a = b)
    (edge : ∀ a b, a ≠ b → l (v a) (v b) = c (s a b))
    (todo : List (Fin m)) (assigned : Vertices m n) (pv : Tracks v assigned)
    (cs : Colours) (pc : Tracks c cs) : run s l todo assigned cs = true := by
  induction todo generalizing assigned cs with
  | nil => rfl
  | cons i rest ih =>
    apply List.any_eq_true.mpr
    refine ⟨v i, List.mem_finRange _, ?_⟩
    obtain ⟨ds,found,track⟩ := addEdges_sound s l v c vi ci edge i assigned pv cs pc
    rw [found]
    exact ih ((i,v i) :: assigned) (tracks_cons pv rfl) ds track

@[expose] def edges (n code : Nat) : Edge n := fun i j => packed n code (lower i j) (upper i j)

@[expose] def possible (m n a b : Nat) : Bool :=
  run (edges m a) (edges n b) (List.finRange m) [] []

theorem possible_of_valid {m n a b word : Nat} {hn : 0 < n} (h : Valid m n hn a b word) :
    possible m n a b = true := by
  apply run_of_maps _ _ (site hn word) (colour word) h.1 h.2.1 h.2.2
  · intro p hp
    exact False.elim (List.not_mem_nil hp)
  · intro p hp
    exact False.elim (List.not_mem_nil hp)



/-- An unrestricted injection of vertices and colours that preserves every off-diagonal edge. -/
@[expose] def Maps (m n a b : Nat) : Prop :=
  ∃ (v : Fin m → Fin n) (c : Fin 4 → Fin 4),
    (∀ i j, v i = v j → i = j) ∧ (∀ i j, c i = c j → i = j) ∧
    (∀ i j, i ≠ j → edges n b (v i) (v j) = c (edges m a i j))

theorem maps_of_valid {m n a b word : Nat} {hn : 0 < n} (h : Valid m n hn a b word) :
    Maps m n a b := ⟨site hn word, colour word, h.1, h.2.1, h.2.2⟩

theorem possible_of_seed_maps {k m n a b d u : Nat} {hm : 0 < m}
    (small : Valid k m hm a b u) (large : Maps m n b d) : possible k n a d = true := by
  obtain ⟨v,c,vi,ci,edge⟩ := large
  let v₁ : Fin k → Fin m := site hm u
  let c₁ : Fin 4 → Fin 4 := colour u
  apply run_of_maps _ _ (fun x => v (v₁ x)) (fun x => c (c₁ x))
  · intro x y h
    exact small.1 x y (vi _ _ h)
  · intro x y h
    exact small.2.1 x y (ci _ _ h)
  · intro x y ne
    have hne : v₁ x ≠ v₁ y := fun h => ne (small.1 _ _ h)
    exact (edge (v₁ x) (v₁ y) hne).trans (congrArg c (small.2.2 x y ne))
  · intro p h
    exact False.elim (List.not_mem_nil h)
  · intro p h
    exact False.elim (List.not_mem_nil h)

/-- A smaller obstruction suffices when it embeds in the proposed six-site root. -/
theorem possible_of_chain {k m n a b d u w : Nat} {hm : 0 < m} {hn : 0 < n}
    (small : Valid k m hm a b u) (large : Valid m n hn b d w) :
    possible k n a d = true := possible_of_seed_maps small (maps_of_valid large)

end Erdos132.Coverage.InducedSearch
#print axioms Erdos132.Coverage.InducedSearch.run_of_maps
#print axioms Erdos132.Coverage.InducedSearch.possible_of_valid

#print axioms Erdos132.Coverage.InducedSearch.possible_of_chain
#print axioms Erdos132.Coverage.InducedSearch.possible_of_seed_maps
