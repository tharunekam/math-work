import EdgePentagons

/-! A Sidon ruler gives a regular quadrilateral-free bipartite graph at every sufficiently large even order. -/
namespace Ramsey552.CyclicRuler
open Ramsey552.EdgePentagons

/-- A cyclic shift written with its only two possible lifts to the integers. -/
def Shift {m : Nat} (x y : Fin m) (d : Nat) : Prop := x.val+d=y.val ∨ x.val+d=y.val+m

def forward {m : Nat} (x : Fin m) (d : Nat) (bound : d<m) : Fin m :=
  if h : x.val+d<m then ⟨x.val+d,h⟩ else ⟨x.val+d-m,by have := x.isLt;omega⟩

def backward {m : Nat} (y : Fin m) (d : Nat) (bound : d<m) : Fin m :=
  if h : d≤y.val then ⟨y.val-d,by have := y.isLt;omega⟩ else ⟨y.val+m-d,by omega⟩

theorem shift_forward {m : Nat} (x : Fin m) (d : Nat) (b : d<m) : Shift x (forward x d b) d := by
  by_cases h : x.val+d<m
  · left;simp [forward,h]
  · right;simp only [forward,dif_neg h];omega

theorem shift_backward {m : Nat} (y : Fin m) (d : Nat) (b : d<m) : Shift (backward y d b) y d := by
  by_cases h : d≤y.val
  · left;simp only [backward,dif_pos h];omega
  · right;simp only [backward,dif_neg h];omega

private theorem unique_right {m d : Nat} {x y z : Fin m} (a : Shift x y d) (b : Shift x z d) : y=z := by
  have := y.isLt;have := z.isLt;apply Fin.ext;rcases a with a|a <;> rcases b with b|b <;> omega

private theorem unique_left {m d : Nat} {x y z : Fin m} (a : Shift x z d) (b : Shift y z d) : x=y := by
  have := x.isLt;have := y.isLt;apply Fin.ext;rcases a with a|a <;> rcases b with b|b <;> omega

private theorem unique_shift {m d e : Nat} {x y : Fin m} (bd : d<m) (be : e<m)
    (a : Shift x y d) (b : Shift x y e) : d=e := by
  rcases a with a|a <;> rcases b with b|b <;> omega

/-- The size of the modulus prevents aliasing of the two sums of ruler marks. -/
theorem rectangle_sums {m L : Nat} {x x' y y' : Fin m} {a b c d : Nat} (large : 2*L<m)
    (ha : a≤L) (hb : b≤L) (hc : c≤L) (hd : d≤L)
    (h1 : Shift x y a) (h2 : Shift x' y b) (h3 : Shift x y' c) (h4 : Shift x' y' d) :
    a+d=b+c := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> rcases h4 with h4|h4 <;> omega

structure Ruler (k L : Nat) where
  mark : Fin k→Nat
  bound : ∀ i,mark i≤L
  injective : ∀{i j},mark i=mark j → i=j
  sidon : ∀{i j h t},mark i+mark j=mark h+mark t → (i=h ∧ j=t) ∨ (i=t ∧ j=h)

def Block {k L m : Nat} (s : Ruler k L) (x y : Fin m) : Prop := ∃ i, Shift x y (s.mark i)

theorem rectangle {k L m : Nat} (s : Ruler k L) (large : 2*L<m) {x x' y y' : Fin m}
    (h1 : Block s x y) (h2 : Block s x' y) (h3 : Block s x y') (h4 : Block s x' y') : x=x' ∨ y=y' := by
  obtain ⟨a,ha⟩ := h1;obtain ⟨b,hb⟩ := h2;obtain ⟨c,hc⟩ := h3;obtain ⟨d,hd⟩ := h4
  have eq := rectangle_sums large (s.bound a) (s.bound b) (s.bound c) (s.bound d) ha hb hc hd
  rcases s.sidon eq with ⟨ab,_⟩|⟨ac,_⟩
  · subst b;exact Or.inl (unique_left ha hb)
  · subst c;exact Or.inr (unique_right ha hc)

def Adj {k L m : Nat} (s : Ruler k L) : Sum (Fin m) (Fin m) → Sum (Fin m) (Fin m) → Prop
  | .inl x,.inr y => Block s x y
  | .inr y,.inl x => Block s x y
  | _,_ => False

/-- A simple graph on two disjoint copies of Fin m with no four-cycle. -/
def graph {k L m : Nat} (s : Ruler k L) (large : 2*L<m) : Graph (Sum (Fin m) (Fin m)) where
  adj := Adj s
  symm := by intro a b;cases a <;> cases b <;> exact id
  loopless := by intro x;cases x <;> exact id
  unique := by
    intro u v a b neq ua va ub vb
    cases u <;> cases v <;> cases a <;> cases b <;> simp only [Adj] at ua va ub vb
    all_goals first | contradiction | skip
    · rcases rectangle s large ua va ub vb with eq|eq
      · exact False.elim (neq (congrArg Sum.inl eq))
      · exact congrArg Sum.inr eq
    · rcases rectangle s large ua ub va vb with eq|eq
      · exact congrArg Sum.inl eq
      · exact False.elim (neq (congrArg Sum.inr eq))

/-- On the left side each ruler index gives a different neighbor and all neighbors occur. -/
theorem left_neighbors {k L m : Nat} (s : Ruler k L) (large : 2*L<m) (x : Fin m) :
    ∃ f : Fin k→Fin m, (∀i j,f i=f j → i=j) ∧ ∀y, Block s x y ↔ ∃i, f i=y := by
  have b (i : Fin k) : s.mark i<m := by have := s.bound i;omega
  let f := fun i=>forward x (s.mark i) (b i)
  have shift (i : Fin k) : Shift x (f i) (s.mark i) := shift_forward x _ _
  refine ⟨f,?_,?_⟩
  · intro i j same
    apply s.injective
    exact unique_shift (b i) (b j) (same ▸ shift i) (shift j)
  · intro y;constructor
    · rintro ⟨i,hy⟩;exact ⟨i,unique_right (shift i) hy⟩
    · rintro ⟨i,rfl⟩;exact ⟨i,shift i⟩

/-- On the right side, reversing the shift gives the same exact degree. -/
theorem right_neighbors {k L m : Nat} (s : Ruler k L) (large : 2*L<m) (y : Fin m) :
    ∃ f : Fin k→Fin m, (∀i j,f i=f j → i=j) ∧ ∀x, Block s x y ↔ ∃i, f i=x := by
  have b (i : Fin k) : s.mark i<m := by have := s.bound i;omega
  let f := fun i=>backward y (s.mark i) (b i)
  have shift (i : Fin k) : Shift (f i) y (s.mark i) := shift_backward y _ _
  refine ⟨f,?_,?_⟩
  · intro i j same
    apply s.injective
    exact unique_shift (b i) (b j) (same ▸ shift i) (shift j)
  · intro x;constructor
    · rintro ⟨i,hx⟩;exact ⟨i,unique_left (shift i) hx⟩
    · rintro ⟨i,rfl⟩;exact ⟨i,shift i⟩

#print axioms rectangle_sums
#print axioms rectangle
#print axioms graph
#print axioms left_neighbors
#print axioms right_neighbors
end Ramsey552.CyclicRuler
