prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos77AdaptiveTwins

/-- A leaf is one vertex. An internal node records the common color
of all edges crossing between its left and right descendants. -/
inductive Tree where
  | leaf
  | node (link : Bool) (left right : Tree)

def Vertex : Tree → Type
  | .leaf => Unit
  | .node _ a b => Sum (Vertex a) (Vertex b)

def edge : (t : Tree) → Vertex t → Vertex t → Bool
  | .leaf,_,_ => false
  | .node _ a _,.inl x,.inl y => edge a x y
  | .node _ _ b,.inr x,.inr y => edge b x y
  | .node d _ _,.inl _,.inr _ => d
  | .node d _ _,.inr _,.inl _ => d

def leaves : Tree → Nat
  | .leaf => 1
  | .node _ a b => leaves a+leaves b

def count : (t : Tree) → (Vertex t → Bool) → Nat
  | .leaf,s => if s () then 1 else 0
  | .node _ a b,s => count a (fun x => s (.inl x))+count b (fun y => s (.inr y))

def Clique {V : Type} (G : V→V→Bool) (c : Bool) (s : V→Bool) :=
  ∀x y,x≠y → s x=true → s y=true → G x y=c

def budget (c : Bool) : Tree → Nat
  | .leaf => 1
  | .node d a b => if d=c then budget c a+budget c b else max (budget c a) (budget c b)

theorem count_zero (t : Tree) : count t (fun _ => false)=0 := by
  induction t with
  | leaf => rfl
  | node _ a b ih jh => change count a (fun _ => false)+count b (fun _ => false)=0;omega

def either {A B C : Type} (f : A→C) (g : B→C) : Sum A B→C
  | .inl x => f x
  | .inr y => g y

private theorem join_clique (a b : Tree) (d c : Bool) (s : Vertex a→Bool) (t : Vertex b→Bool)
    (left : Clique (edge a) c s) (right : Clique (edge b) c t)
    (cross : d=c ∨ (∀x,s x=false) ∨ (∀y,t y=false)) :
    Clique (edge (.node d a b)) c (either s t) := by
  intro x y ne sx sy
  cases x with
  | inl x =>
    cases y with
    | inl y => exact left x y (fun h => ne (congrArg Sum.inl h)) sx sy
    | inr y =>
      change s x=true at sx
      change t y=true at sy
      change d=c
      rcases cross with eq|all|all
      · exact eq
      · simp [all] at sx
      · simp [all] at sy
  | inr x =>
    cases y with
    | inl y =>
      change t x=true at sx
      change s y=true at sy
      change d=c
      rcases cross with eq|all|all
      · exact eq
      · simp [all] at sy
      · simp [all] at sx
    | inr y => exact right x y (fun h => ne (congrArg Sum.inr h)) sx sy

private theorem off_clique {V : Type} (G : V→V→Bool) (c : Bool) : Clique G c (fun _ => false) := by
  intro _ _ _ h
  contradiction

/-- The clique budgets used in the bound are attained by literal
subsets of vertices of the recursively defined two-colored graph. -/
theorem budget_attained (t : Tree) (c : Bool) :
    ∃s : Vertex t→Bool,Clique (edge t) c s ∧ count t s=budget c t := by
  induction t with
  | leaf =>
    refine ⟨fun _ => true,?_,rfl⟩
    intro x y ne
    cases x; cases y; exact False.elim (ne rfl)
  | node d a b ih jh =>
    obtain ⟨s,sm,sz⟩:=ih
    obtain ⟨t,tm,tz⟩:=jh
    by_cases same:d=c
    · refine ⟨either s t,join_clique a b d c s t sm tm (Or.inl same),?_⟩
      change count a s+count b t=_
      simp [budget,same,sz,tz]
    · by_cases larger:budget c a≤budget c b
      · refine ⟨either (fun _ => false) t,join_clique a b d c _ t (off_clique _ _) tm
          (Or.inr (Or.inl (fun _ => rfl))),?_⟩
        change count a (fun _ => false)+count b t=_
        simp [budget,same,Nat.max_eq_right larger,count_zero,tz]
      · refine ⟨either s (fun _ => false),join_clique a b d c s _ sm (off_clique _ _)
          (Or.inr (Or.inr (fun _ => rfl))),?_⟩
        change count a s+count b (fun _ => false)=_
        simp [budget,same,Nat.max_eq_left (Nat.le_of_not_ge larger),count_zero,sz]

/-- Every twin genealogy is a cograph. Its order is bounded by the
product of its red and blue clique numbers. -/
theorem leaves_le_product (t : Tree) : leaves t≤budget true t*budget false t := by
  induction t with
  | leaf => decide
  | node d a b ih jh =>
    cases d with
    | false =>
      change leaves a+leaves b≤max (budget true a) (budget true b)*(budget false a+budget false b)
      rw [Nat.mul_add]
      exact Nat.add_le_add
        (Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
        (Nat.le_trans jh (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
    | true =>
      change leaves a+leaves b≤(budget true a+budget true b)*max (budget false a) (budget false b)
      rw [Nat.add_mul]
      exact Nat.add_le_add
        (Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
        (Nat.le_trans jh (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

def TreeCap (t : Tree) (c : Bool) (k : Nat) :=
  ∀s,Clique (edge t) c s → count t s≤k

theorem actual_tree_order (t : Tree) (r b : Nat) (red : TreeCap t true r) (blue : TreeCap t false b) :
    leaves t≤r*b := by
  obtain ⟨A,am,az⟩:=budget_attained t true
  obtain ⟨B,bm,bz⟩:=budget_attained t false
  have ar:=red A am
  have br:=blue B bm
  rw [az] at ar
  rw [bz] at br
  exact Nat.le_trans (leaves_le_product t) (Nat.mul_le_mul ar br)

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.count_zero
#print axioms Erdos77AdaptiveTwins.budget_attained
#print axioms Erdos77AdaptiveTwins.leaves_le_product
#print axioms Erdos77AdaptiveTwins.actual_tree_order
