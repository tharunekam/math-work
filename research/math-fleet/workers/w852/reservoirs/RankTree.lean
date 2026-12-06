import ReservoirChoice

namespace OrdinalRay

/-- A countable ordered family of children at each branching node, with an
infinite natural-number sequence at each terminal node. Induction uses the
well-founded construction of the tree and allows transfinite ranks. -/
inductive RankTree where
  | leaf
  | node (children : ℕ → RankTree)

namespace RankTree

def Point : RankTree → Type
  | .leaf => ℕ
  | .node children => (n : ℕ) × (children n).Point

def slice {children : ℕ → RankTree} (S : Set (node children).Point) (n : ℕ) :
    Set (children n).Point := {x | (⟨n,x⟩ : (node children).Point) ∈ S}

def Positive : (t : RankTree) → Set t.Point → Prop
  | .leaf, S => S.Infinite
  | .node children, S => {n : ℕ | (children n).Positive (slice S n)}.Infinite

theorem positive_mono (t : RankTree) : ∀ {A B : Set t.Point},
    A ⊆ B → t.Positive A → t.Positive B := by
  induction t with
  | leaf =>
    intro A B sub large
    exact large.mono sub
  | node f ih =>
    intro A B sub large
    apply large.mono
    intro n good
    exact ih n (fun _ hx => sub hx) good

theorem positive_union (t : RankTree) : ∀ A B : Set t.Point,
    t.Positive (A ∪ B) ↔ t.Positive A ∨ t.Positive B := by
  induction t with
  | leaf =>
    intro A B
    exact Set.infinite_union
  | node f ih =>
    intro A B
    have eq : {n : ℕ | (f n).Positive (slice (A ∪ B) n)} =
        {n : ℕ | (f n).Positive (slice A n)} ∪ {n : ℕ | (f n).Positive (slice B n)} := by
      ext n
      exact ih n (slice A n) (slice B n)
    change {n : ℕ | (f n).Positive (slice (A ∪ B) n)}.Infinite ↔ _
    rw [eq]
    exact Set.infinite_union

theorem positive_infinite (t : RankTree) : ∀ A : Set t.Point, t.Positive A → A.Infinite := by
  induction t with
  | leaf => exact fun _ h => h
  | node f ih =>
    intro A large fin
    apply large
    apply (fin.image (fun x : (node f).Point => x.1)).subset
    intro n hn
    obtain ⟨x,hx⟩ := (ih n (slice A n) hn).nonempty
    exact ⟨⟨n,x⟩,hx,rfl⟩

theorem positive_univ (t : RankTree) : t.Positive Set.univ := by
  induction t with
  | leaf => exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  | node f ih =>
    apply (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).mono
    exact fun n _ => ih n

/-- Every countably branching positive-rank predicate gives a valid
reservoir, so finitely many simultaneously active ranks can be protected. -/
def reservoir (t : RankTree) (A : Set t.Point) (hA : t.Positive A) : Reservoir t.Point :=
  { carrier := A
    small := fun B => ¬ t.Positive B
    down := fun sub small good => small (t.positive_mono sub good)
    join := fun {B C} b c both => ((t.positive_union B C).mp both).elim b c
    fin := fun B fb good => t.positive_infinite B good fb
    positive := fun small => small hA }

end RankTree
end OrdinalRay

#print axioms OrdinalRay.RankTree.positive_mono
#print axioms OrdinalRay.RankTree.positive_union
#print axioms OrdinalRay.RankTree.positive_infinite
#print axioms OrdinalRay.RankTree.positive_univ
#print axioms OrdinalRay.RankTree.reservoir
