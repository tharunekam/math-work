import Init

namespace Erdos41.ArbitraryPriorityLayer

universe u v

variable {α : Type u} {ι : Type v}

def Included (p q : α → Prop) : Prop := ∀ v, p v → q v

def step (raw : α → Prop) (edge : α → (ι → α) → Prop)
    (p : α → Prop) (v : α) : Prop :=
  raw v ∧ ¬ ∃ xs, edge v xs ∧ ∀ i, p (xs i)

theorem antitone {raw : α → Prop} {edge : α → (ι → α) → Prop}
    {p q : α → Prop} (inc : Included p q) :
    Included (step raw edge q) (step raw edge p) := by
  intro v hv
  refine ⟨hv.1, ?_⟩
  rintro ⟨xs, he, hp⟩
  exact hv.2 ⟨xs, he, fun i => inc (xs i) (hp i)⟩

def evenLayer (raw : α → Prop) (edge : α → (ι → α) → Prop) :
    Nat → α → Prop
  | 0 => raw
  | k+1 => step raw edge (step raw edge (evenLayer raw edge k))

def oddLayer (raw : α → Prop) (edge : α → (ι → α) → Prop)
    (k : Nat) : α → Prop :=
  step raw edge (evenLayer raw edge k)

theorem odd_in_even (raw : α → Prop) (edge : α → (ι → α) → Prop)
    (k : Nat) : Included (oddLayer raw edge k) (evenLayer raw edge k) := by
  induction k with
  | zero => exact fun _ hv => hv.1
  | succ k ih => exact antitone (antitone ih)

theorem independent (raw : α → Prop) (edge : α → (ι → α) → Prop)
    (k : Nat) {v : α} {xs : ι → α} (he : edge v xs)
    (hv : oddLayer raw edge k v) (hs : ∀ i, oddLayer raw edge k (xs i)) :
    False :=
  hv.2 ⟨xs, he, fun i => odd_in_even raw edge k (xs i) (hs i)⟩

end Erdos41.ArbitraryPriorityLayer

#print axioms Erdos41.ArbitraryPriorityLayer.odd_in_even
#print axioms Erdos41.ArbitraryPriorityLayer.independent
