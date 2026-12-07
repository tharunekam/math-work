import Init

namespace Erdos41.RandomPriorityThinning

universe u

variable {α : Type u}

def Included (p q : α → Prop) : Prop := ∀ v, p v → q v

def Blocked (edge : α → α → α → α → Prop) (p : α → Prop) (v : α) : Prop :=
  ∃ x y z, edge v x y z ∧ p x ∧ p y ∧ p z

def step (raw : α → Prop) (edge : α → α → α → α → Prop)
    (p : α → Prop) (v : α) : Prop :=
  raw v ∧ ¬ Blocked edge p v

theorem antitone {raw : α → Prop} {edge : α → α → α → α → Prop}
    {p q : α → Prop} (hpq : Included p q) :
    Included (step raw edge q) (step raw edge p) := by
  intro v hv
  refine ⟨hv.1, ?_⟩
  intro hb
  obtain ⟨x, y, z, he, hx, hy, hz⟩ := hb
  exact hv.2 ⟨x, y, z, he, hpq x hx, hpq y hy, hpq z hz⟩

def evenLayer (raw : α → Prop) (edge : α → α → α → α → Prop) :
    Nat → α → Prop
  | 0 => raw
  | k+1 => step raw edge (step raw edge (evenLayer raw edge k))

def oddLayer (raw : α → Prop) (edge : α → α → α → α → Prop)
    (k : Nat) : α → Prop :=
  step raw edge (evenLayer raw edge k)

theorem odd_in_even (raw : α → Prop) (edge : α → α → α → α → Prop)
    (k : Nat) : Included (oddLayer raw edge k) (evenLayer raw edge k) := by
  induction k with
  | zero => exact fun _ hv => hv.1
  | succ k ih =>
    exact antitone (antitone ih)

theorem even_decreases (raw : α → Prop) (edge : α → α → α → α → Prop)
    (k : Nat) : Included (evenLayer raw edge (k+1)) (evenLayer raw edge k) := by
  induction k with
  | zero => exact fun _ hv => hv.1
  | succ k ih =>
    exact antitone (antitone ih)

theorem odd_increases (raw : α → Prop) (edge : α → α → α → α → Prop)
    (k : Nat) : Included (oddLayer raw edge k) (oddLayer raw edge (k+1)) :=
  antitone (even_decreases raw edge k)

theorem independent (raw : α → Prop) (edge : α → α → α → α → Prop)
    (k : Nat) {v x y z : α} (he : edge v x y z)
    (hv : oddLayer raw edge k v) (hx : oddLayer raw edge k x)
    (hy : oddLayer raw edge k y) (hz : oddLayer raw edge k z) : False :=
  hv.2 ⟨x, y, z, he, odd_in_even raw edge k x hx,
    odd_in_even raw edge k y hy, odd_in_even raw edge k z hz⟩

end Erdos41.RandomPriorityThinning

#print axioms Erdos41.RandomPriorityThinning.odd_in_even
#print axioms Erdos41.RandomPriorityThinning.even_decreases
#print axioms Erdos41.RandomPriorityThinning.odd_increases
#print axioms Erdos41.RandomPriorityThinning.independent
