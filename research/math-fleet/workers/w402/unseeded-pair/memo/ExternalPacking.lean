import Mathlib.Data.Finset.Card

/-! A lower bound for the number of distinct fresh vertices required by a
family of deficient pivots, allowing one overlap for each permissible pair. -/
namespace W402.ExternalPacking

def mass (weight : ι → Nat) : List ι → Nat
  | [] => 0
  | x :: xs => weight x + mass weight xs

def debt (overlap : ι → ι → Nat) : List ι → Nat
  | [] => 0
  | x :: xs => mass (overlap x) xs + debt overlap xs

def sites [DecidableEq V] (region : ι → Finset V) : List ι → Finset V
  | [] => ∅
  | x :: xs => region x ∪ sites region xs

private theorem intersection_bound [DecidableEq V] (region : ι → Finset V)
    (s : Finset V) (maximum : ι → Nat) (xs : List ι)
    (bound : ∀ x ∈ xs, (s ∩ region x).card ≤ maximum x) :
    (s ∩ sites region xs).card ≤ mass maximum xs := by
  induction xs with
  | nil => simp [mass,sites]
  | cons x xs ih =>
    have rest := ih (fun y member => bound y (List.mem_cons_of_mem x member))
    have head := bound x List.mem_cons_self
    change (s ∩ (region x ∪ sites region xs)).card ≤ maximum x + mass maximum xs
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add head rest)

theorem mass_bound [DecidableEq V] (region : ι → Finset V) (weight : ι → Nat)
    (overlap : ι → ι → Nat) (xs : List ι)
    (enough : ∀ x ∈ xs, weight x ≤ (region x).card)
    (pairs : xs.Pairwise (fun x y => (region x ∩ region y).card ≤ overlap x y)) :
    mass weight xs ≤ (sites region xs).card + debt overlap xs := by
  induction xs with
  | nil => simp [mass,sites,debt]
  | cons x xs ih =>
    obtain ⟨first,others⟩ := List.pairwise_cons.mp pairs
    have tail := ih (fun y member => enough y (List.mem_cons_of_mem x member)) others
    have head := enough x List.mem_cons_self
    have accounting := Finset.card_union_add_card_inter (region x) (sites region xs)
    have overlaps := intersection_bound region (region x) (overlap x) xs first
    change weight x + mass weight xs ≤ (region x ∪ sites region xs).card + (mass (overlap x) xs + debt overlap xs)
    omega

theorem impossible [DecidableEq V] (free : Finset V) (region : ι → Finset V)
    (weight : ι → Nat) (overlap : ι → ι → Nat) (xs : List ι)
    (enough : ∀ x ∈ xs, weight x ≤ (region x).card)
    (pairs : xs.Pairwise (fun x y => (region x ∩ region y).card ≤ overlap x y))
    (inside : ∀ x ∈ xs, region x ⊆ free)
    (shortage : free.card + debt overlap xs < mass weight xs) : False := by
  have subset (ys : List ι) (covers : ∀ y ∈ ys, region y ⊆ free) : sites region ys ⊆ free := by
    induction ys with
    | nil => exact Finset.empty_subset _
    | cons y ys ih =>
      exact Finset.union_subset (covers y List.mem_cons_self)
        (ih (fun z member => covers z (List.mem_cons_of_mem y member)))
  have total := mass_bound region weight overlap xs enough pairs
  have cap := Finset.card_le_card (subset xs inside)
  omega

end W402.ExternalPacking
#print axioms W402.ExternalPacking.mass_bound
#print axioms W402.ExternalPacking.impossible
