import WeightedLeaf59Core
import Mathlib.Data.Nat.Prime.Defs

namespace Fleet687.Exact59

def Covers (a : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 118 →
    ∃ p : ℕ, p ≤ 59 ∧ p.Prime ∧ m % p = a p % p

def Blocked (F : Profile) : Prop :=
  ∀ a : ℕ → ℕ, Agrees a F → ¬ Covers a

theorem blocked_of_all_residues (F : Profile) (p : ℕ) (hp : 0 < p)
    (children : ∀ r : Fin p, Blocked ((p, r.val) :: F)) : Blocked F := by
  intro a ha
  apply children ⟨a p % p, Nat.mod_lt _ hp⟩ a
  intro z hz
  rcases List.mem_cons.mp hz with h | h
  · subst z
    rfl
  · exact ha z h

private theorem primes_complete : ∀ p : Fin 60, p.val.Prime → p.val ∈ primes := by decide

theorem blocked_of_leaf (F samples caps : Profile) (ok : LeafOK F samples caps = true) :
    Blocked F := by
  intro a agrees cover
  apply blockedFromPrimes_of_leaf F samples caps ok a agrees
  intro m h₁ h₂
  obtain ⟨p, hp, prime, hit⟩ := cover m h₁ h₂
  exact ⟨p, primes_complete ⟨p, by omega⟩ prime, hit⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.blocked_of_leaf
#print axioms Fleet687.Exact59.blocked_of_all_residues
