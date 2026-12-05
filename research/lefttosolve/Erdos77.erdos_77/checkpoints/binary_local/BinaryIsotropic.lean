prelude
import BinaryGraphCaps

namespace Erdos77Binary

/-- Duplicate every coordinate, embedding a binary cube as a totally isotropic subspace. -/
def duplicate : (n : Nat) → Cube n → Cube (2*n)
  | 0, _ => ()
  | n+1, (p,u) => (p,p,duplicate n u)

theorem duplicate_origin (n : Nat) : duplicate n (origin n) = origin (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (false,false,duplicate n (origin n)) = (false,false,origin (2*n))
    rw [ih]

theorem duplicate_injective (n : Nat) {u v : Cube n} (h : duplicate n u = duplicate n v) : u=v := by
  induction n with
  | zero => cases u; cases v; rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    have first : p=q := congrArg Prod.fst h
    have rest : duplicate n u = duplicate n v := congrArg (fun z => z.2.2) h
    have tails := ih rest
    cases first
    cases tails
    rfl

theorem duplicate_orthogonal (n : Nat) (u v : Cube n) :
    dot (2*n) (duplicate n u) (duplicate n v) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    change ((p && q) ^^ ((p && q) ^^ dot (2*n) (duplicate n u) (duplicate n v))) = false
    rw [ih]
    cases p <;> cases q <;> rfl

/-- The 2^n−1 nonzero duplicated vectors are pairwise joined in blue. -/
theorem duplicate_clique (n : Nat) {u v : Cube n} (hu : u ≠ origin n) (hv : v ≠ origin n)
    (hne : u ≠ v) : Edge (2*n) false (duplicate n u) (duplicate n v) := by
  have u0 : duplicate n u ≠ origin (2*n) := by
    intro h
    exact hu (duplicate_injective n (h.trans (duplicate_origin n).symm))
  have v0 : duplicate n v ≠ origin (2*n) := by
    intro h
    exact hv (duplicate_injective n (h.trans (duplicate_origin n).symm))
  exact ⟨u0, v0, fun h => hne (duplicate_injective n h), duplicate_orthogonal n u v⟩

/-- The domain of the explicit clique embedding has the advertised exact size. -/
theorem duplicate_clique_order (n : Nat) :
    mass n (fun u => u ≠ origin n) = (2:Int)^n - 1 ∧
    ∀ u v : Cube n, u ≠ origin n → v ≠ origin n → u ≠ v →
      Edge (2*n) false (duplicate n u) (duplicate n v) :=
  ⟨vertices n, fun _ _ hu hv h => duplicate_clique n hu hv h⟩

end Erdos77Binary

#print axioms Erdos77Binary.duplicate_origin
#print axioms Erdos77Binary.duplicate_injective
#print axioms Erdos77Binary.duplicate_orthogonal
#print axioms Erdos77Binary.duplicate_clique
#print axioms Erdos77Binary.duplicate_clique_order
