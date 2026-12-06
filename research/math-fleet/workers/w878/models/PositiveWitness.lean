import Mathlib

/-!
The order-35 cage classification encodes its three models as perfect matchings.
A certificate gives a model, a side choice, and two index permutations. Explicit
inverse arrays certify the permutations. Three input incidences per model row
suffice for the registered existential goal.
-/
namespace CageWitness

def edge {n : Nat} (R : Fin n → Fin n → Bool) (flip : Bool)
    (p l : Fin n → Fin n) (x y : Fin n) : Bool :=
  if flip then R (p y) (l x) else R (p x) (l y)

def Checks {n k : Nat} (b c : Fin k → Vector (Fin n) n)
    (R : Fin n → Fin n → Bool) (t : Fin k) (flip : Bool)
    (p invP l invL : Fin n → Fin n) : Prop :=
  (∀ i, invP (p i) = i ∧ p (invP i) = i ∧ invL (l i) = i ∧ l (invL i) = i) ∧
  (∀ x, edge R flip p l x x = true ∧
    edge R flip p l x ((b t).get x) = true ∧ edge R flip p l x ((c t).get x) = true)

instance {n k : Nat} (b c : Fin k → Vector (Fin n) n) (R : Fin n → Fin n → Bool)
    (t : Fin k) (flip : Bool) (p invP l invL : Fin n → Fin n) :
    Decidable (Checks b c R t flip p invP l invL) := by unfold Checks; infer_instance

theorem sound {n k : Nat} (b c : Fin k → Vector (Fin n) n)
    (R : Fin n → Fin n → Bool) (t : Fin k) (flip : Bool) (p invP l invL : Fin n → Fin n)
    (ok : Checks b c R t flip p invP l invL) :
    ∃ t : Fin k, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin n), ∀ x y,
      y = x ∨ y = (b t).get x ∨ y = (c t).get x →
        (if flip then R (p y) (l x) else R (p x) (l y)) = true := by
  obtain ⟨inv, edges⟩ := ok
  let P : Equiv.Perm (Fin n) := ⟨p, invP, fun i => (inv i).1, fun i => (inv i).2.1⟩
  let L : Equiv.Perm (Fin n) := ⟨l, invL, fun i => (inv i).2.2.1, fun i => (inv i).2.2.2⟩
  refine ⟨t, flip, P, L, ?_⟩
  intro x y h
  rcases h with h | h | h <;> subst y
  · exact (edges x).1
  · exact (edges x).2.1
  · exact (edges x).2.2

end CageWitness
#print axioms CageWitness.sound
