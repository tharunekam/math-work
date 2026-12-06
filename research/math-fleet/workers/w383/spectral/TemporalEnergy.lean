import Mathlib
import FormalConjectures.Other.Rule30

/-! Finite permutation correlations control the two-bit energy of the actual Rule 30 center. -/

namespace Rule30TemporalEnergy

/-- The reindexed correlation of two permutations of the same finite orbit segment. -/
def correlation {V : Type*} [Fintype V] (h : V → Int) (a b : Equiv.Perm V) : Int :=
  ∑ v, h v * h (b (a.symm v))

theorem energy_expansion {V I : Type*} [Fintype V] [Fintype I]
    (p : I → Equiv.Perm V) (h : V → Int) :
    (∑ v, (∑ i, h (p i v))^2) = ∑ i, ∑ j, correlation h (p i) (p j) := by
  classical
  calc
    (∑ v, (∑ i, h (p i v))^2) =
        ∑ v, ∑ i, ∑ j, h (p i v) * h (p j v) := by
          simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          exact Finset.sum_comm
    _ = ∑ i, ∑ v, ∑ j, h (p i v) * h (p j v) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ v, h (p i v) * h (p j v) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, correlation h (p i) (p j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold correlation
      apply Fintype.sum_equiv (p i)
      intro v
      rw [Equiv.symm_apply_apply]

theorem energy_off_diagonal {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (p : I → Equiv.Perm V) (h : V → Int) (unit : ∀ v, h v * h v = 1) :
    (∑ v, (∑ i, h (p i v))^2) =
      (Fintype.card I : Int) * (Fintype.card V : Int) +
        ∑ i, ∑ j, if i=j then 0 else correlation h (p i) (p j) := by
  rw [energy_expansion]
  have split (i j : I) : correlation h (p i) (p j) =
      (if i=j then (Fintype.card V:Int) else 0) +
      (if i=j then 0 else correlation h (p i) (p j)) := by
    by_cases eq : i=j
    · subst j
      simp [correlation,unit]
    · simp [eq]
  calc
    (∑ i, ∑ j, correlation h (p i) (p j)) =
      ∑ i, ∑ j, ((if i=j then (Fintype.card V:Int) else 0) +
      (if i=j then 0 else correlation h (p i) (p j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact split i j
    _ = _ := by simp [Finset.sum_add_distrib]

def toggle (k : Nat) (j : Fin k) (v : Fin (2^k)) : Fin (2^k) :=
  (BitVec.ofFin v ^^^ BitVec.ofNat k (2^j.val)).toFin

theorem toggle_twice (k : Nat) (j : Fin k) (v : Fin (2^k)) :
    toggle k j (toggle k j v) = v := by simp [toggle]

def direction (k : Nat) (j : Fin k) : Equiv.Perm (Fin (2^k)) where
  toFun := toggle k j
  invFun := toggle k j
  left_inv := toggle_twice k j
  right_inv := toggle_twice k j

def signedCenter (k : Nat) (v : Fin (2^k)) : Int :=
  if Rule30.centerColumn v.val then 1 else -1

/-- On the genuine temporal columns, the unsigned adjacency energy is KN
plus all ordered off-diagonal two-bit correlations. -/
theorem center_energy (k : Nat) :
    (∑ v : Fin (2^k), (∑ i : Fin k, signedCenter k (toggle k i v))^2) =
      (k:Int) * ((2^k:Nat):Int) + ∑ i : Fin k, ∑ j : Fin k,
        if i=j then 0 else ∑ v : Fin (2^k),
          signedCenter k v * signedCenter k (toggle k j (toggle k i v)) := by
  have unit (v : Fin (2^k)) : signedCenter k v * signedCenter k v = 1 := by
    cases e : Rule30.centerColumn v.val <;> simp [signedCenter,e]
  simpa [correlation,direction] using energy_off_diagonal (direction k) (signedCenter k) unit

end Rule30TemporalEnergy
#print axioms Rule30TemporalEnergy.energy_expansion
#print axioms Rule30TemporalEnergy.energy_off_diagonal
#print axioms Rule30TemporalEnergy.toggle_twice
#print axioms Rule30TemporalEnergy.center_energy
