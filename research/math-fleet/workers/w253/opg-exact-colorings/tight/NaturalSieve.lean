import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.EricksonBoundary

/-- No collection of k singleton obstructions covers k+1 possible indices. -/
theorem avoid_candidates (k : Nat) (bad : Fin k → Fin (k+1) → Prop)
    (unique : ∀ q i j, bad q i → bad q j → i=j) :
    ∃ j, ∀ q, ¬bad q j := by
  classical
  by_contra not_found
  have assigned : ∀ j, ∃ q, bad q j := by
    intro j
    by_contra no
    exact not_found ⟨j,fun q h => no ⟨q,h⟩⟩
  let f : Fin (k+1) → Fin k := fun j => Classical.choose (assigned j)
  have blocked (j) : bad (f j) j := Classical.choose_spec (assigned j)
  have inj : Function.Injective f := by
    intro i j e
    exact unique (f j) i j (e ▸ blocked i) (blocked j)
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at count
  omega

/-- Invert an affine map on the finite residue set, using cancellation of a coprime multiplier. -/
theorem initial_residue {p M : Nat} (pos : 0<M) (cop : p.Coprime M) (r m : Nat) :
    ∃ h<M, Nat.ModEq M (r+p*h+2) m := by
  let f (j : Fin M) : Fin M := ⟨(r+p*j.val+2)%M,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j eq
    have start : Nat.ModEq M (r+p*i.val+2) (r+p*j.val+2) := congrArg Fin.val eq
    have stripped := Nat.ModEq.add_left_cancel' r (Nat.ModEq.add_right_cancel' 2 start)
    have residues := Nat.ModEq.cancel_left_of_coprime cop.symm stripped
    exact Fin.ext (residues.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i,same⟩ := Finite.surjective_of_injective inj ⟨m%M,Nat.mod_lt _ pos⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val same⟩

/-- Distinct indices below q give distinct residues modulo the auxiliary prime. -/
theorem bad_unique {q p M r m h n : Nat} (prime : q.Prime) (size : n≤q)
    (qp : ¬q∣p) (qM : ¬q∣M) (i j : Fin n)
    (hi : Nat.ModEq q (r+p*(h+M*i.val)+1) m)
    (hj : Nat.ModEq q (r+p*(h+M*j.val)+1) m) : i=j := by
  have both := hi.trans hj.symm
  have strip₁ := Nat.ModEq.add_left_cancel' r (Nat.ModEq.add_right_cancel' 1 both)
  have without_p := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qp) strip₁
  have strip₂ := Nat.ModEq.add_left_cancel' h without_p
  have residue := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qM) strip₂
  exact Fin.ext (residue.eq_of_lt_of_lt (lt_of_lt_of_le i.isLt size) (lt_of_lt_of_le j.isLt size))

#print axioms avoid_candidates
#print axioms initial_residue
#print axioms bad_unique

/-- Pick a short arithmetic progression representative. Primes already
dividing M are controlled by the shared base congruence. -/
theorem sieve_candidates {p M k : Nat} (pos : 0 < M) (cop : p.Coprime M)
    (Q : Fin k → Nat) (prime : ∀ t, (Q t).Prime)
    (size : ∀ t, k+1 ≤ Q t) (fresh : ∀ t, ¬Q t ∣ p) (r m : Nat) :
    ∃ h < (k+1)*M, Nat.ModEq M (r+p*h+2) m ∧
      ∀ t, ¬Q t ∣ M → ¬Nat.ModEq (Q t) (r+p*h+1) m := by
  obtain ⟨h0,hlt,base⟩ := initial_residue pos cop r m
  let bad (t : Fin k) (j : Fin (k+1)) :=
    ¬Q t ∣ M ∧ Nat.ModEq (Q t) (r+p*(h0+M*j.val)+1) m
  have uniq : ∀ t i j, bad t i → bad t j → i=j := by
    intro t i j hi hj
    exact bad_unique (prime t) (size t) (fresh t) hi.1 i j hi.2 hj.2
  obtain ⟨j,ok⟩ := avoid_candidates k bad uniq
  refine ⟨h0+M*j.val,?_,?_,fun t hM h => ok t ⟨hM,h⟩⟩
  · have le := Nat.mul_le_mul_left M (show j.val ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k M]
    omega
  · have shift : Nat.ModEq M (h0+M*j.val) h0 := by
      rw [Nat.add_comm]
      exact Nat.ModEq.modulus_mul_add
    exact (((shift.mul_left p).add_left r).add_right 2).trans base

#print axioms sieve_candidates

end OMA.EricksonBoundary
