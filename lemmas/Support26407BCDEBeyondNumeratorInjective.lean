prelude
import Support26407BCDEBeyondExactExponents

namespace Support26407BCDEBeyondNumeratorInjective
open Repeated41TailRows Repeated41TailEulerOvershoot Support26407PredecessorForcing

private theorem member_divides {p : Nat} {V : List Nat} (hp : p∈V) : p ∣ V.prod := by
  induction V with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | tail
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih tail) (Nat.dvd_mul_left _ _)

private theorem coprime_of_absence {p : Nat} (prime : PrimeDivisors p) (W : List Nat)
    (ordinary : ∀ q∈W, PrimeDivisors q) (absent : p∉W) : Nat.Coprime p W.prod := by
  induction W with
  | nil => simp [Nat.Coprime]
  | cons q qs ih =>
    have hq := ordinary q (by simp)
    have cop : Nat.Coprime p q := by
      rcases prime.2 _ (Nat.gcd_dvd_left p q) with one | eq
      · exact one
      · have dv := Nat.gcd_dvd_right p q
        rw [eq] at dv
        rcases hq.2 p dv with one | same
        · have := prime.1; omega
        · exact (absent (List.mem_cons.mpr (Or.inl same))).elim
    exact cop.mul_right (ih (fun t ht => ordinary t (List.mem_cons_of_mem _ ht))
      (fun ht => absent (List.mem_cons_of_mem _ ht)))

private theorem included {V W : List Nat} (vPrime : ∀ p∈V, PrimeDivisors p)
    (wPrime : ∀ p∈W, PrimeDivisors p) (eq : V.prod = W.prod) : V ⊆ W := by
  intro p hp
  apply Classical.byContradiction
  intro absent
  have dv : p ∣ W.prod := eq ▸ member_divides hp
  have prime := vPrime p hp
  exact Nat.not_coprime_of_dvd_of_dvd (by have := prime.1; omega : 1<p)
    (Nat.dvd_refl p) dv (coprime_of_absence prime W wPrime absent)

/-- On physical supports the value of the ordinary successor product determines
the two exceptional exponents and the entire list of ordinary primes up to order. -/
theorem from_numerator {V W : List Nat} {a b c d s t : Nat}
    (h : Support V (2^a) (41^b) s) (k : Support W (2^c) (41^d) t)
    (eq : numerator V = numerator W) : a=c ∧ b=d ∧ V.Perm W := by
  obtain ⟨rfl,rfl⟩ := Support26407BCDEBeyondExactExponents.exponents_of_equal_numerator h k eq
  have same : 2*2^a*41^b*V.prod = 2*2^a*41^b*W.prod := by
    calc
      _ = (2^a+1)*(41^b+1)*numerator V := h.balance.symm
      _ = (2^a+1)*(41^b+1)*numerator W := by rw [eq]
      _ = _ := k.balance
  have pos : 0 < 2*2^a*41^b := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have prodEq := Nat.mul_left_cancel pos same
  have vp (p : Nat) (hp : p∈V) := (h.ordinary p hp).1
  have wp (p : Nat) (hp : p∈W) := (k.ordinary p hp).1
  exact ⟨rfl,rfl,(List.perm_ext_iff_of_nodup h.distinct k.distinct).mpr
    (fun _ => ⟨fun m => included vp wp prodEq m, fun m => included wp vp prodEq.symm m⟩)⟩

#print axioms from_numerator
end Support26407BCDEBeyondNumeratorInjective
