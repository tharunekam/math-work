import F8Lucas
import Mathlib.NumberTheory.LucasPrimality

namespace E1052Simultaneous.F8Lucas

theorem power_lt (p a f n : ℕ) (hp : 0<p) : power p a f n < p := by
  cases f <;> exact Nat.mod_lt _ hp

theorem power_cast (p a f n : ℕ) (bound : n < 2^f) :
    ((power p a f n : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction f generalizing n with
  | zero =>
    have hz : n=0 := by simpa using bound
    simp [power,hz,ZMod.natCast_mod]
  | succ f ih =>
    have small : n/2 < 2^f := by
      rw [pow_succ] at bound
      omega
    calc
      ((power p a (f+1) n : ℕ) : ZMod p) =
          ((a : ZMod p)^(n/2) * (a : ZMod p)^(n/2)) *
            (if n%2=1 then (a : ZMod p) else 1) := by
        simp only [power, ZMod.natCast_mod, Nat.cast_mul, ih _ small]
        split <;> simp
      _ = (a : ZMod p)^(n/2+n/2+n%2) := by
        have parity : n%2=0 ∨ n%2=1 := by omega
        rcases parity with even | odd <;> simp [pow_add, *]
      _ = (a : ZMod p)^n := congrArg (fun k => (a : ZMod p)^k) (by omega)

private theorem prime_divisor_mem (q : ℕ) (hq : q.Prime) (xs : List ℕ)
    (hx : ∀ x ∈ xs, x.Prime) (dvd : q ∣ xs.prod) : q∈xs := by
  induction xs with
  | nil => exact False.elim (hq.not_dvd_one dvd)
  | cons x xs ih =>
    rcases hq.dvd_mul.mp dvd with head | tail
    · rcases (Nat.dvd_prime (hx x (List.mem_cons_self ..))).mp head with one | same
      · exact False.elim (hq.ne_one one)
      · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons_of_mem _ (ih (fun u hu => hx u (List.mem_cons_of_mem _ hu)) tail)

private theorem product_eq (qs : List ℕ) : product qs = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (q * ·) ih

/-- A checked Lucas derivation proves ordinary Mathlib primality. -/
theorem natPrime_of_certified {p : ℕ} (h : Certified p) : p.Prime := by
  induction h with
  | two => exact Nat.prime_two
  | lucas p g f qs _ checks ih =>
    simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at checks
    obtain ⟨⟨⟨⟨lo,hi⟩,factor⟩,one⟩,all⟩ := checks
    have bound : p-1 < 2^f := lt_of_le_of_lt (Nat.sub_le _ _) hi
    apply lucas_primality p (g : ZMod p)
    · rw [← power_cast p g f _ bound, one, Nat.cast_one]
    · intro q prime divis equal
      have qin := prime_divisor_mem q prime qs (fun x hx => ih x hx)
        (by simpa only [← product_eq, factor] using divis)
      have cut : (p-1)/q < 2^f := lt_of_le_of_lt (Nat.div_le_self _ _) bound
      have value := (power_cast p g f _ cut).trans equal
      have reduce := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using value)
      rw [Nat.mod_eq_of_lt (power_lt _ _ _ _ (by omega)), Nat.mod_eq_of_lt lo] at reduce
      have ne : power p g f ((p-1)/q) ≠ 1 := by
        simpa only [bne_iff_ne] using List.all_eq_true.mp all q qin
      exact ne reduce

#print axioms natPrime_of_certified
end E1052Simultaneous.F8Lucas
