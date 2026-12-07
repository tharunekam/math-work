import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace SunA154258.ConsecutiveShifts.Pratt

/-- Binary modular exponentiation, with fuel bounding the bit length of the exponent. -/
def powMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f+1, n =>
    let t := powMod p a f (n/2)
    (t*t*(if n%2=1 then a else 1)) % p

theorem powMod_lt (p a f n : ℕ) (hp : 0<p) : powMod p a f n < p := by
  cases f <;> exact Nat.mod_lt _ hp

theorem powMod_cast (p a f n : ℕ) (bound : n < 2^f) :
    ((powMod p a f n : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction f generalizing n with
  | zero =>
    have hz : n=0 := by simpa using bound
    simp [powMod,hz,ZMod.natCast_mod]
  | succ f ih =>
    have small : n/2 < 2^f := by
      rw [pow_succ] at bound
      omega
    calc
      ((powMod p a (f+1) n : ℕ) : ZMod p) =
          ((a : ZMod p)^(n/2) * (a : ZMod p)^(n/2)) *
            (if n%2=1 then (a : ZMod p) else 1) := by
        simp only [powMod, ZMod.natCast_mod, Nat.cast_mul, ih _ small]
        split <;> simp
      _ = (a : ZMod p)^(n/2+n/2+n%2) := by
        have parity : n%2=0 ∨ n%2=1 := by omega
        rcases parity with even | odd <;> simp [pow_add, *]
      _ = (a : ZMod p)^n := congrArg (fun k => (a : ZMod p)^k) (by omega)

structure Certificate where
  p : ℕ
  generator : ℕ
  factors : List ℕ

def Certificate.valid (c : Certificate) (known : List ℕ) : Bool :=
  decide (1<c.p ∧ c.p<2^40) && (c.factors.prod == c.p-1) &&
    (powMod c.p c.generator 40 (c.p-1) == 1) &&
    c.factors.all (fun q => decide (q ∈ known) &&
      powMod c.p c.generator 40 ((c.p-1)/q) != 1)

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

theorem valid_sound (c : Certificate) (known : List ℕ)
    (hp : ∀ x ∈ known, x.Prime) (valid : c.valid known = true) : c.p.Prime := by
  simp only [Certificate.valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨lo,hi⟩,factor⟩,one⟩,all⟩ := valid
  have facts (q : ℕ) (hq : q∈c.factors) :
      q∈known ∧ powMod c.p c.generator 40 ((c.p-1)/q) ≠ 1 := by
    simpa only [Bool.and_eq_true_iff,decide_eq_true_eq,bne_iff_ne] using List.all_eq_true.mp all q hq
  have bound : c.p-1<2^40 := by omega
  apply lucas_primality c.p (c.generator : ZMod c.p)
  · rw [← powMod_cast c.p c.generator 40 _ bound, one, Nat.cast_one]
  · intro q prime divis h
    have qin := prime_divisor_mem q prime c.factors (fun x hx => hp x (facts x hx).1)
      (factor.symm ▸ divis)
    have cut : (c.p-1)/q < 2^40 := lt_of_le_of_lt (Nat.div_le_self _ _) bound
    have value := (powMod_cast c.p c.generator 40 _ cut).trans h
    have reduce := (ZMod.natCast_eq_natCast_iff' _ 1 c.p).mp (by simpa using value)
    rw [Nat.mod_eq_of_lt (powMod_lt _ _ _ _ (by omega)), Nat.mod_eq_of_lt lo] at reduce
    exact (facts q qin).2 reduce

def chain (known : List ℕ) : List Certificate → Bool
  | [] => true
  | c::cs => c.valid known && chain (c.p::known) cs

theorem chain_sound (known : List ℕ) (cs : List Certificate)
    (hk : ∀ n ∈ known, n.Prime) (hc : chain known cs = true) :
    ∀ c ∈ cs, c.p.Prime := by
  induction cs generalizing known with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp hc
    have prime := valid_sound head known hk first
    intro c h
    rcases List.mem_cons.mp h with same | later
    · simpa [same] using prime
    · exact ih (head.p::known) (by
        intro n hn
        rcases List.mem_cons.mp hn with eq | mem
        · simpa [eq] using prime
        · exact hk n mem) rest c later

#print axioms chain_sound
end SunA154258.ConsecutiveShifts.Pratt
