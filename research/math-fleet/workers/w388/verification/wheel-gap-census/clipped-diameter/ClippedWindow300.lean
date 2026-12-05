import Std.Tactic

/-! Any prescribed congruence rows for the primes through 23 leave at most 58
of 300 consecutive positions. The finite test evaluates in the Lean kernel. -/
namespace WheelClipWindow

def rows : List Nat := [2,3,5,7,11,13,17,19,23]

def sieve (f : Nat → Nat) : List Nat → List Nat → List Nat
  | [], xs => xs
  | p :: ps, xs => sieve f ps (xs.filter fun n => n % p != f p)

def cap (m : Nat) : List Nat → List Nat → Bool
  | [], xs => decide (xs.length ≤ m)
  | p :: ps, xs =>
    if xs.length ≤ m then true
    else (List.range p).all fun b => cap m ps (xs.filter fun n => n % p != b)

theorem sieve_length_le (f : Nat → Nat) (ps xs : List Nat) :
    (sieve f ps xs).length ≤ xs.length := by
  induction ps generalizing xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (ih _) (by apply List.length_filter_le)

theorem mem_sieve_of_mem {f : Nat → Nat} {j : Nat} (ps xs : List Nat)
    (inside : j ∈ xs) (miss : ∀ p ∈ ps, j%p ≠ f p) : j ∈ sieve f ps xs := by
  induction ps generalizing xs with
  | nil => exact inside
  | cons p ps ih =>
    apply ih
    · simpa only [List.mem_filter,bne_iff_ne] using
        And.intro inside (miss p (List.mem_cons_self ..))
    · exact fun q hq => miss q (List.mem_cons_of_mem p hq)

theorem cap_sound (m : Nat) (f : Nat → Nat) (ps xs : List Nat)
    (room : ∀ p ∈ ps, f p < p) (ok : cap m ps xs = true) :
    (sieve f ps xs).length ≤ m := by
  induction ps generalizing xs with
  | nil => simpa [sieve,cap] using ok
  | cons p ps ih =>
    by_cases small : xs.length ≤ m
    · exact (sieve_length_le f (p::ps) xs).trans small
    · simp only [cap,if_neg small] at ok
      exact ih _ (fun q hq => room q (List.mem_cons_of_mem p hq))
        (List.all_eq_true.mp ok (f p) (List.mem_range.mpr (room p (List.mem_cons_self ..))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem raw_check : cap 58 rows (List.range 300) = true := by decide +kernel

theorem window300 (f : Nat → Nat) (room : ∀ p ∈ rows, f p < p) :
    (sieve f rows (List.range 300)).length ≤ 58 :=
  cap_sound 58 f rows _ room raw_check

#print axioms sieve_length_le
#print axioms mem_sieve_of_mem
#print axioms cap_sound
#print axioms window300

end WheelClipWindow
