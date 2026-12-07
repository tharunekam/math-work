module
prelude
public import Init

@[expose] public section
namespace W844.FastCutTransport

/-- Replace a certified popcount of the interval by zero when its physical bit
pattern is zero. Positive patterns retain the existing plane computation. -/
theorem fastCut_eq (ecnt planePop : Nat → Nat → Nat)
    (planePop_eq : ∀ {z n : Nat}, z < 2^n → planePop z n = ecnt z n)
    (zero_count : ∀ n : Nat, n ≤ 524286 → ecnt 0 n = 0)
    (B a b : Nat) :
    (let n := b-a
     let z := (B >>> a) % 2^n
     if z = 0 ∧ n ≤ 524286 then 0 else planePop z n) =
    ecnt (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a) := by
  change (if ((B >>> a) % 2^(b-a)) = 0 ∧ b-a ≤ 524286 then 0
      else planePop ((B >>> a) % 2^(b-a)) (b-a)) =
    ecnt ((B >>> a) % 2^(b-a)) (b-a)
  split
  · rename_i h
    rw [h.1, zero_count _ h.2]
  · exact planePop_eq (Nat.mod_lt _ (Nat.two_pow_pos (b-a)))

end W844.FastCutTransport
#print axioms W844.FastCutTransport.fastCut_eq
