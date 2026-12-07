module
prelude
public import FiniteSunMenu

@[expose] public section
namespace SunA154258.LucasDerivation

def power (p g : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | f+1, n =>
    let t := power p g f (n/2)
    (t*t*(if n%2=1 then g else 1)) % p

def product : List Nat → Nat
  | [] => 1
  | q :: qs => q * product qs

def check (p g f : Nat) (qs : List Nat) : Bool :=
  decide (1<p ∧ p<2^f) && (product qs == p-1) &&
  (power p g f (p-1) == 1) && qs.all (fun q => power p g f ((p-1)/q) != 1)

/-- A Pratt derivation starts at 2. Every internal node certifies the complete
factorization of one less than its subject and the required Lucas power tests. -/
inductive Certified : Nat → Prop
  | two : Certified 2
  | lucas (p g f : Nat) (qs : List Nat)
      (children : ∀ q, q∈qs → Certified q) (checks : check p g f qs=true) : Certified p

/-- Interpret any closed derivation using a sound Lucas criterion. -/
theorem sound (P : Nat → Prop) (two : P 2)
    (lucas : ∀ p g f qs, (∀ q, q∈qs → P q) → check p g f qs=true → P p)
    {p : Nat} (cert : Certified p) : P p := by
  induction cert with
  | two => exact two
  | lucas p g f qs _ checks ih => exact lucas p g f qs ih checks

#print axioms sound
end SunA154258.LucasDerivation
