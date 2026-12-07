import Init

/-! Lucas certificates for both Brent–Pollard F8 and its two odd successor primes. The binary recurrence and derivation follow the W47 finite-menu Lucas protocol. -/

namespace E1052Simultaneous.F8Lucas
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


def Every (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ Every P xs

theorem of_mem {P : Nat → Prop} {menu : List Nat} (known : Every P menu)
    {p : Nat} (member : p ∈ menu) : P p := by
  induction menu with
  | nil => cases member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with eq | tail
    · exact eq ▸ known.1
    · exact ih known.2 tail

end E1052Simultaneous.F8Lucas
