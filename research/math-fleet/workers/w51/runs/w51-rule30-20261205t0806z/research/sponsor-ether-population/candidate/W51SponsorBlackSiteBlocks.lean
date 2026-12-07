import W51SponsorBlackSiteCertificate

/-! Assemble independently checked black-site subtrees without reducing the
entire sparse search inside a single kernel declaration. -/
namespace W51.SponsorBlackSiteBlocks

open W51.SponsorBlackSiteCertificate

def allFrom (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, n+1 => p a && allFrom p (a+1) n

theorem zero (p : Nat → Bool) (a : Nat) : allFrom p a 0 = true := rfl

theorem cons {p : Nat → Bool} {a n : Nat} (first : p a=true) (rest : allFrom p (a+1) n=true) :
    allFrom p a (n+1)=true := by
  simp [allFrom, first, rest]

theorem allFrom_spec (p : Nat → Bool) (a n : Nat) :
    allFrom p a n=true ↔ ∀ k, k<n → p (a+k)=true := by
  induction n generalizing a with
  | zero => simp [allFrom]
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨first, rest⟩ k bound
      cases k with
      | zero => simpa using first
      | succ k =>
        have step := rest k (by omega)
        simpa only [show a+1+k=a+(k+1) by omega] using step
    · intro valid
      constructor
      · simpa using valid 0 (by omega)
      · intro k bound
        have step := valid (k+1) (by omega)
        simpa only [show a+1+k=a+(k+1) by omega] using step

theorem assemble {b : Nat → Bool} {H : Nat} {death : Nat → Nat} {rem start z n : Nat}
    (ok : correct b H death z=true) (length : 2*death z-start=n)
    (children : allFrom (fun j => check b H death rem (j+1) (z+2^j)) start n=true) :
    check b H death (rem+1) start z=true := by
  rw [check, ok, Bool.true_and, length, List.all_eq_true]
  intro k bound
  exact (allFrom_spec _ start n).mp children k (List.mem_range.mp bound)

#print axioms zero
#print axioms cons
#print axioms allFrom_spec
#print axioms assemble
end W51.SponsorBlackSiteBlocks
