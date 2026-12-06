prelude
import Flux16
import BoundedPairFlux

namespace Rule30SilentStrips
open Rule30PairFlux
open Rule30Flux16 (mask)

def word (w s : Nat) := w.testBit (s%16)

theorem normalize (a : Nat) (f : Word) (t : Nat) : mask a f (t%16)=mask a f t := by
  simp only [Rule30Flux16.mask,Rule30Flux16.coeff,Rule30Flux16.coord,Nat.mod_mod]

private theorem tables : ∀ t : Fin 16,
    (((mask 1 (word 0) t ^^ (mask 1 (word 65535) t ^^ mask 2 (word 65535) t)) ^^
    (mask 53452 (word 52512) t ^^ (mask 53452 (word 27638) t ^^ mask 53453 (word 27638) t)))=false) ∧
    (((mask 2 (word 65535) t ^^ (mask 2 (word 43690) t ^^ mask 3 (word 43690) t)) ^^
    (mask 5 (word 52428) t ^^ (mask 5 (word 46260) t ^^ mask 6 (word 46260) t)))=false) := by
  decide +kernel

/-- The left Green contribution vanishes for the full 53,451-diagonal strip.
Only the finite strip must obey the period-16 moving update. -/
theorem left (A : Nat → Word) (t : Nat)
    (phase : ∀ j s, A j (s%16)=A j s)
    (evol : ∀ j, j<53451 → ∀ s, A (j+2) ((s+1)%16)=(A j s ^^ (A (j+1) s || A (j+2) s)))
    (outer0 : A 0=word 0) (outer1 : A 1=word 65535)
    (inner0 : A 53451=word 52512) (inner1 : A 53452=word 27638) :
    total (fun j => mask (1+j) (pair (A (j+1)) (A (j+2))) t) 53451 = false := by
  rw [bounded_left mask Rule30Flux16.linear Rule30Flux16.diff_mask A 53451 t phase evol]
  change ((mask 1 (A 0) t ^^ (mask 1 (A 1) t ^^ mask 2 (A 1) t)) ^^
    (mask 53452 (A 53451) t ^^ (mask 53452 (A 53452) t ^^ mask 53453 (A 53452) t)))=false
  rw [outer0,outer1,inner0,inner1]
  have h:=(tables ⟨t%16,Nat.mod_lt _ (by decide)⟩).1
  simpa only [normalize] using h

/-- Three right moving pair diagonals have zero total in every phase. -/
theorem right (A : Nat → Word) (t : Nat)
    (phase : ∀ j s, A j (s%16)=A j s)
    (evol : ∀ j, j<3 → ∀ s, A (j+2) ((s+1)%16)=(A (j+2) s ^^ (A (j+1) s || A j s)))
    (outer0 : A 0=word 65535) (outer1 : A 1=word 43690)
    (inner0 : A 3=word 52428) (inner1 : A 4=word 46260) :
    total (fun j => mask (2+j) (pair (A j) (A (j+1))) t) 3 = false := by
  rw [bounded_right mask Rule30Flux16.linear Rule30Flux16.diff_mask A 3 t phase evol]
  change ((mask 2 (A 0) t ^^ (mask 2 (A 1) t ^^ mask 3 (A 1) t)) ^^
    (mask 5 (A 3) t ^^ (mask 5 (A 4) t ^^ mask 6 (A 4) t)))=false
  rw [outer0,outer1,inner0,inner1]
  have h:=(tables ⟨t%16,Nat.mod_lt _ (by decide)⟩).2
  simpa only [normalize] using h

end Rule30SilentStrips
#print axioms Rule30SilentStrips.normalize
#print axioms Rule30SilentStrips.left
#print axioms Rule30SilentStrips.right
