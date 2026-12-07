prelude
import PeakSequence

namespace Erdos39.PeakPrefix
open PeakSequence PeakExtension

def Sidon (A : Nat → Prop) : Prop :=
  ∀ a, A a → ∀ b, A b → ∀ u, A u → ∀ v, A v → a+b=u+v →
    (a=u ∧ b=v) ∨ (a=v ∧ b=u)

def Peaks (A : Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ p>N, PrimeOrderKernel.PrimeDivisors p ∧
    ∃ block : List Nat, block.Nodup ∧ block.length=p ∧ ∀ x∈block, A x ∧ x<4*p^2

private def height : List Nat → Nat
  | [] => 1
  | x::xs => max (x+1) (height xs)

private theorem bound (xs : List Nat) (x : Nat) (hx : x∈xs) : x<height xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

theorem ruler_of_sums {A : Nat → Prop} (s : Sidon A) : Ruler A := by
  intro x y u v hx hy hu hv hxy huv he
  rcases s x hx v hv u hu y hy (by omega) with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · exact ⟨h₁,h₂.symm⟩
  · omega

/-- Preserve any prescribed finite Sidon list as a subset of a single
infinite Sidon set with square-root counts along unbounded cutoffs. -/
theorem from_finite (primes : ManyPrimes) (S : List Nat) (hs : Sidon (·∈S)) :
    ∃ A : Nat → Prop, (∀ x∈S, A x) ∧ Sidon A ∧ Peaks A := by
  let seed : Stage := ⟨height S,(·∈S),bound S,ruler_of_sums hs⟩
  obtain ⟨A,contains,_,_,sidon,peaks⟩ := infinite_peaks primes seed
  exact ⟨A,contains,sidon,peaks⟩

/-- All decisions below a prescribed cutoff can be kept forever, including
numbers absent from the starting set. -/
theorem preserve_cutoff (primes : ManyPrimes) (cut : Nat) (S : List Nat)
    (hs : Sidon (·∈S)) :
    ∃ A : Nat → Prop, (∀ x∈S, A x) ∧ (∀ x<cut, A x ↔ x∈S) ∧ Sidon A ∧ Peaks A := by
  let seed : Stage := ⟨max cut (height S),(·∈S),
    (fun x hx => Nat.lt_of_lt_of_le (bound S x hx) (Nat.le_max_right _ _)),ruler_of_sums hs⟩
  obtain ⟨A,contains,preserved,_,sidon,peaks⟩ := infinite_peaks primes seed
  refine ⟨A,contains,?_,sidon,peaks⟩
  intro x hx
  exact ⟨preserved x (Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)),contains x⟩

end Erdos39.PeakPrefix
