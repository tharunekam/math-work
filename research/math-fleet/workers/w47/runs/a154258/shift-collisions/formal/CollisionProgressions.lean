prelude
import CollisionBoundary
import DuplicateEven
import DuplicateOdd

namespace A154258.CollisionProgressions

open A154258.CollisionFacts A154258.CollisionClassification A154258.CollisionBoundary
open A154258.FiftyCore

theorem fibPair_first (n : Nat) : (fibPair n).1=fib n := by
  have both : (fibPair n).1=fib n ∧ (fibPair n).2=fib (n+1) := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      change (fibPair n).2=fib (n+1) ∧ (fibPair n).1+(fibPair n).2=fib (n+2)
      rw [ih.1,ih.2,step]
      exact ⟨rfl,rfl⟩
  exact both.1

def value (s t : Nat) := (fibPair s).1 + (fibPair t).1^2

theorem value_eq (s t : Nat) : value s t=shift s t := by
  unfold value shift sq
  rw [fibPair_first, fibPair_first]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

theorem family_eq (c k : Nat) : DuplicateProfiles.shift c k=shift (2*k+c) (k+6) := value_eq _ _

private theorem blocked_oriented {m r s t b u : Nat} {qs : List Nat}
    (small : ∀ d, (d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) →
      DuplicateProfiles.badShift m r d qs=true)
    (large : ∀ k, DuplicateProfiles.badShift m r (DuplicateProfiles.shift 11 k) qs=true ∧
      (k%3=1 → DuplicateProfiles.badShift m r (DuplicateProfiles.shift 9 k) qs=true))
    (hs : 2≤s) (hu : 2≤u) (ord : u<t) (same : shift s t=shift b u)
    (ad : admissible s t) (bd : admissible b u) : DuplicateProfiles.badShift m r (shift s t) qs=true := by
  rcases (admissible_oriented hs hu ord).1 ⟨same,ad,bd⟩ with sm|lg
  · exact small _ (finite_shifts sm)
  · obtain ⟨k,rfl,rfl,h⟩ := goodLarge_shape lg
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (family_eq 11 k) ▸ (large k).1
    · have mod : k%3=1 := by unfold goodLarge at lg; omega
      exact (family_eq 9 k) ▸ (large k).2 mod

theorem unique_on_progression {m r p n s t b u : Nat} {qs : List Nat}
    (small : ∀ d, (d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) →
      DuplicateProfiles.badShift m r d qs=true)
    (large : ∀ k, DuplicateProfiles.badShift m r (DuplicateProfiles.shift 11 k) qs=true ∧
      (k%3=1 → DuplicateProfiles.badShift m r (DuplicateProfiles.shift 9 k) qs=true))
    (hm : 0<m) (prog : n%m=r) (hp : 2<p) (prime : ∀ q, 1<q → q∣p → q=p)
    (hs : 2≤s) (ht : 2≤t) (hb : 2≤b) (hu : 2≤u)
    (ad : admissible s t) (bd : admissible b u)
    (one : p+value s t=n) (two : p+value b u=n) : s=b ∧ t=u := by
  rw [value_eq] at one two
  have same : shift s t=shift b u := Nat.add_left_cancel (one.trans two.symm)
  have impossible {d : Nat} (total : p+d=n) (h : DuplicateProfiles.badShift m r d qs=true) : False := by
    have residue : (p+d)%m=r := by rw [total]; exact prog
    obtain ⟨q,gt,dvd,ne⟩ := DuplicateProfiles.certified_factor hm hp residue h
    exact ne (prime q gt dvd)
  by_cases ord : u<t
  · exact False.elim (impossible one (blocked_oriented small large hs hu ord same ad bd))
  · by_cases rev : t<u
    · exact False.elim (impossible two (blocked_oriented small large hb ht rev same.symm bd ad))
    · have e : t=u := by omega
      subst u
      exact ⟨index_eq hs hb (Nat.add_right_cancel same),rfl⟩

/-- Every fixed odd prime has a unique admissible ordered pair whenever it occurs on either progression. -/
theorem both_progressions {n p s t b u : Nat}
    (prog : n%5193801690=4217622774 ∨ n%78265218570=62072857311)
    (hp : 2<p) (prime : ∀ q, 1<q → q∣p → q=p)
    (hs : 2≤s) (ht : 2≤t) (hb : 2≤b) (hu : 2≤u)
    (ad : (fibPair s).1%2=1 ∨ (fibPair t).1%2=1)
    (bd : (fibPair b).1%2=1 ∨ (fibPair u).1%2=1)
    (one : p+value s t=n) (two : p+value b u=n) : s=b ∧ t=u := by
  rw [fibPair_first,fibPair_first] at ad bd
  rcases prog with even|odd
  · exact unique_on_progression DuplicateProfiles.even_small DuplicateProfiles.even_large
      (by decide) even hp prime hs ht hb hu ad bd one two
  · exact unique_on_progression DuplicateProfiles.odd_small DuplicateProfiles.odd_large
      (by decide) odd hp prime hs ht hb hu ad bd one two

#print axioms fibPair_first
#print axioms both_progressions
end A154258.CollisionProgressions
