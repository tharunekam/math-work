module
public import DuplicateEven
public import DuplicateOdd
public import SquareLibraryBridge

@[expose] public section
namespace A154258.DuplicateProfiles
open A154258.SquareProgression

def SmallDuplicate (d : Nat) := d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59

def DuplicateValue (d : Nat) :=
  SmallDuplicate d ∨
    (∃ k : Nat, d = Nat.fib (2*k+11) + Nat.fib (k+6)^2) ∨
    (∃ k : Nat, k%3=1 ∧ d = Nat.fib (2*k+9) + Nat.fib (k+6)^2)

theorem shift_standard (c k : Nat) :
    shift c k = Nat.fib (2*k+c) + Nat.fib (k+6)^2 := by
  simp only [shift, standard_pair]

private theorem eliminates {m r p d : Nat} {qs : List Nat}
    (hm : 0<m) (hp : p.Prime) (ho : Odd p) (total : (p+d)%m=r)
    (small : ∀ z, SmallDuplicate z → badShift m r z qs = true)
    (big : ∀ k, badShift m r (shift 11 k) qs = true ∧
       (k%3=1 → badShift m r (shift 9 k) qs = true)) : ¬ DuplicateValue d := by
  intro dup
  have tab : badShift m r d qs = true := by
    rcases dup with h | ⟨k, rfl⟩ | ⟨k, hk, rfl⟩
    · exact small _ h
    · rw [← shift_standard 11 k]
      exact (big k).1
    · rw [← shift_standard 9 k]
      exact (big k).2 hk
  have hp2 : 2 < p := by
    obtain ⟨j,hj⟩ := ho
    have := hp.two_le
    omega
  obtain ⟨q,hq,hdiv,hne⟩ := certified_factor hm hp2 total tab
  rcases (Nat.prime_def.mp hp).2 q hdiv with one | same
  · omega
  · exact hne same

theorem duplicate_values_excluded {p d : Nat} (hp : p.Prime) (ho : Odd p)
    (h : (p+d)%5193801690=4217622774 ∨ (p+d)%78265218570=62072857311) :
    ¬ DuplicateValue d := by
  rcases h with h | h
  · exact eliminates (by decide : 0 < evenMod) hp ho h even_small even_large
  · exact eliminates (by decide : 0 < oddMod) hp ho h odd_small odd_large

end A154258.DuplicateProfiles
#print axioms A154258.DuplicateProfiles.duplicate_values_excluded
