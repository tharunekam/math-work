import UniquePacking

namespace Erdos142Interval90.UniquePacking

open FourTermInterval FourTermInterval.Packing

structure Known (s : Nat → Bool) (n : Nat) (yes no : List Nat) : Prop where
  on : ∀ x ∈ yes, s x = true
  off : ∀ x ∈ no, x < n ∧ s x = false

theorem force_on {s : Nat → Bool} {n b x : Nat} {yes no : List Nat}
    (free : Free s n) (large : b < count s 0 n) (known : Known s n yes no)
    (inside : x < n) (bad : Certificate) (h : check n b bad yes (x::no) = true) :
    Known s n (x::yes) no := by
  cases e : s x with
  | true => exact ⟨by simpa [e] using known.on, known.off⟩
  | false =>
    have cap := sound free bad yes (x::no) known.on
      (by simpa [e, inside] using known.off) h
    exact (Nat.not_lt_of_ge cap large).elim

theorem force_off {s : Nat → Bool} {n b x : Nat} {yes no : List Nat}
    (free : Free s n) (large : b < count s 0 n) (known : Known s n yes no)
    (inside : x < n) (bad : Certificate) (h : check n b bad (x::yes) no = true) :
    Known s n yes (x::no) := by
  cases e : s x with
  | false => exact ⟨known.on, by simpa [e, inside] using known.off⟩
  | true =>
    have cap := sound free bad (x::yes) no (by simpa [e] using known.on) known.off h
    exact (Nat.not_lt_of_ge cap large).elim

end Erdos142Interval90.UniquePacking
