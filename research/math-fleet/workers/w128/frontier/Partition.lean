import PackingCheck

namespace FourTermInterval.Partition

/-- A branch records what the search has learned about an admissible selection. -/
def Bounded (n b : Nat) (yes no : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s n → (∀ x ∈ yes, s x = true) →
    (∀ x ∈ no, x < n ∧ s x = false) → count s 0 n ≤ b

theorem checked {n b : Nat} {yes no : List Nat} (t : Packing.Certificate)
    (h : Packing.check n b t yes no = true) : Bounded n b yes no :=
  fun _ free hy hn => Packing.sound free t yes no hy hn h

theorem combine {n b i : Nat} {yes no : List Nat} (hi : i < n)
    (on : Bounded n b (i::yes) no) (off : Bounded n b yes (i::no)) :
    Bounded n b yes no := by
  intro s h hy hn
  cases e : s i with
  | true => exact on s h (by simpa [e] using hy) hn
  | false => exact off s h hy (by simpa [e,hi] using hn)

theorem upper {n b : Nat} (done_ : Bounded n b [] []) {s : Nat → Bool} (h : Free s n) :
    count s 0 n ≤ b := done_ s h (by simp) (by simp)

#print axioms combine
#print axioms checked

end FourTermInterval.Partition
