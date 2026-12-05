import PackingCheck

namespace FourTermInterval.SmallBank

open Packing

/-- A proof conditioned on the selected and excluded indices at a node of a packing certificate. -/
def Branch (n b : Nat) (yes no : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s n → (∀ i ∈ yes, s i = true) →
    (∀ i ∈ no, i < n ∧ s i = false) → count s 0 n ≤ b

theorem ofVerified {n b : Nat} {yes no : List Nat} (t : Certificate)
    (hc : check n b t yes no = true) : Branch n b yes no :=
  fun _ hf hy hn => Packing.sound hf t yes no hy hn hc

theorem split {n b : Nat} {yes no : List Nat} (i : Nat) (hi : i < n)
    (included : Branch n b (i::yes) no) (excluded : Branch n b yes (i::no)) : Branch n b yes no := by
  intro s hf hy hn
  cases e : s i with
  | true => exact included s hf (by simpa [e] using hy) hn
  | false => exact excluded s hf hy (by simpa [e, hi] using hn)

end FourTermInterval.SmallBank
