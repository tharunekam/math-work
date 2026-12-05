import FastCover
import VerifiedBank

namespace FourTermInterval.AffineCover

def ConditionalBranch (bank : List (Nat × Nat)) (n b : Nat) (yes no : List Nat) : Prop :=
  BankSound bank → ∀ s : Nat → Bool, Free s n →
    (∀ i ∈ yes, s i = true) → (∀ i ∈ no, s i = false) → count s 0 n ≤ b

theorem branch_leaf {bank : List (Nat × Nat)} {n b : Nat} {yes no : List Nat}
    (t : Certificate) (verified : fastCheck n b bank t yes no = true) :
    ConditionalBranch bank n b yes no := by
  intro bs s free hy hn
  exact sound bs free t yes no hy hn ((fastCheck_eq _ _ _ _ _ _).symm.trans verified)

theorem branch_split {bank : List (Nat × Nat)} {n b : Nat} {yes no : List Nat} (i : Nat)
    (on : ConditionalBranch bank n b (i::yes) no)
    (off : ConditionalBranch bank n b yes (i::no)) : ConditionalBranch bank n b yes no := by
  intro bs s free hy hn
  cases e : s i with
  | true => exact on bs s free (by simpa [e] using hy) hn
  | false => exact off bs s free hy (by simpa [e] using hn)

def bankWith32 : List (Nat × Nat) := (32,18) :: verifiedBank

theorem bankWith32_sound (h32 : ∀ s : Nat → Bool, Free s 32 → count s 0 32 ≤ 18) :
    BankSound bankWith32 := by
  intro w b hw s h
  rcases List.mem_cons.mp hw with e | hm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h32 s h
  · exact verifiedBank_sound w b hm s h

end FourTermInterval.AffineCover
