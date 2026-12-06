import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1

/-! This private verification strengthens the registered endpoint bounds to an equality by combining exactly the same four certified arithmetic contributions. The segmented sieve and modular identities are due to @tushargupta-hy, the endpoint reduction to @VestigeClub, and the counterexample to Khai-Hoan Nguyen-Dang. Worker W844 supplied the interval certificates. -/

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1
open Finset ArithmeticFunction

theorem exact_absolute : H1 → H2 → H3 → H4 → Nat.primeCounting 11092009835083 = 382482495196 := by
  intro hq hc hm hid
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  let q := (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, (Nat.primeCounting (11092009835083/p) : ℤ))
  let c := (∑ r ∈ (Icc 1825 22301).filter Nat.Prime, inner r)
  let m := (∑ r ∈ (Ico 17 1825).filter Nat.Prime, inner r)
  change q = 272207163267 at hq
  change c = (-36839395577 : ℤ) at hc
  change m % 70368744177663 = 69840251666854 at hm
  change ((Nat.primeCounting 11092009835083 : ℤ) + q + m + c) % 70368744177663 = 89357752077 at hid
  have hb : Nat.primeCounting 11092009835083 ≤ 11092009835083+1 := by apply Nat.count_le
  omega

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1

#print axioms OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.exact_absolute
