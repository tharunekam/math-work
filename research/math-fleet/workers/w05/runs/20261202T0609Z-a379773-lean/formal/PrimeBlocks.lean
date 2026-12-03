import Common
import PrimeCertificate

/-! Explicit short intervals containing sixteen primes, followed by Bertrand's bound. -/
namespace A379773

private theorem next_prime_le {w : ℕ} (i : ℕ) (hw : w.Prime) (hlt : prime i < w) :
    prime (i+1) ≤ w := by
  rw [prime_eq_nth]
  apply (Nat.isLeast_nth_of_infinite (n:=i+1) Nat.infinite_setOfPred_prime).2
  refine ⟨hw, fun j hj => ?_⟩
  rw [←prime_eq_nth]
  exact (prime_strictMono.monotone (show j ≤ i by omega)).trans_lt hlt

private theorem bertrand_iter (i n : ℕ) : prime (i+n) ≤ 2^n * prime i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨w,hw,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ (prime_prime (i+n)).ne_zero
    calc prime (i+n+1) ≤ w := next_prime_le _ hw hl
      _ ≤ 2 * prime (i+n) := hu
      _ ≤ 2 * (2^n * prime i) := Nat.mul_le_mul_left _ ih
      _ = 2^(n+1)*prime i := by ring

private def primeChain (b : ℕ) : List ℕ → Prop
  | [] => True
  | p::ps => b < p ∧ p.Prime ∧ primeChain p ps

private lemma prime_chain_bound (ps : List ℕ) (i b : ℕ) (hib : prime i ≤ b)
    (hc : primeChain b ps) : prime (i+ps.length) ≤ ps.foldl (fun _ p => p) b := by
  induction ps generalizing i b with
  | nil => simpa using hib
  | cons p ps ih =>
    have hn : prime (i+1) ≤ p := next_prime_le _ hc.2.1 (hib.trans_lt hc.1)
    have h := ih (i+1) p hn hc.2.2
    simpa only [List.length_cons, List.foldl_cons, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using h

private lemma short_interval (i b low : ℕ) (ps : List ℕ) (hlen : ps.length = 16)
    (hc : primeChain b ps) (hlo : low ≤ prime i) (hhi : prime i ≤ b)
    (hn : (ps.foldl (fun _ p => p) b)^2 < low^3) :
    prime (i+15)*prime (i+16) < prime i^3 := by
  have h16 := prime_chain_bound ps i b hhi hc
  rw [hlen] at h16
  have h15 := (prime_strictMono.monotone (by omega : i+15 ≤ i+16)).trans h16
  exact (Nat.mul_le_mul h15 h16).trans_lt (by
    rw [←sq]
    exact hn.trans_le (Nat.pow_le_pow_left hlo 3))

private theorem p257 : Nat.Prime 257 := by decide +kernel
private theorem p263 : Nat.Prime 263 := by decide +kernel
private theorem p269 : Nat.Prime 269 := by decide +kernel
private theorem p271 : Nat.Prime 271 := by decide +kernel
private theorem p277 : Nat.Prime 277 := by decide +kernel
private theorem p281 : Nat.Prime 281 := by decide +kernel
private theorem p283 : Nat.Prime 283 := by decide +kernel
private theorem p293 : Nat.Prime 293 := by decide +kernel
private theorem p307 : Nat.Prime 307 := by decide +kernel
private theorem p311 : Nat.Prime 311 := by decide +kernel
private theorem p313 : Nat.Prime 313 := by decide +kernel
private theorem p317 : Nat.Prime 317 := by decide +kernel
private theorem p331 : Nat.Prime 331 := by decide +kernel
private theorem p337 : Nat.Prime 337 := by decide +kernel
private theorem p347 : Nat.Prime 347 := by decide +kernel
private theorem p349 : Nat.Prime 349 := by decide +kernel

private theorem block0 : primeChain 256 [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349] :=
  ⟨by decide, p257, by decide, p263, by decide, p269, by decide, p271, by decide, p277, by decide, p281, by decide, p283, by decide, p293, by decide, p307, by decide, p311, by decide, p313, by decide, p317, by decide, p331, by decide, p337, by decide, p347, by decide, p349, trivial⟩

private theorem p2053 : Nat.Prime 2053 := by decide +kernel
private theorem p2063 : Nat.Prime 2063 := by decide +kernel
private theorem p2069 : Nat.Prime 2069 := by decide +kernel
private theorem p2081 : Nat.Prime 2081 := by decide +kernel
private theorem p2083 : Nat.Prime 2083 := by decide +kernel
private theorem p2087 : Nat.Prime 2087 := by decide +kernel
private theorem p2089 : Nat.Prime 2089 := by decide +kernel
private theorem p2099 : Nat.Prime 2099 := by decide +kernel
private theorem p2111 : Nat.Prime 2111 := by decide +kernel
private theorem p2113 : Nat.Prime 2113 := by decide +kernel
private theorem p2129 : Nat.Prime 2129 := by decide +kernel
private theorem p2131 : Nat.Prime 2131 := by decide +kernel
private theorem p2137 : Nat.Prime 2137 := by decide +kernel
private theorem p2141 : Nat.Prime 2141 := by decide +kernel
private theorem p2143 : Nat.Prime 2143 := by decide +kernel
private theorem p2153 : Nat.Prime 2153 := by decide +kernel

private theorem block1 : primeChain 2048 [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153] :=
  ⟨by decide, p2053, by decide, p2063, by decide, p2069, by decide, p2081, by decide, p2083, by decide, p2087, by decide, p2089, by decide, p2099, by decide, p2111, by decide, p2113, by decide, p2129, by decide, p2131, by decide, p2137, by decide, p2141, by decide, p2143, by decide, p2153, trivial⟩

private theorem p65537 : Nat.Prime 65537 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65539 : Nat.Prime 65539 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65543 : Nat.Prime 65543 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65551 : Nat.Prime 65551 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65557 : Nat.Prime 65557 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65563 : Nat.Prime 65563 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65579 : Nat.Prime 65579 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65581 : Nat.Prime 65581 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65587 : Nat.Prime 65587 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65599 : Nat.Prime 65599 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65609 : Nat.Prime 65609 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65617 : Nat.Prime 65617 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65629 : Nat.Prime 65629 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65633 : Nat.Prime 65633 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65647 : Nat.Prime 65647 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)
private theorem p65651 : Nat.Prime 65651 :=
  PrimeCertificate.certify _ 8 (by decide) (by decide) (by rfl)

private theorem block2 : primeChain 65536 [65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651] :=
  ⟨by decide, p65537, by decide, p65539, by decide, p65543, by decide, p65551, by decide, p65557, by decide, p65563, by decide, p65579, by decide, p65581, by decide, p65587, by decide, p65599, by decide, p65609, by decide, p65617, by decide, p65629, by decide, p65633, by decide, p65647, by decide, p65651, trivial⟩

private theorem p8388617 : Nat.Prime 8388617 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388619 : Nat.Prime 8388619 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388623 : Nat.Prime 8388623 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388637 : Nat.Prime 8388637 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388673 : Nat.Prime 8388673 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388683 : Nat.Prime 8388683 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388691 : Nat.Prime 8388691 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388697 : Nat.Prime 8388697 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388733 : Nat.Prime 8388733 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388739 : Nat.Prime 8388739 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388761 : Nat.Prime 8388761 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388763 : Nat.Prime 8388763 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388791 : Nat.Prime 8388791 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388811 : Nat.Prime 8388811 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388833 : Nat.Prime 8388833 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)
private theorem p8388841 : Nat.Prime 8388841 :=
  PrimeCertificate.certify _ 12 (by decide) (by decide) (by rfl)

private theorem block3 : primeChain 8388608 [8388617, 8388619, 8388623, 8388637, 8388673, 8388683, 8388691, 8388697, 8388733, 8388739, 8388761, 8388763, 8388791, 8388811, 8388833, 8388841] :=
  ⟨by decide, p8388617, by decide, p8388619, by decide, p8388623, by decide, p8388637, by decide, p8388673, by decide, p8388683, by decide, p8388691, by decide, p8388697, by decide, p8388733, by decide, p8388739, by decide, p8388761, by decide, p8388763, by decide, p8388791, by decide, p8388811, by decide, p8388833, by decide, p8388841, trivial⟩

private theorem p2147483659 : Nat.Prime 2147483659 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483693 : Nat.Prime 2147483693 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483713 : Nat.Prime 2147483713 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483743 : Nat.Prime 2147483743 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483777 : Nat.Prime 2147483777 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483783 : Nat.Prime 2147483783 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483813 : Nat.Prime 2147483813 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483857 : Nat.Prime 2147483857 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483867 : Nat.Prime 2147483867 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483869 : Nat.Prime 2147483869 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483887 : Nat.Prime 2147483887 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483893 : Nat.Prime 2147483893 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483929 : Nat.Prime 2147483929 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483951 : Nat.Prime 2147483951 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483993 : Nat.Prime 2147483993 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)
private theorem p2147483999 : Nat.Prime 2147483999 :=
  PrimeCertificate.certify _ 16 (by decide) (by decide) (by rfl)

private theorem block4 : primeChain 2147483648 [2147483659, 2147483693, 2147483713, 2147483743, 2147483777, 2147483783, 2147483813, 2147483857, 2147483867, 2147483869, 2147483887, 2147483893, 2147483929, 2147483951, 2147483993, 2147483999] :=
  ⟨by decide, p2147483659, by decide, p2147483693, by decide, p2147483713, by decide, p2147483743, by decide, p2147483777, by decide, p2147483783, by decide, p2147483813, by decide, p2147483857, by decide, p2147483867, by decide, p2147483869, by decide, p2147483887, by decide, p2147483893, by decide, p2147483929, by decide, p2147483951, by decide, p2147483993, by decide, p2147483999, trivial⟩

theorem prime_cube_gap (i : ℕ) (hi : 18 ≤ i) :
    prime (i+15) * prime (i+16) < prime i ^ 3 := by
  have hl : 64 ≤ prime i := (show 64 ≤ prime 18 by decide +kernel).trans
    (prime_strictMono.monotone hi)
  by_cases h0 : prime i ≤ 256
  · exact short_interval i 256 64 _ rfl block0 (by omega) h0 (by decide +kernel)
  by_cases h1 : prime i ≤ 2048
  · exact short_interval i 2048 256 _ rfl block1 (by omega) h1 (by decide +kernel)
  by_cases h2 : prime i ≤ 65536
  · exact short_interval i 65536 2048 _ rfl block2 (by omega) h2 (by decide +kernel)
  by_cases h3 : prime i ≤ 8388608
  · exact short_interval i 8388608 65536 _ rfl block3 (by omega) h3 (by decide +kernel)
  by_cases h4 : prime i ≤ 2147483648
  · exact short_interval i 2147483648 8388608 _ rfl block4 (by omega) h4 (by decide +kernel)
  have hh := Nat.mul_le_mul (bertrand_iter i 15) (bertrand_iter i 16)
  have hs := Nat.mul_lt_mul_of_pos_right (show 2147483648 < prime i by omega)
    (pow_pos (prime_prime i).pos 2)
  calc prime (i+15)*prime (i+16)
      ≤ 2^15*prime i*(2^16*prime i) := hh
    _ = 2147483648*(prime i)^2 := by ring
    _ < (prime i)*(prime i)^2 := hs
    _ = (prime i)^3 := by ring

end A379773
