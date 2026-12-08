import lemmas.PrimitiveFinite

/-!
A constructive terminal interval for a fixed input to Sun's four-square problem.
The integer 2021 is 43 times 47, the first pair of distinct primes congruent
to three modulo four outside the six-prime sieve.
-/

namespace SunTerminalInterval

/-- Product of the six inert primes used to exclude divisors of a residual. -/
def modulus : Nat := 3 * 7 * 11 * 19 * 23 * 31

private def masks : List (Nat × Nat) := [(3, 3), (7, 23), (11, 571), (19, 199411), (23, 340831), (31, 303908791)]

private def admissible (r : Nat) : Bool :=
  masks.all fun pm => decide (¬ pm.1 ∣ r)

private theorem checkedMasks : masks.all (fun pm =>
    SunPrimitiveFinite.validMask pm.1 pm.2 &&
      decide (1 < pm.1 ∧ pm.1.Coprime 2 ∧ pm.1.Coprime 5 ∧ pm.1 ∣ modulus)) = true := by
  decide

/-- Additive contribution of the two restricted roots. -/
def offset (a b c d : Nat) : Nat := (2^a * 3^b)^2 + (2^c * 5^d)^2

private theorem residualCoprime {n r a b c d scale : Nat}
    (hn : modulus ∣ n) (split : n = offset a b c d + scale * r) : admissible r = true := by
  apply List.all_eq_true.mpr
  intro pm member
  obtain ⟨mask, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedMasks pm member)
  obtain ⟨hp, two, five, factor⟩ := of_decide_eq_true h
  apply decide_eq_true
  intro hr
  have total := Nat.dvd_trans factor hn
  rw [split] at total
  have shift : pm.1 ∣ scale * r := Nat.dvd_trans hr (Nat.dvd_mul_left _ _)
  have hd := (Nat.dvd_add_left shift).mp total
  have coord := (SunPrimitiveFinite.dvd_coords mask (Nat.mod_eq_zero_of_dvd hd)).2
  have unit : pm.1.Coprime (2^c * 5^d) :=
    Nat.coprime_mul_iff_right.mpr ⟨two.pow_right _, five.pow_right _⟩
  have one : pm.1 ∣ 1 := (show pm.1.gcd (2^c * 5^d) = 1 from unit) ▸
    Nat.dvd_gcd (Nat.dvd_refl _) coord
  have := Nat.le_of_dvd (by decide : 0 < 1) one
  omega

/-- Each word packs sixteen pairs in twelve bits each, low coordinate first.
The two equations below check both coordinates directly. -/
private def word : Nat → Nat
  | 0 => 0x146000087000000105046000085005000044083000042001
  | 1 => 0x8b0000001c80ca00004a1090001480890000000c8000048
  | 2 => 0x10d24a00008d00d00000018b0001ca04c00010b000000
  | 3 => 0x10f00020d08f00014e0000000000ce00004e1cc
  | 4 => 0x2ce30d00011100000009101100015024e00028d0d0000050
  | 5 => 0x1131d2000093000000211152000000250000000052000
  | 6 => 0x9500000031100015438f0000000d4000054193000291000
  | 7 => 0x1562150000000d60000562540000000000002931150001d4
  | 8 => 0x3541970003930000001172950000970000002d4000000
  | 9 => 0x99019000413452000000158000217000000000058
  | 10 => 0x15a2d80002190da00005a317000000199000356000000119
  | 11 => 0x4d425a00000011b00000009b0001da0000000003d6000
  | 12 => 0x29b00039900000015c0000002da0dc00005c000000456319
  | 13 => 0x41919d00000025c00011d49700009d01d000000
  | 14 => 0x35c1de00029d4d800051715e00000000000021d05e000
  | 15 => 0x2de0005973dc00000019f00000031d00011f00000009f000
  | 16 => 0x1e035e00029f00000016000000039d0e0000060
  | 17 => 0x2e000000000051b00000055a00059912100041d0a1000
  | 18 => 0x59b0001e26190003602a10001620000000000e2000062221
  | 19 => 0x2e20000000001a30000003e00001232620000a300000041f
  | 20 => 0x2a316400046000000065a0640002233a1000
  | 21 => 0x1a50000000000001253e20000a502500051f0000000001e4
  | 22 => 0x1663640000000e60000660000002255de0000002e400065c
  | 23 => 0xa70004e23250000000000001e6521000423000000
  | 24 => 0x5620000002270000000000002e60000005e04a3000000127
  | 25 => 0x4e40001e800000069f0000001682a70003660e8000068
  | 26 => 0x2e81a90005a30000001294a50000a90290000003e6000
  | 27 => 0x16a0002a942700036806a0000006e000022975e000466000
  | 28 => 0xab02b000000000000000329000000000000000623000000
  | 29 => 0x22b0000006a30000004681ab0003a972100012b79f000
  | 30 => 0x5e600000016c0000002ab0ec00006c36a000000527
  | 31 => 0x26c0000004a900076232b0001ec
  | _ => 0

/-- Read the two six-bit root coordinates for r = 4k+1. -/
def roots (r : Nat) : Nat × Nat :=
  let k := r / 4
  let pair := (word (k / 16)) >>> (12 * (k % 16))
  (pair % 64, (pair / 64) % 64)

private def identities (r : Nat) : Prop :=
  let (x, y) := roots r
  r = x^2 + y^2 ∧ 2*r = (x+y)^2 + (x-y)^2

private instance (r : Nat) : Decidable (identities r) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def checkEntry (r : Nat) : Bool := !admissible r || decide (identities r)

private def checkBlock (b : Nat) : Bool :=
  (List.range 16).all fun j =>
    let k := 16*b + j
    decide (505 ≤ k) || checkEntry (4*k + 1)

private theorem block00 : checkBlock 0 = true := by decide
private theorem block01 : checkBlock 1 = true := by decide
private theorem block02 : checkBlock 2 = true := by decide
private theorem block03 : checkBlock 3 = true := by decide
private theorem block04 : checkBlock 4 = true := by decide
private theorem block05 : checkBlock 5 = true := by decide
private theorem block06 : checkBlock 6 = true := by decide
private theorem block07 : checkBlock 7 = true := by decide
private theorem block08 : checkBlock 8 = true := by decide
private theorem block09 : checkBlock 9 = true := by decide
private theorem block10 : checkBlock 10 = true := by decide
private theorem block11 : checkBlock 11 = true := by decide
private theorem block12 : checkBlock 12 = true := by decide
private theorem block13 : checkBlock 13 = true := by decide
private theorem block14 : checkBlock 14 = true := by decide
private theorem block15 : checkBlock 15 = true := by decide
private theorem block16 : checkBlock 16 = true := by decide
private theorem block17 : checkBlock 17 = true := by decide
private theorem block18 : checkBlock 18 = true := by decide
private theorem block19 : checkBlock 19 = true := by decide
private theorem block20 : checkBlock 20 = true := by decide
private theorem block21 : checkBlock 21 = true := by decide
private theorem block22 : checkBlock 22 = true := by decide
private theorem block23 : checkBlock 23 = true := by decide
private theorem block24 : checkBlock 24 = true := by decide
private theorem block25 : checkBlock 25 = true := by decide
private theorem block26 : checkBlock 26 = true := by decide
private theorem block27 : checkBlock 27 = true := by decide
private theorem block28 : checkBlock 28 = true := by decide
private theorem block29 : checkBlock 29 = true := by decide
private theorem block30 : checkBlock 30 = true := by decide
private theorem block31 : checkBlock 31 = true := by decide

private theorem checkedBlock (b : Nat) (hb : b < 32) : checkBlock b = true := by
  match b with
  | 0 => exact block00
  | 1 => exact block01
  | 2 => exact block02
  | 3 => exact block03
  | 4 => exact block04
  | 5 => exact block05
  | 6 => exact block06
  | 7 => exact block07
  | 8 => exact block08
  | 9 => exact block09
  | 10 => exact block10
  | 11 => exact block11
  | 12 => exact block12
  | 13 => exact block13
  | 14 => exact block14
  | 15 => exact block15
  | 16 => exact block16
  | 17 => exact block17
  | 18 => exact block18
  | 19 => exact block19
  | 20 => exact block20
  | 21 => exact block21
  | 22 => exact block22
  | 23 => exact block23
  | 24 => exact block24
  | 25 => exact block25
  | 26 => exact block26
  | 27 => exact block27
  | 28 => exact block28
  | 29 => exact block29
  | 30 => exact block30
  | 31 => exact block31
  | k+32 => omega

/-- For a fixed restricted offset and any integral residual scale, both
two-square identities follow once the normalized residual lies in the interval. -/
theorem residualIdentities {n r a b c d scale : Nat} (hn : modulus ∣ n)
    (split : n = offset a b c d + scale*r) (residue : r%4 = 1) (bound : r < 2021) :
    r = (roots r).1^2 + (roots r).2^2 ∧
    2*r = ((roots r).1 + (roots r).2)^2 + ((roots r).1 - (roots r).2)^2 := by
  have hk : r/4 < 505 := by omega
  have form : 4*(r/4)+1 = r := by omega
  let k := r/4
  have hb : k/16 < 32 := by dsimp [k]; omega
  have hj : k%16 < 16 := Nat.mod_lt _ (by decide)
  have test := List.all_eq_true.mp (checkedBlock (k/16) hb) (k%16) (List.mem_range.mpr hj)
  have recombine : 16*(k/16) + k%16 = k := by omega
  change (decide (505 ≤ 16*(k/16) + k%16) || checkEntry (4*(16*(k/16) + k%16)+1)) = true at test
  rw [recombine] at test
  have test' : checkEntry r = true := by simpa [Nat.not_le.mpr hk, k, form] using test
  have pass := residualCoprime hn split
  have ok : identities r := by simpa [checkEntry, pass] using test'
  exact ok

/-- Complete the restricted four-square representation at either admissible scale. -/
theorem representation {n r a b c d : Nat} (hn : modulus ∣ n)
    (split : n = offset a b c d + r ∨ n = offset a b c d + 2*r)
    (residue : r%4 = 1) (bound : r < 2021) :
    ∃ x y : Nat, n = (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2 := by
  rcases split with h | h
  · have splitOne : n = offset a b c d + 1*r := by simpa using h
    have eqn := (residualIdentities hn splitOne residue bound).1
    refine ⟨(roots r).1, (roots r).2, ?_⟩
    change n = offset a b c d + _ + _
    rw [h, Nat.add_assoc, ← eqn]
  · have eqn := (residualIdentities hn h residue bound).2
    refine ⟨(roots r).1 + (roots r).2, (roots r).1 - (roots r).2, ?_⟩
    change n = offset a b c d + _ + _
    rw [h, Nat.add_assoc, ← eqn]

/-- At the very next residue, an actual multiple of the sieve modulus has
a restricted offset which cannot be completed. -/
theorem endpoint :
    modulus ∣ offset 16 7 12 9 + 2021 ∧
    ∀ x y : Nat, offset 16 7 12 9 + 2021 ≠ offset 16 7 12 9 + x^2 + y^2 := by
  refine ⟨by decide, ?_⟩
  intro x y h
  have same := h.trans (Nat.add_assoc (offset 16 7 12 9) (x^2) (y^2))
  exact SunPrimitiveFinite.excludesNorm (p := 43) (mask := 3678700564051) (m := 2021)
    (by decide) (by decide) (by decide) x y (Nat.add_left_cancel same)

end SunTerminalInterval
