import Std

namespace E1052ValuationWords

def cover (z : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => cover z e ||| (z >>> e)

def square (width x : Nat) : Nat := (x * x) % (2 ^ (width + 2))

def complement (width x : Nat) : Nat :=
  let modulus := 2 ^ width
  (modulus - ((x + 3) / 4) % modulus) % modulus

def wordOK (width e bound x : Nat) : Bool :=
  let z := complement width x
  let mask := 2 ^ (width - e + 1) - 1
  ((cover z e &&& mask) == mask) && decide (2 ^ bound ≤ z)

def scan (width e bound : Nat) : Nat → Nat → Bool
  | 0, x => (square width x == x) && wordOK width e bound x
  | fuel + 1, x => wordOK width e bound x && scan width e bound fuel (square width x)

def orbit (width x : Nat) : Nat → Nat
  | 0 => x
  | v + 1 => orbit width (square width x) v

theorem all_orbit_words {w e bound fuel x : Nat} (h : scan w e bound fuel x = true) :
    ∀ v, wordOK w e bound (orbit w x v) = true := by
  induction fuel generalizing x with
  | zero =>
    have hx : square w x = x ∧ wordOK w e bound x = true := by simpa [scan] using h
    intro v
    induction v with
    | zero => exact hx.2
    | succ v ih => simpa [orbit, hx.1] using ih
  | succ fuel ih =>
    have hx : wordOK w e bound x = true ∧ scan w e bound fuel (square w x) = true := by
      simpa [scan] using h
    intro v
    cases v with
    | zero => exact hx.1
    | succ v => exact ih hx.2 v

theorem bit_of_cover {z e i : Nat} (h : (cover z e).testBit i = true) :
    ∃ t < e, z.testBit (i+t) = true := by
  induction e with
  | zero => simp [cover] at h
  | succ e ih =>
    cases old : (cover z e).testBit i with
    | false =>
      have latest : z.testBit (e+i) = true := by
        simpa only [cover, Nat.testBit_or, old, Bool.false_or, Nat.testBit_shiftRight] using h
      exact ⟨e, Nat.lt_succ_self _, by simpa only [Nat.add_comm i e] using latest⟩
    | true =>
      obtain ⟨t, ht, bit⟩ := ih old
      exact ⟨t, by omega, bit⟩

theorem low_word_bound {z w e m : Nat}
    (wins : (cover z e &&& (2 ^ (w-e+1) - 1)) = 2 ^ (w-e+1) - 1)
    (hem : e ≤ m) (hmw : m ≤ w) : 2 ^ (m-e) ≤ z % 2 ^ m := by
  let i := m-e
  have hi : i < w-e+1 := by dsimp [i]; omega
  have atBit := congrArg (fun q : Nat => q.testBit i) wins
  have found : (cover z e).testBit i = true := by
    simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi] using atBit
  obtain ⟨t, ht, good⟩ := bit_of_cover found
  have hit : i+t < m := by dsimp [i]; omega
  have reduced : (z % 2 ^ m).testBit (i+t) = true := by
    simpa [Nat.testBit_mod_two_pow, hit] using good
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right i t))
    (Nat.ge_two_pow_of_testBit reduced)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem fermat_small_certificate :
    scan 4096 22 4000 4098 1238926361552897 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem fermat_large_certificate :
    scan 4096 26 4000 4098
      93461639715357977769163558199606896584051237541638188580280321 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem exceptional_certificate : scan 4096 23 4000 4098 10321 = true := by decide +kernel

end E1052ValuationWords
