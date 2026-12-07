import Mathlib.Data.Nat.Count
import Mathlib.Tactic
namespace A257926Finite.BytePrefix
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def pop (b : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(b%256)))%16

private theorem popStep : ∀ w : Fin 256, ∀ r : Fin 8,
    pop (w.val % 2^(r.val+1)) = pop (w.val % 2^r.val) +
      (if w.val.testBit r.val then 1 else 0) := by decide

def byteAt (bits q : ℕ) := (bits >>> (8*q))%256
def rank (base : ℕ → ℕ) (bits n : ℕ) : ℕ :=
  base (n/8) + pop (byteAt bits (n/8) % 2^(n%8))

theorem oneStep (base : ℕ → ℕ) (bits n : ℕ)
    (edge : base (n/8+1) = base (n/8) + pop (byteAt bits (n/8))) :
    rank base bits (n+1) = rank base bits n + (if bits.testBit n then 1 else 0) := by
  let q := n/8
  let r := n%8
  let w := byteAt bits q
  have hr : r<8 := Nat.mod_lt _ (by decide)
  have hw : w<256 := Nat.mod_lt _ (by decide)
  have hb : w.testBit r = bits.testBit n := by
    change (((bits >>> (8*q))%2^8).testBit r) = _
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hr, Bool.true_and]
    congr 1
    dsimp [q,r];omega
  have hs := popStep ⟨w,hw⟩ ⟨r,hr⟩
  change pop (w % 2^(r+1)) = pop (w%2^r) + (if w.testBit r then 1 else 0) at hs
  rw [hb] at hs
  by_cases last : r = 7
  · have he : (n+1)/8 = q+1 := by dsimp [r,q] at *;omega
    have hz : (n+1)%8=0 := by dsimp [r] at last;omega
    rw [last] at hs
    change pop (w%256) = _ at hs
    rw [Nat.mod_eq_of_lt hw] at hs
    simp only [rank,he,hz,pow_zero,Nat.mod_one,show pop 0 = 0 by decide,Nat.add_zero]
    change base (q+1) = base q + pop (w%2^r) + _
    rw [edge, last]
    change base q + pop w = _
    omega
  · have he : (n+1)/8=q := by dsimp [q,r] at *;omega
    have hsucc : (n+1)%8 = r+1 := by dsimp [r] at *;omega
    simp only [rank,he,hsucc]
    change base q+pop (w%2^(r+1)) = base q+pop (w%2^r)+_
    omega

theorem count_eq {base : ℕ → ℕ} {bits : ℕ} (b0 : base 0=0)
    (edges : ∀ q < 25000, base (q+1) = base q + pop (byteAt bits q))
    (correct : ∀ n ≤ 200000, bits.testBit n = true ↔ n.Prime)
    {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = rank base bits n := by
  induction n with
  | zero =>
    change 0 = base 0 + pop (byteAt bits 0 % 1)
    rw [Nat.mod_one,b0]
    decide
  | succ n ih =>
    rw [Nat.count_succ,ih (by omega),oneStep base bits n (edges _ (by omega))]
    simp only [correct n (by omega)]
end A257926Finite.BytePrefix
