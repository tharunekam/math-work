import SpanBounds

namespace FourTermInterval.Extrema

/-- Little-endian encoding of a translated binary selection. -/
def mask (s : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s i then 1 else 0) + 2 * mask s (i+1) n

theorem mask_testBit (s : Nat → Bool) (i n j : Nat) (hj : j < n) :
    (mask s i n).testBit j = s (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases e : s i <;> simp [mask, e, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, mask]
      have eq : ((if s i = true then 1 else 0) + 2 * mask s (i+1) n)/2 = mask s (i+1) n := by
        split <;> omega
      rw [eq, ih (i+1) j (by omega)]
      congr 1
      omega

/-- A complete enumeration need only return true when every reachable extremizer
is in the published list. The caller supplies a proven suffix-size bound. -/
def classify (caps : Nat → Nat) (targets : List Nat) : Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, code, need => decide (0 < need) || targets.contains code
  | rest+1, i, prior, code, need =>
    decide (caps (rest+1) < need) ||
    (classify caps targets rest (i+1) prior code need &&
      (!allowed prior i || classify caps targets rest (i+1) (i::prior) (code+2^i) (need-1)))

theorem classify_sound {caps : Nat → Nat} {targets : List Nat} {s : Nat → Bool} {width : Nat}
    (free : Free s width)
    (cap : ∀ j len, j + len ≤ width → count s j len ≤ caps len)
    (remaining start : Nat) (prior : List Nat) (code need : Nat)
    (inside : start + remaining ≤ width)
    (known : ∀ y ∈ prior, s y = true) (enough : need ≤ count s start remaining)
    (checked : classify caps targets remaining start prior code need = true) :
    code + 2^start * mask s start remaining ∈ targets := by
  induction remaining generalizing start prior code need with
  | zero =>
    simp only [count] at enough
    have hn : need = 0 := by omega
    simpa [classify, mask, hn] using checked
  | succ r ih =>
    have maximum := cap start (r+1) inside
    have live : ¬ caps (r+1) < need := by omega
    simp only [classify, live, decide_false, Bool.false_or, Bool.and_eq_true] at checked
    have range : start+1+r ≤ width := by omega
    cases hbit : s start with
    | false =>
      simp [count, hbit] at enough
      have off := ih (start+1) prior code need range known enough checked.1
      simpa [mask, hbit, Nat.pow_succ, Nat.mul_assoc] using off
    | true =>
      have ok := allowed_of_free free (by omega : start < width) hbit known
      have took : classify caps targets r (start+1) (start::prior) (code+2^start) (need-1) = true := by
        simpa [ok] using checked.2
      have tail : need-1 ≤ count s (start+1) r := by
        simp [count, hbit] at enough
        omega
      have on := ih (start+1) (start::prior) (code+2^start) (need-1) range (by simpa [hbit] using known) tail took
      simpa [mask, hbit, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using on

end FourTermInterval.Extrema
