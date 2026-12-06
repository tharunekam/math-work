prelude
import Init.Omega
import Init.Data.Nat.Lemmas

/-! Integer spacing of adaptive dyadic exponents for the sparse-anchor criterion. -/

namespace Erdos39.SparseAnchor

/-- Upward division by a positive natural, expressed using quotient and remainder. -/
def ceilQuot (x d : Nat) : Nat :=
  x / d + if x % d = 0 then 0 else 1

theorem le_mul_ceilQuot (x d : Nat) (hd : 0 < d) : x ≤ d * ceilQuot x d := by
  by_cases hz : x % d = 0
  · simpa [ceilQuot, hz] using
      (Nat.le_of_eq (Nat.div_add_mod x d).symm)
  · calc
      x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
      _ ≤ d * (x / d) + d := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt _ hd)) _
      _ = d * ceilQuot x d := by simp [ceilQuot, hz, Nat.mul_add]

/-- Dyadic exponents with relative increment at least two over the current width. -/
def anchor (width : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => anchor width n + ceilQuot (2 * anchor width n) (width n)

private theorem anchor_le_add (width : Nat → Nat) (i k : Nat) :
    anchor width i ≤ anchor width (i + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem anchor_mono {width : Nat → Nat} {i j : Nat} (hij : i ≤ j) :
    anchor width i ≤ anchor width j := by
  have h := anchor_le_add width i (j - i)
  rwa [Nat.add_sub_of_le hij] at h

/-- Each of the first k increments in a window contributes at least twice
the initial exponent after multiplication by the common upper width. -/
private theorem weighted_prefix (width : Nat → Nat) (s w : Nat)
    (hpos : ∀ n, 0 < width n) (hcap : ∀ k, k < w → width (s + k) ≤ w) :
    ∀ k, k ≤ w →
      w * anchor width s + k * (2 * anchor width s) ≤ w * anchor width (s + k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hbase := ih (Nat.le_of_lt hk)
    let d := ceilQuot (2 * anchor width (s + k)) (width (s + k))
    have hdelta : 2 * anchor width s ≤ w * d := calc
      2 * anchor width s ≤ 2 * anchor width (s + k) :=
        Nat.mul_le_mul_left _ (anchor_le_add width s k)
      _ ≤ width (s + k) * d := le_mul_ceilQuot _ _ (hpos _)
      _ ≤ w * d := Nat.mul_le_mul_right _ (hcap k hk)
    change w * anchor width s + (k + 1) * (2 * anchor width s) ≤
      w * (anchor width (s + k) + d)
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mul_add]
    exact Nat.add_le_add hbase hdelta

/-- A window of w steps with positive widths at most w triples the exponent. -/
theorem triple_on_window (width : Nat → Nat) (s w : Nat) (hw : 0 < w)
    (hpos : ∀ n, 0 < width n) (hcap : ∀ k, k < w → width (s + k) ≤ w) :
    3 * anchor width s ≤ anchor width (s + w) := by
  apply Nat.le_of_mul_le_mul_left (c := w) _ hw
  calc
    w * (3 * anchor width s) = w * (2 * anchor width s + anchor width s) :=
      congrArg (fun x => w * x) (Nat.succ_mul 2 _)
    _ = w * (2 * anchor width s) + w * anchor width s := Nat.mul_add _ _ _
    _ = w * anchor width s + w * (2 * anchor width s) := Nat.add_comm _ _
    _ ≤ w * anchor width (s + w) := weighted_prefix width s w hpos hcap w (Nat.le_refl _)

/-- Every anchor outside the current predecessor window has exponent at most
a third of the current exponent. -/
theorem far_index {width : Nat → Nat} (hpos : ∀ n, 0 < width n)
    (hmono : ∀ {i j}, i ≤ j → width i ≤ width j)
    {i n : Nat} (hfar : i + width n ≤ n) :
    3 * anchor width i ≤ anchor width n := by
  have hcap : ∀ k, k < width n → width (i + k) ≤ width n := by
    intro k hk
    exact hmono (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hk) i) hfar)
  exact Nat.le_trans (triple_on_window width i (width n) (hpos n) hpos hcap)
    (anchor_mono hfar)

end Erdos39.SparseAnchor

#print axioms Erdos39.SparseAnchor.triple_on_window
#print axioms Erdos39.SparseAnchor.far_index
