import FiniteRowCover
import LiftedRowCover

namespace PartialRowCover

def checkOne (B R₀ : ℕ) (H : List (ℕ × ℕ)) (j a d : ℕ) : Bool :=
  FiniteRowCover.rowOK B R₀ a d || H.contains (j, d)

def cell (B R₀ : ℕ) (H : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  let a := Nat.fastFib j % B
  ((((checkOne B R₀ H j a 1 && checkOne B R₀ H j a 2) &&
    checkOne B R₀ H j a 5) && checkOne B R₀ H j a 14) && checkOne B R₀ H j a 42)

def scan (B R₀ : ℕ) (H : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, j => cell B R₀ H j && scan B R₀ H k (j + 1)

abbrev Segment (B R₀ : ℕ) (H : List (ℕ × ℕ)) (j k : ℕ) : Prop :=
  scan B R₀ H k j = true

private theorem scan_add (B R₀ : ℕ) (H : List (ℕ × ℕ)) (k l j : ℕ) :
    scan B R₀ H (k + l) j =
      (scan B R₀ H k j && scan B R₀ H l (j + k)) := by
  induction k generalizing j with
  | zero => simp [scan]
  | succ k ih =>
    have idx : (j + 1) + k = j + (k + 1) := by omega
    simp only [Nat.succ_add, scan, ih, idx, Bool.and_assoc]

theorem Segment.append {B R₀ j k l : ℕ} {H : List (ℕ × ℕ)}
    (a : Segment B R₀ H j k) (b : Segment B R₀ H (j + k) l) :
    Segment B R₀ H j (k + l) := by
  change scan B R₀ H (k + l) j = true
  rw [scan_add, a, b]
  <;> rfl

private theorem scan_at {B R₀ j k i : ℕ} {H : List (ℕ × ℕ)}
    (hb : scan B R₀ H k j = true) (hi : i < k) : cell B R₀ H (j + i) = true := by
  induction k generalizing j i with
  | zero => omega
  | succ k ih =>
    have pair : cell B R₀ H j = true ∧ scan B R₀ H k (j + 1) = true := by
      simpa only [scan, Bool.and_eq_true] using hb
    cases i with
    | zero => simpa only [Nat.add_zero] using pair.1
    | succ i =>
      have idx : j + (i + 1) = (j + 1) + i := by omega
      rw [idx]
      apply ih
      · exact pair.2
      · omega

theorem covered_or_hole {B R₀ P : ℕ} {H : List (ℕ × ℕ)}
    (cycle : LiftedRowCover.Returns B P) (hP : 0 < P)
    (seg : Segment B R₀ H 0 P) (s d : ℕ)
    (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 14 ∨ d = 42) :
    FiniteRowCover.rowOK B R₀ (Nat.fib s % B) d = true ∨ (s % P, d) ∈ H := by
  have hc : cell B R₀ H (s % P) = true := by
    simpa only [Nat.zero_add] using scan_at seg (Nat.mod_lt s hP)
  let a := Nat.fastFib (s % P) % B
  have allRows : (((checkOne B R₀ H (s % P) a 1 = true ∧
       checkOne B R₀ H (s % P) a 2 = true) ∧ checkOne B R₀ H (s % P) a 5 = true) ∧
       checkOne B R₀ H (s % P) a 14 = true) ∧ checkOne B R₀ H (s % P) a 42 = true := by
    simpa only [cell, Bool.and_eq_true] using hc
  have check : checkOne B R₀ H (s % P) a d = true := by
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact allRows.1.1.1.1
    · exact allRows.1.1.1.2
    · exact allRows.1.1.2
    · exact allRows.1.2
    · exact allRows.2
  have alt : FiniteRowCover.rowOK B R₀ a d = true ∨ (s % P, d) ∈ H := by
    simpa only [checkOne, Bool.or_eq_true, List.contains_iff_mem] using check
  rcases alt with hit | hole
  · left
    have hf : Nat.fib s % B = a := by
      change Nat.fib s % B = Nat.fastFib (s % P) % B
      rw [Nat.fastFib_eq]
      exact LiftedRowCover.fiber_period cycle s
    rw [hf]
    exact hit
  · exact Or.inr hole

theorem no_sum_of_rowOK {B R₀ n p s d : ℕ} (hr : R₀ < B) (hn : n % B = R₀)
    (hp : Nat.Prime p) (ho : 2 < p)
    (hrow : FiniteRowCover.rowOK B R₀ (Nat.fib s % B) d = true) :
    n ≠ p + Nat.fib s + d := by
  let a := Nat.fib s % B
  let g := Nat.gcd ((R₀ + B - ((a + d) % B)) % B) B
  have hcheck : 1 < g ∧ g ∣ B ∧ (a + d) % g = R₀ % g ∧
      (g ≤ 2 ∨ (g + a + d) % B ≠ R₀) := of_decide_eq_true hrow
  intro heq
  have hnM : Nat.ModEq B n R₀ := by
    change n % B = R₀ % B
    rw [hn, Nat.mod_eq_of_lt hr]
  have hfM : Nat.ModEq B (Nat.fib s) a := (Nat.mod_modEq _ _).symm
  have hsmall : Nat.ModEq g (Nat.fib s + d) R₀ :=
    ((hfM.of_dvd hcheck.2.1).add_right d).trans hcheck.2.2.1
  have hsum : Nat.ModEq g (p + (Nat.fib s + d)) (Nat.fib s + d) := by
    have hnr := (hnM.of_dvd hcheck.2.1).trans hsmall.symm
    simpa only [heq, Nat.add_assoc] using hnr
  have hp0 : Nat.ModEq g p 0 := by
    apply Nat.ModEq.add_right_cancel' (Nat.fib s + d)
    simpa only [Nat.zero_add] using hsum
  have hgp : g = p :=
    (hp.eq_one_or_self_of_dvd g (Nat.modEq_zero_iff_dvd.mp hp0)).resolve_left
      (by have h := hcheck.1; omega)
  rcases hcheck.2.2.2 with h2 | hbad
  · omega
  · apply hbad
    have hfinal : Nat.ModEq B (g + a + d) n := by
      rw [hgp, heq]
      exact (hfM.symm.add_left p).add_right d
    exact Eq.trans hfinal hn

end PartialRowCover
