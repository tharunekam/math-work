prelude
import Init.Omega
import Init.Data.Nat.Lcm

namespace PrivateAnchorStability

/-- Three independent congruences identify a pair of integers in a short interval.
    This adds a left endpoint to the sum-comparison argument in ReserveReflection. -/
theorem same_three_residues {a b lo length p q : Nat}
    (ha : lo ≤ a ∧ a < lo + length) (hb : lo ≤ b ∧ b < lo + length)
    (spacing : length ≤ Nat.lcm 2 (Nat.lcm p q))
    (parity : a % 2 = b % 2) (atp : a % p = b % p) (atq : a % q = b % q) :
    a = b := by
  have no_gap {x y : Nat} (xl : lo ≤ x) (yr : y < lo + length) (xy : x < y)
      (two : y % 2 = x % 2) (first : y % p = x % p) (second : y % q = x % q) : False := by
    have divisor := Nat.lcm_dvd
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq two))
      (Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq first))
        (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq second)))
    have lower := Nat.le_of_dvd (show 0 < y - x by omega) divisor
    omega
  cases Nat.lt_or_ge a b with
  | inl less => exact False.elim (no_gap ha.1 hb.2 less parity.symm atp.symm atq.symm)
  | inr ge =>
    cases Nat.eq_or_lt_of_le ge with
    | inl eq => exact eq.symm
    | inr less => exact False.elim (no_gap hb.1 ha.2 less parity atp atq)

def inside (lo width n : Nat) : Prop := lo ≤ n ∧ n < lo + width

/-- A site owned by both participating divisor rows forces an exact sum identity
    when both corresponding anchors can divert to the other two anchors. -/
theorem two_orientations {lo width n a b c p q : Nat}
    (hn : inside lo width n) (ha : inside lo width a)
    (hb : inside lo width b) (hc : inside lo width c)
    (spacing : 2 * width ≤ Nat.lcm 2 (Nat.lcm p q))
    (parity : (n + a) % 2 = (b + c) % 2)
    (pn : n % p = b % p) (pa : a % p = c % p)
    (qn : n % q = c % q) (qa : a % q = b % q) : n + a = b + c := by
  unfold inside at hn ha hb hc
  apply same_three_residues (lo := 2 * lo) (length := 2 * width) (p := p) (q := q)
    (by constructor <;> omega) (by constructor <;> omega) spacing parity
  · rw [Nat.add_mod, Nat.add_mod b c p, pn, pa]
  · rw [Nat.add_mod, Nat.add_mod b c q, qn, qa, Nat.add_comm (c % q) (b % q)]

/-- A triply owned site spoils at most two orientations on its three distinct
    private anchors. Only two spacing tests and two sum parities are needed. -/
theorem exclude_third_orientation {lo width n a b c p q r : Nat}
    (hn : inside lo width n) (ha : inside lo width a)
    (hb : inside lo width b) (hc : inside lo width c) (ab : a ≠ b)
    (pr : 2 * width ≤ Nat.lcm 2 (Nat.lcm p r))
    (qr : 2 * width ≤ Nat.lcm 2 (Nat.lcm q r))
    (parityA : (n + a) % 2 = (b + c) % 2)
    (parityB : (n + b) % 2 = (a + c) % 2)
    (ownA : n % p = a % p) (ownB : n % q = b % q) (ownC : n % r = c % r)
    (atA : b % p = c % p) (atB : a % q = c % q) (atC : a % r = b % r) : False := by
  have first := two_orientations hn ha hb hc qr parityA ownB atB ownC atC
  have second := two_orientations hn hb ha hc pr parityB ownA atA ownC atC.symm
  omega

/-- A clean triple in a covered interval leaves one of its rows free to cover
    the immediate next integer. The unchanged rows are represented by retained. -/
theorem clean_triple_extension (retained : Nat → Prop) {lo width a b c p q r : Nat}
    (residual : ∀ n, inside lo width n → retained n ∨ n = a ∨ n = b ∨ n = c)
    (sharing : b % p = c % p) :
    ∀ n, inside lo (width + 1) n →
      retained n ∨ n % p = b % p ∨ n % q = a % q ∨ n % r = (lo + width) % r := by
  intro n hn
  by_cases last : n = lo + width
  · exact Or.inr (Or.inr (Or.inr (congrArg (fun z => z % r) last)))
  · have old : inside lo width n := by
      unfold inside at hn ⊢
      omega
    rcases residual n old with original | rfl | rfl | rfl
    · exact Or.inl original
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl sharing.symm)

#print axioms same_three_residues
#print axioms two_orientations
#print axioms exclude_third_orientation
#print axioms clean_triple_extension

end PrivateAnchorStability
