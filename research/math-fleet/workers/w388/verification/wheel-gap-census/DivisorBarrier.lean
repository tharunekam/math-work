prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Coprime

namespace WheelGap

/-- Two successive positive-or-zero natural representatives of the reduced residues. -/
structure AdjacentUnits (P a b : Nat) : Prop where
  leftUnit : a.Coprime P
  rightUnit : b.Coprime P
  ordered : a < b
  gap : ∀ x, a < x → x < b → ¬x.Coprime P

/-- Dividing two consecutive deleted residues by their common new prime again gives
consecutive old units.  In fact the multiplier can be any positive unit modulo P. -/
theorem adjacent_units_of_scaled {P q a b : Nat} (hq : 0 < q) (hqP : q.Coprime P)
    (scaled : AdjacentUnits P (q * a) (q * b)) : AdjacentUnits P a b := by
  refine ⟨scaled.leftUnit.coprime_mul_left, scaled.rightUnit.coprime_mul_left,
    Nat.lt_of_mul_lt_mul_left scaled.ordered, ?_⟩
  intro x hax hxb hx
  exact scaled.gap (q * x) (Nat.mul_lt_mul_of_pos_left hax hq)
    (Nat.mul_lt_mul_of_pos_left hxb hq) (hqP.mul_left hx)

/-- The old maximum gap controls every consecutive step in this quotient walk. -/
theorem quotient_step_size {q a b G : Nat} (hq : 0 < q)
    (bound : q * b - q * a ≤ G) : b - a ≤ G / q := by
  apply (Nat.le_div_iff_mul_le hq).2
  rwa [Nat.mul_comm, Nat.mul_sub]

/-- An increasing walk of units with every step at most h. -/
inductive UnitWalk (P h : Nat) : Nat → Nat → Prop where
  | single {a : Nat} (ha : a.Coprime P) : UnitWalk P h a a
  | snoc {a b c : Nat} (walk : UnitWalk P h a b) (ascending : b < c)
      (stepBound : c ≤ b + h) (hc : c.Coprime P) : UnitWalk P h a c

/-- A gap in the divisor wheel wider than h cannot be crossed by the quotient walk. -/
theorem divisor_barrier {P D h u v a b : Nat} (divisor : D ∣ P)
    (gap : AdjacentUnits D u v) (wide : u + h < v)
    (walk : UnitWalk P h a b) : a ≤ u → b ≤ u := by
  induction walk with
  | single _ => exact id
  | @snoc _ b c _ _ stepBound hc ih =>
    intro ha
    have hb := ih ha
    by_cases here : c ≤ u
    · exact here
    · exact False.elim (gap.gap c (by omega) (by omega) (hc.coprime_dvd_right divisor))

/-- A particularly short divisor barrier, valid for every q coprime to three. -/
theorem three_spaced_residues_hit_three (a q : Nat) (hq : q % 3 ≠ 0) :
    a % 3 = 0 ∨ (a + 2*q) % 3 = 0 ∨ (a + 4*q) % 3 = 0 := by
  omega

/-- Three consecutive old units divisible by q contradict the short-gap regime
when P is divisible by six. This is the two-deletion bound for actual old-wheel gaps. -/
theorem no_three_short_deleted {P q a b c G : Nat} (h6 : 6 ∣ P)
    (hq : 0 < q) (hqP : q.Coprime P) (small : G < 4*q)
    (ab : AdjacentUnits P (q*a) (q*b)) (bc : AdjacentUnits P (q*b) (q*c))
    (abBound : q*b - q*a ≤ G) (bcBound : q*c - q*b ≤ G) : False := by
  have ab' := adjacent_units_of_scaled hq hqP ab
  have bc' := adjacent_units_of_scaled hq hqP bc
  have hstep := (Nat.div_lt_iff_lt_mul hq).2 small
  have hab := quotient_step_size hq abBound
  have hbc := quotient_step_size hq bcBound
  have h2P : 2 ∣ P := Nat.dvd_trans (by decide : 2 ∣ 6) h6
  have h3P : 3 ∣ P := Nat.dvd_trans (by decide : 3 ∣ 6) h6
  have excludes {x d : Nat} (hx : x.Coprime P) (hd : 1 < d) (hdiv : d ∣ P) :
      ¬d ∣ x := fun h => Nat.not_coprime_of_dvd_of_dvd hd h hdiv hx
  have a2 := excludes ab'.leftUnit (by decide : 1 < 2) h2P
  have b2 := excludes ab'.rightUnit (by decide : 1 < 2) h2P
  have c2 := excludes bc'.rightUnit (by decide : 1 < 2) h2P
  have a3 := excludes ab'.leftUnit (by decide : 1 < 3) h3P
  have b3 := excludes ab'.rightUnit (by decide : 1 < 3) h3P
  have c3 := excludes bc'.rightUnit (by decide : 1 < 3) h3P
  have hlo := ab'.ordered
  have hhi := bc'.ordered
  omega

#print axioms no_three_short_deleted
#print axioms adjacent_units_of_scaled
#print axioms quotient_step_size
#print axioms divisor_barrier
#print axioms three_spaced_residues_hit_three

end WheelGap
