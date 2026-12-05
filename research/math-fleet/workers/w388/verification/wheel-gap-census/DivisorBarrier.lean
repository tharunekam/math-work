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
  | snoc _ _ _ hc ih =>
    intro ha
    have hb := ih ha
    apply Nat.le_of_not_lt
    intro crossed
    exact gap.gap _ (by omega) (by omega) (hc.coprime_dvd_right divisor)

/-- A particularly short divisor barrier, valid for every q coprime to three. -/
theorem three_spaced_residues_hit_three (a q : Nat) (hq : q % 3 ≠ 0) :
    a % 3 = 0 ∨ (a + 2*q) % 3 = 0 ∨ (a + 4*q) % 3 = 0 := by
  have aCases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have qCases : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have reduce (k : Nat) : (a+k*q)%3 = (a%3 + ((k%3)*(q%3))%3)%3 := by
    rw [Nat.add_mod a (k*q) 3, Nat.mul_mod k q 3]
  rw [reduce 2, reduce 4]
  rcases aCases with ha | ha | ha <;> rcases qCases with h | h <;> rw [ha, h] <;> decide

private theorem odd_step_eq_two {a b : Nat} (hab : a < b) (short : b-a < 4)
    (ha : ¬2 ∣ a) (hb : ¬2 ∣ b) : b = a+2 := by omega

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
  have hab' := odd_step_eq_two ab'.ordered (Nat.lt_of_le_of_lt hab hstep) a2 b2
  have hbc' := odd_step_eq_two bc'.ordered (Nat.lt_of_le_of_lt hbc hstep) b2 c2
  have hit := three_spaced_residues_hit_three a 1 (by decide)
  simp only [Nat.mul_one] at hit
  rcases hit with ha | hb | hc
  · exact a3 (Nat.dvd_of_mod_eq_zero ha)
  · apply b3
    rw [hab']
    exact Nat.dvd_of_mod_eq_zero hb
  · have hc' : c = a+4 := by rw [hbc', hab']
    apply c3
    rw [hc']
    exact Nat.dvd_of_mod_eq_zero hc

/-- All deleted old residues between two surviving endpoints, recorded through their
quotients. Consecutive scaled representatives must be adjacent in the actual P-wheel. -/
inductive DeletedRun (P q G : Nat) : Nat → Nat → Prop where
  | single {a : Nat} (ha : (q*a).Coprime P) : DeletedRun P q G a a
  | snoc {a b c : Nat} (run : DeletedRun P q G a b)
      (adjacent : AdjacentUnits P (q*b) (q*c)) (size : q*c - q*b ≤ G) :
      DeletedRun P q G a c

theorem deleted_run_quotient_walk {P q G a b : Nat} (hq : 0 < q) (hqP : q.Coprime P)
    (run : DeletedRun P q G a b) : UnitWalk P (G/q) a b := by
  induction run with
  | single ha => exact .single ha.coprime_mul_left
  | snoc _ adjacent size previous =>
    have step := adjacent_units_of_scaled hq hqP adjacent
    have bound := quotient_step_size hq size
    exact .snoc previous step.ordered (by omega) step.rightUnit

/-- The last D-unit before an impassable barrier is always within L of any starting unit.
For a periodic wheel with a barrier in each period, its largest component span has this
property: choose the rightmost unit in the component of the starting unit. -/
def BoundedComponents (D h L : Nat) : Prop :=
  ∀ a, a.Coprime D → ∃ u v, a ≤ u ∧ u ≤ a + L ∧
    AdjacentUnits D u v ∧ u + h < v

private theorem unit_period (D x k : Nat) : (x+k*D).Coprime D ↔ x.Coprime D := by
  simp [Nat.Coprime]

theorem adjacent_units_period {D u v : Nat} (gap : AdjacentUnits D u v) (k : Nat) :
    AdjacentUnits D (u+k*D) (v+k*D) := by
  refine ⟨(unit_period D u k).2 gap.leftUnit, (unit_period D v k).2 gap.rightUnit,
    Nat.add_lt_add_right gap.ordered _, ?_⟩
  intro t hlo hhi ht
  have reduced : (t-k*D).Coprime D := by
    apply (unit_period D (t-k*D) k).1
    have ht' : t-k*D+k*D=t := by omega
    simpa only [ht'] using ht
  exact gap.gap _ (by omega) (by omega) reduced

/-- A single normalized divisor-wheel gap gives an explicit bound on every component:
its span is at most the period D minus the width of that one gap. -/
theorem bounded_components_of_known_gap {D h u v : Nat} (pos : 0 < D)
    (normalized : u < D) (gap : AdjacentUnits D u v) (wide : u+h < v) :
    BoundedComponents D h (D-(v-u)) := by
  intro a ha
  have offset := Nat.mod_add_div a D
  rw [Nat.mul_comm D (a/D)] at offset
  have hr := Nat.mod_lt a pos
  have nextUnit := (unit_period D a 1).2 ha
  simp only [Nat.one_mul] at nextUnit
  have place (k : Nat) (left : a ≤ u+k*D) (right : u+k*D < a+D) :
      ∃ x y, a ≤ x ∧ x ≤ a + (D-(v-u)) ∧ AdjacentUnits D x y ∧ x+h < y := by
    have shifted := adjacent_units_period gap k
    have finish : v+k*D ≤ a+D := by
      apply Nat.le_of_not_lt
      intro inside
      exact shifted.gap _ right inside nextUnit
    exact ⟨u+k*D, v+k*D, left, by omega, shifted, by omega⟩
  by_cases side : a%D ≤ u
  · exact place (a/D) (by omega) (by omega)
  · apply place (a/D+1) <;> rw [Nat.add_mul, Nat.one_mul] <;> omega

/-- The actual new endpoint distance follows from the two old endpoint gaps and a
deleted run. The component bound applies to the divisor D, which may be much smaller
than P. -/
theorem lifted_gap_le_divisor_components {P q G D L left right a b : Nat}
    (hq : 0 < q) (hqP : q.Coprime P) (divisor : D ∣ P)
    (components : BoundedComponents D (G/q) L)
    (leftGap : AdjacentUnits P left (q*a)) (leftSize : q*a - left ≤ G)
    (run : DeletedRun P q G a b)
    (rightGap : AdjacentUnits P (q*b) right) (rightSize : right - q*b ≤ G) :
    right - left ≤ 2*G + q*L := by
  have hstart : a.Coprime D := leftGap.rightUnit.coprime_mul_left.coprime_dvd_right divisor
  obtain ⟨u, v, hau, span, gap, wide⟩ := components a hstart
  have walk := deleted_run_quotient_walk hq hqP run
  have hbu := divisor_barrier divisor gap wide walk hau
  have hspan : b ≤ a + L := by omega
  have scaled := Nat.mul_le_mul_left q hspan
  rw [Nat.mul_add] at scaled
  have leftOrder := leftGap.ordered
  have rightOrder := rightGap.ordered
  omega

/-- A directly usable one-gap version of the bound with no component oracle. -/
theorem lifted_gap_le_known_divisor_gap {P q G D u v left right a b : Nat}
    (hq : 0 < q) (hqP : q.Coprime P) (divisor : D ∣ P) (pos : 0 < D)
    (normalized : u < D) (gap : AdjacentUnits D u v) (wide : u+G/q < v)
    (leftGap : AdjacentUnits P left (q*a)) (leftSize : q*a-left ≤ G)
    (run : DeletedRun P q G a b)
    (rightGap : AdjacentUnits P (q*b) right) (rightSize : right-q*b ≤ G) :
    right-left ≤ 2*G + q*(D-(v-u)) :=
  lifted_gap_le_divisor_components hq hqP divisor
    (bounded_components_of_known_gap pos normalized gap wide)
    leftGap leftSize run rightGap rightSize

#print axioms lifted_gap_le_known_divisor_gap
#print axioms bounded_components_of_known_gap
#print axioms adjacent_units_period
#print axioms deleted_run_quotient_walk
#print axioms lifted_gap_le_divisor_components
#print axioms no_three_short_deleted
#print axioms adjacent_units_of_scaled
#print axioms quotient_step_size
#print axioms divisor_barrier
#print axioms three_spaced_residues_hit_three

end WheelGap
