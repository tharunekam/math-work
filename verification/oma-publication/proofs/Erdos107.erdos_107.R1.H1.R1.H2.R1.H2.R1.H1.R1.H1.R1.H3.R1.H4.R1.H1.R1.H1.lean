import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
A packet-coloring case of Erdős 107 on 16 ordered points.
Credit: @tharunekam. The W40 clause semantics and W93 reverse-unit-propagation
checker certify a contradiction under the negation of the four geometric outcomes.
-/

namespace W93Sem
def clauseEval {α : Type} (v : α → Bool) (c : List (α × Bool)) := c.any fun l => v l.1 == l.2
end W93Sem

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

def End3 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x, a < x ∧ x < b ∧ h a x b = s

def End4 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y, a < x ∧ x < y ∧ y < b ∧ h a x y = s ∧ h x y b = s

def End5 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y z, a < x ∧ x < y ∧ y < z ∧ z < b ∧
    h a x y = s ∧ h x y z = s ∧ h y z b = s

def Prefix3 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ a, a < b ∧ b < c ∧ h a b c = s

def Prefix4 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x a, x < a ∧ a < b ∧ b < c ∧ h x a b = s ∧ h a b c = s

def Prefix5 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x y a, x < y ∧ y < a ∧ a < b ∧ b < c ∧
    h x y a = s ∧ h y a b = s ∧ h a b c = s

theorem end3_intro {h : Coloring} {a b x : Point} {s : Bool}
    (ha : a < x) (hb : x < b) (hc : h a x b = s) : End3 h a b s :=
  ⟨x, ha, hb, hc⟩

theorem end4_intro {h : Coloring} {a b x y : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hb : y < b)
    (hc : h a x y = s) (hd : h x y b = s) : End4 h a b s :=
  ⟨x, y, ha, hx, hb, hc, hd⟩

theorem end5_intro {h : Coloring} {a b x y z : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hy : y < z) (hb : z < b)
    (hc : h a x y = s) (hd : h x y z = s) (he : h y z b = s) : End5 h a b s :=
  ⟨x, y, z, ha, hx, hy, hb, hc, hd, he⟩

theorem joined44_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End4 h a b true) (hq : End4 h a b false) : False := by
  rcases hp with ⟨x, y, hax, hxy, hyb, haxy, hxyb⟩
  rcases hq with ⟨u, v, hau, huv, hvb, hauv, huvb⟩
  exact hn (Or.inr (Or.inr (Or.inl
    ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, haxy, hxyb, hauv, huvb⟩)))

theorem joined35_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End3 h a b true) (hq : End5 h a b false) : False := by
  rcases hp with ⟨x, hax, hxb, haxb⟩
  rcases hq with ⟨u, v, w, hau, huv, hvw, hwb, hauv, huvw, hvwb⟩
  exact hn (Or.inr (Or.inr (Or.inr
    ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, haxb, hauv, huvw, hvwb⟩)))

theorem prefix3_intro {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hc : h a b c = s) : Prefix3 h b c s :=
  ⟨a, hab, hbc, hc⟩

theorem prefix4_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix3 h a b s)
    (hc : h a b c = s) : Prefix4 h b c s := by
  rcases hp with ⟨x, hxa, _, hxab⟩
  exact ⟨x, a, hxa, hab, hbc, hxab, hc⟩

theorem prefix5_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b s)
    (hc : h a b c = s) : Prefix5 h b c s := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact ⟨x, y, a, hxy, hya, hab, hbc, hxya, hyab, hc⟩

theorem true5_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b true)
    (hc : h a b c = true) : False := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact hn (Or.inl ⟨x, y, a, b, c, hxy, hya, hab, hbc, hxya, hyab, hc⟩)

theorem false6_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix5 h a b false)
    (hc : h a b c = false) : False := by
  rcases hp with ⟨x, y, z, hxy, hyz, hza, _, hxyz, hyza, hzab⟩
  exact hn (Or.inr (Or.inl
    ⟨x, y, z, a, b, c, hxy, hyz, hza, hab, hbc, hxyz, hyza, hzab, hc⟩))

theorem packet_no_alternation (x y z w : Bool)
    (hp : (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)) :
    (x = z → x = y) ∧ (x = w → x = y) ∧
    (x = w → x = z) ∧ (y = w → y = z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

end W40Coloring



namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

end W40Atoms

/- Combine this source with ColoringSemantics.lean and AtomEncoding.lean.
The standalone smoke artifact contains one Mathlib import and all three bodies. -/

namespace W40Rules

open W40Coloring W40Atoms

abbrev Unit := (W40Coloring.Point × W40Coloring.Point × W40Coloring.Point) × Bool
abbrev AtomClause := List (Atom × Bool)

def color (a b c : W40Coloring.Point) : Atom := .inl (a, b, c)
def auxiliary (tag : Fin 12) (a b : W40Coloring.Point) : Atom := .inr (tag, a, b)

def auxiliaryMeaning (h : Coloring) (tag : Fin 12) (a b : W40Coloring.Point) : Prop :=
  match tag.val with
  | 0 => End3 h a b false
  | 1 => End3 h a b true
  | 2 => End4 h a b false
  | 3 => End4 h a b true
  | 4 => End5 h a b false
  | 5 => End5 h a b true
  | 6 => Prefix3 h a b false
  | 7 => Prefix3 h a b true
  | 8 => Prefix4 h a b false
  | 9 => Prefix4 h a b true
  | 10 => Prefix5 h a b false
  | _ => Prefix5 h a b true

noncomputable def atomValue (h : Coloring) : Atom → Bool
  | .inl (a, b, c) => h a b c
  | .inr (tag, a, b) => by
      classical
      exact decide (auxiliaryMeaning h tag a b)

def UnitHolds (h : Coloring) (u : Unit) : Prop :=
  h u.1.1 u.1.2.1 u.1.2.2 = u.2

def UnitsHold (h : Coloring) (units : List Unit) : Prop :=
  ∀ u ∈ units, UnitHolds h u

def fixedUnits : List Unit :=
  [((6, 7, 8), false), ((7, 8, 9), false),
   ((5, 6, 7), true), ((8, 9, 10), true)]

theorem fixedUnits_hold {h : Coloring}
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) :
    UnitsHold h fixedUnits := by
  intro u hu
  simp only [fixedUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact h67
  · exact h78
  · exact hl
  · exact hr

theorem unitsHold_append {h : Coloring} {first second : List Unit}
    (hf : UnitsHold h first) (hs : UnitsHold h second) :
    UnitsHold h (first ++ second) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hf u hu
  · exact hs u hu

inductive Rule where
  | packet (a b c d : W40Coloring.Point) (slot : Fin 4) (bit : Bool)
  | noTrue5 (a b c d e : W40Coloring.Point)
  | noFalse6 (a b c d e f : W40Coloring.Point)
  | end3True (a x b : W40Coloring.Point)
  | end4True (a x y b : W40Coloring.Point)
  | end4False (a x y b : W40Coloring.Point)
  | end5False (a u v w b : W40Coloring.Point)
  | joined44 (a b : W40Coloring.Point)
  | joined35 (a b : W40Coloring.Point)
  | unit (a b c : W40Coloring.Point) (bit : Bool)
  deriving DecidableEq

/- Slots enumerate the increasing triples 012, 013, 023, 123 of a packet. -/
def packetTriple (a b c d : W40Coloring.Point) (slot : Fin 4) : Atom × Atom × Atom :=
  match slot.val with
  | 0 => (color a b c, color a b d, color a c d)
  | 1 => (color a b c, color a b d, color b c d)
  | 2 => (color a b c, color a c d, color b c d)
  | _ => (color a b d, color a c d, color b c d)

def Rule.clause : Rule → AtomClause
  | .packet a b c d slot bit =>
      let t := packetTriple a b c d slot
      [(t.1, !bit), (t.2.1, bit), (t.2.2, !bit)]
  | .noTrue5 a b c d e =>
      [(color a b c, false), (color b c d, false), (color c d e, false)]
  | .noFalse6 a b c d e f =>
      [(color a b c, true), (color b c d, true),
       (color c d e, true), (color d e f, true)]
  | .end3True a x b =>
      [(color a x b, false), (auxiliary 1 a b, true)]
  | .end4True a x y b =>
      [(color a x y, false), (color x y b, false), (auxiliary 3 a b, true)]
  | .end4False a x y b =>
      [(color a x y, true), (color x y b, true), (auxiliary 2 a b, true)]
  | .end5False a u v w b =>
      [(color a u v, true), (color u v w, true),
       (color v w b, true), (auxiliary 4 a b, true)]
  | .joined44 a b => [(auxiliary 3 a b, false), (auxiliary 2 a b, false)]
  | .joined35 a b => [(auxiliary 1 a b, false), (auxiliary 4 a b, false)]
  | .unit a b c bit => [(color a b c, bit)]

def Rule.Valid (units : List Unit) : Rule → Prop
  | .packet a b c d _ _ => a < b ∧ b < c ∧ c < d
  | .noTrue5 a b c d e => a < b ∧ b < c ∧ c < d ∧ d < e
  | .noFalse6 a b c d e f => a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f
  | .end3True a x b => a < x ∧ x < b
  | .end4True a x y b => a < x ∧ x < y ∧ y < b
  | .end4False a x y b => a < x ∧ x < y ∧ y < b
  | .end5False a u v w b => a < u ∧ u < v ∧ v < w ∧ w < b
  | .joined44 a b => a < b
  | .joined35 a b => a < b
  | .unit a b c bit => ((a, b, c), bit) ∈ units

instance instDecidableValid (units : List Unit) (r : Rule) : Decidable (Rule.Valid units r) := by
  cases r <;> dsimp [Rule.Valid] <;> infer_instance

theorem clause_of_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hm : (a, bit) ∈ clause) (hv : values a = bit) :
    W93Sem.clauseEval values clause = true := by
  apply List.any_eq_true.mpr
  exact ⟨(a, bit), hm, by simpa using hv⟩

theorem forced_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hn : W93Sem.clauseEval values clause ≠ true)
    (hm : (a, bit) ∈ clause) : values a = !bit := by
  have hne : values a ≠ bit := fun he => hn (clause_of_literal hm he)
  cases bit <;> cases he : values a <;> simp_all

theorem orientation_forced {h : Coloring} {clause : AtomClause}
    {a b c : W40Coloring.Point} {bit : Bool}
    (hn : W93Sem.clauseEval (atomValue h) clause ≠ true)
    (hm : (color a b c, bit) ∈ clause) : h a b c = !bit := by
  simpa [atomValue, color] using forced_literal hn hm

theorem noABA_clause_sound (values : Atom → Bool) (x y z : Atom) (bit : Bool)
    (hp : values x = values z → values x = values y) :
    W93Sem.clauseEval values [(x, !bit), (y, bit), (z, !bit)] = true := by
  cases hx : values x <;> cases hy : values y <;> cases hz : values z <;>
    cases bit <;> simp_all [W93Sem.clauseEval]

theorem packet_selected_noABA {h : Coloring} (hp : Packet h)
    {a b c d : W40Coloring.Point} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (slot : Fin 4) :
    let t := packetTriple a b c d slot
    atomValue h t.1 = atomValue h t.2.2 → atomValue h t.1 = atomValue h t.2.1 := by
  have hn := packet_no_alternation (h a b c) (h a b d) (h a c d) (h b c d)
    (hp a b c d hab hbc hcd)
  have allSlots : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hs := allSlots slot
  rcases hs with rfl | rfl | rfl | rfl
  · simpa [packetTriple, atomValue, color] using hn.1
  · simpa [packetTriple, atomValue, color] using hn.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.2

theorem clause_sound {h : Coloring} {units : List Unit} {r : Rule}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (hv : Rule.Valid units r) :
    W93Sem.clauseEval (atomValue h) r.clause = true := by
  classical
  cases r with
  | packet a b c d slot bit =>
      rcases hv with ⟨hab, hbc, hcd⟩
      exact noABA_clause_sound (atomValue h) _ _ _ bit
        (packet_selected_noABA hp hab hbc hcd slot)
  | noTrue5 a b c d e =>
      rcases hv with ⟨hab, hbc, hcd, hde⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      exact hn (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, habc, hbcd, hcde⟩)
  | noFalse6 a b c d e f =>
      rcases hv with ⟨hab, hbc, hcd, hde, hef⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hdef : h d e f = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      exact hn (Or.inr (Or.inl
        ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, habc, hbcd, hcde, hdef⟩))
  | end3True a x b =>
      rcases hv with ⟨hax, hxb⟩
      apply Classical.byContradiction
      intro hbad
      have haxb : h a x b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End3 h a b true := end3_intro hax hxb haxb
      apply hbad
      apply clause_of_literal (a := auxiliary 1 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4True a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b true := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 3 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4False a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b false := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 2 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end5False a u v w b =>
      rcases hv with ⟨hau, huv, hvw, hwb⟩
      apply Classical.byContradiction
      intro hbad
      have hauv : h a u v = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have huvw : h u v w = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hvwb : h v w b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End5 h a b false := end5_intro hau huv hvw hwb hauv huvw hvwb
      apply hbad
      apply clause_of_literal (a := auxiliary 4 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | joined44 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 3 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 2 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End4 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End4 h a b false := by
        exact of_decide_eq_true hright
      exact joined44_forbidden hn hl hr
  | joined35 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 1 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 4 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End3 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End5 h a b false := by
        exact of_decide_eq_true hright
      exact joined35_forbidden hn hl hr
  | unit a b c bit =>
      apply clause_of_literal (a := color a b c) (bit := bit)
      · simp [Rule.clause]
      · simpa [atomValue, color, UnitHolds] using hu ((a, b, c), bit) hv

end W40Rules


namespace W93Rup

abbrev Clause := List Nat

def Satisfied (p : Nat → Prop) (clause : Clause) : Prop :=
  ∃ l ∈ clause, p l

def Compatible (p : Nat → Prop) (mask : Nat) : Prop :=
  ∀ l, mask.testBit l = true → ¬ p l

def mark (mask l : Nat) : Nat := mask ||| 2 ^ l

theorem compatible_mark {p : Nat → Prop} {mask l : Nat}
    (hm : Compatible p mask) (hl : ¬ p l) : Compatible p (mark mask l) := by
  intro j hj
  by_cases h : l = j
  · subst j
    exact hl
  · apply hm j
    simpa [mark, Nat.testBit_two_pow, h] using hj

theorem compatible_seed {p : Nat → Prop} (xs : Clause) (mask : Nat)
    (hm : Compatible p mask) (hn : ∀ l ∈ xs, ¬ p l) :
    Compatible p (xs.foldl mark mask) := by
  induction xs generalizing mask with
  | nil => exact hm
  | cons x xs ih =>
    exact ih (mark mask x) (compatible_mark hm (hn x (by simp)))
      (fun l hl => hn l (by simp [hl]))

def run (db : Nat → Clause) (opp : Nat → Nat) (bound : Nat) (mask : Nat) :
    List Nat → Bool
  | [] => false
  | j :: js =>
    if j < bound then
      match (db j).filter (fun l => !(mask.testBit l)) with
      | [] => true
      | [v] => run db opp bound (mark mask (opp v)) js
      | _ => false
    else false

theorem run_conflict {p : Nat → Prop} {db : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {bound : Nat}
    (earlier : ∀ j, j < bound → Satisfied p (db j)) (hints : List Nat) (mask : Nat)
    (hm : Compatible p mask) (ok : run db opp bound mask hints = true) : False := by
  induction hints generalizing mask with
  | nil => simp [run] at ok
  | cons j js ih =>
    by_cases hj : j < bound
    · obtain ⟨l, hl, hp⟩ := earlier j hj
      have hfree : l ∈ (db j).filter (fun t => !(mask.testBit t)) := by
        apply List.mem_filter.mpr
        refine ⟨hl, ?_⟩
        cases hb : mask.testBit l with
        | false => rfl
        | true => exact False.elim (hm l hb hp)
      cases hs : (db j).filter (fun t => !(mask.testBit t)) with
      | nil => simp [hs] at hfree
      | cons x xs =>
        cases xs with
        | nil =>
          have he : l = x := by simpa [hs] using hfree
          subst l
          apply ih (mark mask (opp x)) (compatible_mark hm (hop x hp))
          simpa only [run, if_pos hj, hs] using ok
        | cons y ys => simp [run, hj, hs] at ok
    · simp [run, hj] at ok

theorem consequence {p : Nat → Prop} {db : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {bound : Nat}
    (earlier : ∀ j, j < bound → Satisfied p (db j)) (claim hints : Clause)
    (ok : run db opp bound (claim.foldl mark 0) hints = true) : Satisfied p claim := by
  apply Classical.byContradiction
  intro hn
  have none : ∀ l ∈ claim, ¬ p l := fun l hl hp => hn ⟨l, hl, hp⟩
  have zero : Compatible p 0 := by intro l h; simp at h
  exact run_conflict hop earlier hints _ (compatible_seed claim 0 zero none) ok

/-- An increasing row number makes an externally supplied proof trace acyclic. -/
theorem replay {p : Nat → Prop} {db hints : Nat → Clause} {opp : Nat → Nat}
    (hop : ∀ l, p l → ¬ p (opp l)) {base last : Nat}
    (inputs : ∀ i, i < base → Satisfied p (db i))
    (checks : ∀ i, base ≤ i → i ≤ last →
      run db opp i ((db i).foldl mark 0) (hints i) = true) :
    ∀ i, i ≤ last → Satisfied p (db i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hb : i < base
    · exact inputs i hb
    · exact consequence hop (fun j hj => ih j hj (Nat.le_trans (Nat.le_of_lt hj) hi))
        (db i) (hints i) (checks i (Nat.le_of_not_lt hb) hi)

end W93Rup



namespace W99Proof

def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
def lit0 : Array Nat := #[0x7b5462,0x101462,0x100162,0x100148,0x1f1554d,0x66554d,0x113f922,0x165f88,0x425648,0x129648,0x107f908,0x45dc20c8,0x45ef87e,0x5b407e,0x181e501,0x47de401,0x485e4e9,0x5af505,0x52fdf9,0x7807309,0x5e0d09,0x1c50d077,0x14bb0870d,0x10b709308f,0x600a35d,0x7a615d,0x7c610a7,0x171f0e30c7,0x1d50d30cf,0x4c980,0x13050c0,0x4a580,0x6a580,0x6a600,0x13856c0,0x5010b107,0x644466,0x170566,0x5e5611,0x11c713b11,0x5f4556,0x4a4556,0x119865,0x150658,0x5f457d8,0x1e058ca,0x1e074a,0x179a4a,0x7045bd8,0x5ea0a,0x1c569167,0x1796d17f,0x601d19,0x7a7519,0x7c7571,0x7c2171,0x16eb1cf1c3,0x16ff1db1d7,0x1d51d1df,0x766881,0x5e1e81ef,0x5eac7fe8,0x18bf20b85,0x18c72185,0x1dd2120f,0x18ff22321f,0x1ca242,0x72402,0x7241a,0x19510c,0x4610c,0x54a82,0x5c382,0x12d382,0x6eb0c,0x1adb82,0x1adbac,0x1d896cc,0x4e4cabc2,0x674489,0x12c339a,0x4b2c95da,0x139c1a,0x139c2c,0x13db2df8d,0x129384,0x13d384,0x4f6944,0x4bec9dc4,0x1789cea,0x50ccc1ec,0x145b32f8d,0x674950,0x1a1710,0x536e85c,0x539e650,0x517091,0x517099,0x12928f25,0x149a525,0x602eb95,0x1d1b9c,0x157f31b29f,0x1d9a92ef,0x1dda933f,0x1b5512,0x6e4b52,0x724d52,0x724d74,0x514f1f2,0x736c52,0x734f2f6,0x4f5ce2d2,0x13dd14,0x149d14,0x524fbd4,0x1e2c46,0x182f46,0x182f76,0x549d00c6,0x1e8c46,0x1eb046,0x1d1412d,0x513cc74,0x1f0c76,0x5e3e3b5,0x14139b9,0x16534135]
def lit1 : Array Nat := #[0x61515e,0x524f5e,0x634f5e,0x18dd1e,0x168f3d3fd,0x108fce0,0x645148,0x1492a0,0x6c2a0,0x6cd20,0x6cd22,0x10100c8,0x101348,0x113640b,0x155288,0x46288,0x46908,0x46922,0x68520c8,0x454a41,0x455662,0x1ad4a341,0x14af2b2,0x522b2,0x1492ae2,0x4652cf2,0x1214d43f,0x12959447,0x13146b51,0x16a451,0x1d1936,0x52dd1ef6,0x1354c355,0x4e4cb4bf,0x1a0c4eb,0x7a5034d7,0x1abc4db,0x1abc4e3,0x42695d,0x1b385d,0x10148cc,0x1116561,0x10168cc,0x113e61,0x113e52b,0x46e0c,0x4698c,0x469ba,0x68570cc,0x1ad5e365,0x14b852f,0x5eddf7a,0x6d556fc,0x1b158769,0x585cf563,0x15cb716d,0x6e716d,0x1315ab75,0x16a675,0x5a5d379,0x1d19be,0x1357d79,0x5c5f75eb,0x4e6135ff,0x1018161b,0x446068,0x1118de8,0x111ade8,0x5a0e16a,0x41626a,0x5866f01,0x580901,0x580966b,0x16d767b89,0x12d6ef673,0x6e69705,0x6e0905,0x5c6e76db,0x475c0c2,0x475cac2,0x5cde542,0x6d6542,0x151c4c2,0x151cec2,0x601c491,0x12577b0d,0x5271b0d,0x1197230d,0x5274399,0x11974b99,0x177f100,0x131100,0x456740,0x694611,0x16a740,0x6a5dac0,0x635de4c0,0x4d5ecc6,0x191b7afa5,0x1dd7aba9,0x61bd61d,0x1b94b1,0x1877614,0x60fdf6d4,0x4a5621,0x169621,0x630ca56,0x4b605d6,0x1d5c1813,0x18ffb925,0x1d9bd25,0x12d82fb9,0x1e1c1bd,0x5c84783b,0x1cd88787b,0x1cdc9c5,0x5cc9c5,0x1e58b789b,0x4ed58e7,0x5cd98fb,0x4ee1dd,0x4ee593f,0x659e56ce,0x1e9c10,0x1edc10,0x1f1c10,0x7d4e50,0x7e4e50]
def lit2 : Array Nat := #[0x12e3590d,0x169150d,0x132b5d0d,0x5cb8e,0x129b8e,0x66b8e,0x1d864e,0x4f6c64e,0x4b474e,0x1e184e,0x4cc2c,0x1a396c,0x17ba6c,0x1f3b6c,0x42f5c5,0x48f9c9,0x5c010,0x129010,0x66010,0x76590,0x12d610,0x78490,0x522c98d0,0x4c122,0x135122,0x68922,0x5e2a2,0x4e4862,0x108655,0x181a55,0x1f26cd,0x4831d1,0x10bad5,0x483dd9,0x6a41dd,0x4c114,0x135114,0x68914,0x5e294,0x664a6d4,0x4e4854,0x108611,0x181a11,0x1f9a11,0x482eb59,0x1016915,0x6a2515,0x1096d5d,0x191334be1,0x68d2e,0x427119,0x48311d,0x145791d,0x1058161,0x42eb0,0x60330,0x7e330,0x483df1,0x4c700,0x135700,0x68d00,0x18dd00,0x178a40,0x195980,0x7c980,0x664e0c0,0x4e4e2c0,0x109c56,0x60d96,0x7ed96,0x674f2d6,0x684f4d6,0x5c2cb58,0x120c58,0x695d58,0x5e2dd58,0x515e58,0x101e12,0x1ade12,0x5250ed2,0x1a9f52,0x535f52,0x416052,0x109453fd,0x1c18565,0x18cb8565,0x19434b326b,0x42e84,0x60304,0x7e304,0x6853cc4,0x5bad40c4,0x5bcd42c4,0x122264,0x69548e4,0x516364,0x10178a,0x1a978a,0x52554ca,0x1aa44a,0x53644a,0x4155aca,0x6d55cca,0x426572,0x18a3f32,0x6e564f2,0x6f566f2,0x1515d321,0x483d2bb,0x101086,0x1a9086,0x1ad086,0x52596c6,0x1a9046,0x6c5046,0x4159cc6,0x6d59ec6,0x10981a,0x6e5a6da,0x6f5a8da,0x1c16ab2d3,0x18e380b30b,0x151b125,0x192b4d25,0x15187b6d,0x42e9c,0x6753adc,0x122274]
def lit3 : Array Nat := #[0x17ab53336b,0x7254b05,0x1311505,0x741905,0x4c8561,0x1418561,0x48463b3,0x72298,0x131898,0x74518,0x76518,0x6a6558,0x6b6658,0x16a43c3,0x4c9d69,0x686bb69,0x683543b,0x13b671,0x503971,0x5c3d75,0x113a75,0x48464d3,0x72288,0x1a5288,0x17eb288,0x17f3288,0x131888,0x74508,0x6a6548,0x6b6648,0x5a930,0x628c770,0x6e5a6f0,0x6f5a8f0,0x4c9d4eb,0x4e6cb79,0x506d379,0x1f2651b,0x4c2d15,0x683515,0x13b619,0x503919,0x5c83b563,0x133857b,0x725a7d,0x4eb17d,0x5c3d81,0x113a81,0x17845f3,0x4c986,0x7c986,0x141986,0x18d3986,0x636c846,0x1a1d8c6,0x63cddac6,0x4e7838d,0x5078b8d,0x5c79b91,0x447a391,0x188bc8a,0x6e5f6ca,0x6f694a,0x130b62,0x1f0b62,0x1a0d62,0x190bd14,0x4ed94,0x140e54,0x64ce0cd4,0x194b84b66b,0x1338683,0x1c96a4,0x13ac64,0x142d64,0x5c3d1d,0x113a1d,0x17846e3,0x1784843,0x4ef38,0x141078,0x1723eda,0x11315a,0x1790b5,0x5e13a,0x1784c5,0x4dbe0080,0x4260080,0x4e3e0080,0x4e7e0080,0x4ebe0080,0x165e1080,0x4356080,0x5b56080,0x505d6080,0x507d6080,0x509d6080,0x50bd6080,0x143fe5080,0x146701080,0x147701080,0x148701080,0x149755080,0x14a755080,0x14afe9080,0x14c7ed080,0x14d7f1b00,0x11159b00,0x152759b00,0x189f5b00,0x58ffe7340,0x1255db80,0x1295db80,0x1787fdb80,0x17b72ffb80,0x62425252,0x571c25252,0x591d97452,0x1250df92,0x1290df92,0x17976df92,0x659d33f552,0x4944536a,0x4a44536a,0x70569f66a,0x641d73f76a,0x1c1a15145,0x18d7a15145]
def lit4 : Array Nat := #[0x170e3d69,0x102a8169,0x1b9e207cd,0x110022fd1,0x19930a31,0x15998a31,0x6b545431,0x1d87706d,0x781b26d,0x4e18c71,0x7818c71,0x1b12a22,0x1588422,0x6f48422,0x1608422,0x170e422,0x40a9462,0x1b9e15d5,0x110019d9,0x6c4887c,0x15881bc,0x16081bc,0x170e1bc,0x1b9e55dd,0x110025e1,0x165e92e5,0x1c958875,0x4080e75,0x402da5e9,0x4402aed,0x44020f1,0x11002df5,0x740d282,0x118c282,0x644c282,0x654c282,0x54fcc282,0x664c282,0x1557377282,0x5666282,0x571e6282,0x15d78d282,0x15e78d282,0x160f45282,0x67524142,0x57524142,0x68524142,0x1d934142,0x1390502,0x1e10502,0x1a511502,0x178f11502,0x1a911502,0x1ad51502,0x1b1427502,0x15855042,0x7051bd042,0x1711dd042,0x10066142,0x6774c1a,0x5774c1a,0x6874c1a,0x761dc1a,0x1386c9a,0x1e06c9a,0x1a991c9a,0x7056bca7da,0x161298979,0x182f298979,0x15880935,0x16080935,0x170e0935,0x715e337f9,0x110035ffd,0x138633e,0x1e0633e,0x58559be,0x11185ce9fe,0x161294d14f,0x1b12a24,0x1588424,0x6f48424,0x1608424,0x170e424,0x1b9dfc464,0x1b9e1539,0x645de1539,0x448f747f39,0x11001916f,0x1b122101,0x5620601,0x5820601,0x5c38601,0x1100251af,0x1b9e927d,0x165e927d,0x448b774f1df,0x1c95883d,0x4080e3d,0x4402a81,0x44020217,0x11002d227,0x657d81d14a,0x1608414,0x11001985,0x6c48872,0x1100252b7,0x4080e09,0x4402a2ff,0x44020347,0x11002d357,0x6c57740d,0x6d761d0d,0x161291d0d,0x6c4884c,0x158818c,0x160818c,0x170e18c,0x40aa54c,0x1c579566,0x4081666,0x11002545,0x162d764d,0x11006ef3e7,0x6e7a4a8,0x597a4a8,0x1ba07dc3e8,0x11217dc9e8]
def lit5 : Array Nat := #[0x428b774f3f7,0x19daa809,0x111a1509,0x428f776f09,0x110c8971,0x109c8d71,0x10849175,0x109c9979,0x4211a477,0x4210c497,0x10846ef507,0x4285f727517,0x19daa881,0x111a1581,0x109c8d527,0x108491537,0x4211a5b7,0x4210c5d7,0x44957df6ff,0x110c82785,0x109c82f85,0x108485771f,0x108495747,0x110caa8,0x4272668,0x4211a15,0x4210c89,0x108432a,0x1aa3be3,0x11d880,0x4b452f2,0x4b45ef4,0x11d908,0x47554a,0x4b4d8fa,0x1aabbeb,0x1d2396b,0x11935,0x11939,0x11941,0x4c454f2,0x4c460f4,0x131243b1,0x48564a,0x485878,0x1210d3d,0x4e247800,0x4e59600,0x4e61880,0x13835476,0x4e36ff08,0x4e3b7908,0x1383554a,0x1ab3bf3,0x1d2b973,0x1a1d5,0x1a1e5,0x1b9240,0x14856f2,0x14862f4,0x521d335,0x6ef88,0x1b804a,0x1b8178,0x148dcfa,0x523eb39,0x5251341,0x153e800,0x5401600,0x5405880,0x151f5476,0x5465f08,0x5469908,0x1abbbfb,0x1d3397b,0x197fe9,0x495340,0x49495c8,0x49574a,0x1c0defa,0x703c3b9,0x70433c1,0x704e3d1,0x1d375d600,0x1ac3c03,0x1d3b983,0x6ca9,0x6cc9,0x6cd9,0x6c45,0x1c0712ba5,0x6b1e6e1,0x4625f800,0x4629f600,0x462d7880,0x118c3d240,0x118c7d340,0x119b453de,0x1184463f6,0x46387f08,0x466d908,0x4643ff88,0x1184404a,0x4698178,0x461165b5,0x11a669bd,0x11a67d3d,0x1acbc0b,0x1d4398b,0x198fed,0x4a44dc0,0x4a4a9ca,0x129447c5,0x1c0f75345,0x751de459de,0x1d4b993,0x50ad,0x50cd,0x50dd,0x50f1,0x50f5,0x50f9,0x56277800,0x562b7600,0x158bfff40,0x158d1c4bc0,0x159d455de,0x15913c57de]
def lit6 : Array Nat := #[0x440df1b9,0x1126f92d,0x448919f2d,0x11161e7bd,0x4461798,0x4469418,0x111e5158,0x440df18,0x448929fc1,0x11265dc5,0x4459b6e,0x11055c6e,0x11255d6e,0x448df46fc9,0x448d81cd,0x111651fd1,0x112868d5,0x44996ffd9,0x448c7757dd,0x1d5399b,0x6972,0x6978,0x1b13b7400,0x1b181886,0x1ad3c13,0x1d5b9a3,0x19a71d3,0x6c800,0x6cf86,0x6c90c,0x1212e3e1,0x484faf2,0x6c113d,0x48544f8,0x12905780,0x12909400,0x12911886,0x1adbc1b,0x1d639ab,0x19af1db,0x6b4046,0x6b544c,0x12537b35,0x12554bfd,0x1256531bb,0x1d674e7886,0x1ae3c23,0x1d6b9b3,0x4676,0x11941,0x467a,0x6b9d55a,0x1c2738335,0x4a387780,0x4a3cf400,0x4a7d800,0x4a4ef886,0x4a85f86,0x1295fc046,0x4a65f90c,0x129a1d44c,0x12a14170,0x1aebc2b,0x1d739bb,0x11d1a3,0x11d1eb,0x11d203,0x139240,0x138a9c6,0x13965a,0x4e327e5,0x54333e9,0x13995c,0x15100f2,0x15118f6,0x15148f8,0x13a818f,0x545a341,0x13aa1bf,0x151d4fa,0x4865400,0x48447800,0x48467f00,0x1228f86,0x122a90c,0x1227555a,0x48a0170,0x48a825c,0x489d7d39,0x122a113d,0x1af3c33,0x1d7b9c3,0x1a920b,0x1a921b,0x6bdd340,0x70ddd6fa,0x6d517c95c0,0x6d563c046,0x1afbc3b,0x1d839cb,0x52ed,0x52f5,0x521ab,0x521f3,0x52213,0x52223,0x70fd1cf6,0x1aff597197,0x4261780,0x4269400,0x109e5140,0x4244f800,0x420df00,0x10925d240,0x1092bd340,0x4298a1c6,0x10a34afcc,0x429190c,0x10962ef31,0x42152f731,0x10a8565a,0x4299770,0x10a4425c,0x109a7cf1dc,0x4259b74,0x10855c74,0x10a55d74,0x429943739]
def lit7 : Array Nat := #[0x4068270,0x408df46fc9,0x4063f4d72d,0x101f582d,0x10055d72,0x101e1d49f2,0x101e7d4bf2,0x406a231,0x10064835,0x409589d5,0x10086639,0x1d8b9d3,0x68cd,0x68d1,0x68d9,0x68dd,0x109dbfe29,0x428dfd29,0x42813bfc1,0x428d407c5,0x42910df0,0x10874270,0x10876231,0x4290835,0x10a66639,0x1b03c43,0x1c47653d,0x1b073b741,0x1b0bc4b,0x713cfade,0x1b0f60c,0x1b13c53,0x1a53c741,0x1a9433e1,0x69434c,0x1a954b49,0x1d939db,0x4954,0x4978,0x497c,0x1ad7960c,0x1ad7c7216,0x1b1bc5b,0x1d9b9e3,0x19e7333,0x1b9a5e,0x4e09e5,0x1b9b54,0x139c4c,0x4e8b6,0x4e5874d,0x1b968f8,0x138460,0x139a3fa,0x1b9d4fc,0x1b11160c,0x1b17cf216,0x1b23c63,0x1da39eb,0x19de9,0x19d33b,0x12902de,0x1291ad4,0x12922f4,0x4a52bed,0x1b159f6,0x6c58f4d,0x1b217a,0x129d6fc,0x4a77b59,0x6c9101,0x4a81b313,0x6d61434c,0x1b591216,0x1b2bc6b,0x1dab9f3,0x6a45,0x6a55,0x6a343,0x6a353,0x5039b3d,0x14104de,0x1411cd4,0x14124f4,0x1416cf8,0x445ef51,0x111f60,0x111a7fa,0x11057e,0x441901,0x5080b30b,0x111a5d,0x4487f327,0x442134f,0x521575f1,0x149a8b6,0x5268460,0x5219216,0x14a5627e,0x14886661,0x1b33c73,0x1db39fb,0x19ff35b,0x1191ed4,0x11926f4,0x464bb45,0x4657349,0x5c5f751,0x465fb55,0x4667bf5,0x172060,0x5c6e7f9,0x4678b59,0x467ab2fb,0x172401,0x5c1d5d,0x6e64216,0x6e666661,0x1dbba03,0x1a073fb,0x6f5e5805,0x1bd6870d05,0x1b3bc7b,0x1dc3a0b,0x1a169,0x1a16d,0x1b3f7105,0x1c7f52365]
def lit8 : Array Nat := #[0x180244,0x18161e4,0x69568e6,0x60a8c,0x181d5a,0x695d4f8,0x18077a,0x58a9850,0x161d4050,0x16074144,0x1609555c4,0x1609597cc,0x581db28,0x1b43c83,0x1dcba13,0x1a17fd,0x5652b3d,0x18959c4,0x18963e4,0x1596ae6,0x5666bb5,0x1899bcc,0x18845a,0x566c3c1,0x159d6f8,0x18887a,0x5681be9,0x4e444050,0x4e484144,0x13921b28,0x1b4bc8b,0x1dd3a1b,0x7249,0x7255,0x7259,0x72493,0x10141d0,0x4e5333d,0x1015bc4,0x10165e4,0x1396ce6,0x4e5d341,0x405d745,0x405efa9,0x1019dcc,0x101e5a,0x4e6bbb9,0x406cfc5,0x406dfc9,0x139d8f8,0x10065c,0x4e7834d,0x4e80be1,0x100a7c,0x4087ff1,0x4091f5,0x4e8c3f9,0x10305d,0x109e4050,0x10865954,0x109e1da54,0x109e7db54,0x10a14144,0x108a4244,0x10b05cf45,0x4229a8c,0x10a4445a,0x422d6afbd,0x4285b28,0x108b455c,0x10b07d51,0x42c257e,0x1b53c93,0x1ddba23,0x74ad,0x74d5,0x7447b,0x744bb,0x12143d0,0x121c44,0x12167e4,0x1296ee6,0x4a5db41,0x4a5fb49,0x12034c,0x121a9da,0x4a6ebcd,0x4a78b4d,0x4881d1,0x4a7ab55,0x12227a,0x48bbc,0x4a853ed,0x4a8e359,0x48315d,0x4a93b4ab,0x11835850,0x119dbd954,0x119e3da54,0x11a05b54,0x46b8244,0x11aea8c,0x4689b28,0x11a33c55c,0x46317d51,0x118c657e,0x1de3a2b,0x1a2fd9,0x1da35c44,0x1da3434c,0x769dbbc,0x76a18e7477,0x1deba33,0x5eb1,0x5edd,0x5e483,0x5e4a3,0x5e4c3,0x14a6455c,0x14a3bc65c,0x529925e5,0x14a49cb7e,0x52358f747f,0x52359d49f,0x5235a14bf,0x1b5bc9b,0x1df3a3b,0x1a3f523]
def lit9 : Array Nat := #[0x1a3fe9,0x129102,0x4a7641,0x1c9f62c,0x1292b0,0x6f435742,0x6f4a016,0x1b63ca3,0x1dfba43,0x195ed,0x1955cb,0x697841,0x131fac,0x4c5deee,0x1a51b0,0x13181b51,0x77fc6016,0x1b6bcab,0x1e03a4b,0x1254d,0x125f1,0x1255d3,0x1399dc2,0x546bbc9,0x4e6df49,0x546ac,0x15006e,0x546ddd,0x139c55,0x5486be5,0x4e1559,0x139e5cf,0x199c102,0x19877a45,0x6669016,0x199e77fd1,0x1b73cb3,0x1e0ba53,0x1a575fb,0x6467bc5,0x1419fc2,0x506e749,0x19196e,0x64054d,0x140270,0x647551,0x501155,0x501959,0x6811102,0x6809016,0x6885757cd,0x1a246072,0x1e13a5b,0x199d5,0x199603,0x70643e072,0x70608df5,0x1e1ba63,0x62d9,0x62fd,0x625e3,0x6260b,0x488ef6145,0x48890de1,0x12084772,0x120c8f7f9,0x120c92f5df,0x483205ff,0x1b7bcbb,0x1cbffb4,0x6a46657,0x6a5e76,0x1b83cc3,0x1b16b4,0x1b16d65b,0x52704,0x5283f66f,0x149f76,0x148578,0x149e6c7,0x1b8bccb,0x1b50563b,0x1b575663,0x4b4444,0x4b4678,0x4b617a,0x1e23a6b,0x1a6f643,0x789e08d61,0x1b93cd3,0x1e2ba73,0x1a7764b,0x735ddcf4,0x6e5cc6f7,0x6a890d5d,0x6a21704,0x1a88477a,0x6a3206ef,0x1b9bcdb,0x1e33a7b,0x69ffe,0x1b9f180,0x1b9873733,0x6e62ed8,0x1e3779280,0x1ba3ce3,0x1e3ba83,0x675a,0x19d01,0x6e9da40,0x739e30d8,0x1397d280,0x13915180,0x13979c7c,0x1babceb,0x1e43a8b,0x1a165,0x1a105,0x6ebc240,0x4d632d8,0x4d638da,0x13591b01,0x13d887280,0x13d19180,0x4f645c7c,0x1bb3cf3,0x6b5fbc0,0x6b60dfc]
def lit10 : Array Nat := #[0x1bb784f717,0x568f376b,0x56d578b,0x1bbbcfb,0x1e4ba93,0x10d773,0x10d793,0x10d7b3,0x10d7bb,0x1bbf7f7a9,0x1f591377b,0x688a745a9,0x68d14970f,0x1a00c9727,0x1a00093d,0x1a00d97af,0x1bc3d03,0x1bc789745,0x1d078c3b9,0x1bcbd0b,0x1e989f45,0x1f905bd,0x1e990749,0x7e5562,0x1bd3d13,0x115cdb9,0x11551bd,0x1edd149,0x45648e2,0x11596385b,0x7b40c9,0x1bdbd1b,0x1d1f5186b,0x1bdf93788f,0x1e53a9b,0x1e5cd,0x1e551,0x16994f90f8bf,0x5a40098cf,0x5a40d94d,0x16fb,0x17c3,0x161f,0x1867,0x1953,0x175f,0x10fb,0x17d3,0x1627,0x1947,0x180f,0x1703,0x172b,0x1807,0x1a7f,0x1e33,0x1b9f,0x1713,0x173b,0x1cdb,0x1637,0x16b7,0x10b3,0x11b3,0x12bb,0x13b3,0x14d3,0x18db,0x1cbf,0x1b7b,0x1657,0x193f,0x17a3,0x179b,0x1723,0x174b,0x171b,0x1743,0x186f,0x7a90e7d,0x1c579e0fa92c55766b79913bb,0x7a6b4bff64b0d9eb6e31351d,0x647ff65f,0x159250163a,0x6d6029b5f,0x409568fc15523b79398d9d,0x40564a492f1ff27d2,0x1a5a9a2ee3112354af73dab1,0x18ef816908919b86,0x4059919d1a039,0x404ad4a6239,0x7144fdb143331c155d7765b8725,0x409525,0x10021d7,0x10377f660cc96dd6a8a0e6,0x100205dd89,0x1006ddfc36609eccc849966d,0x40f06fb44bbc36c8498b4e,0x100205dd,0x40f06fb42dc0498ef1db2,0x4030ec6ff139b,0x103c1bed194b4c126,0x100205,0x40084b27,0x100210cc17,0x4008c247,0x1f197ead7418119,0x4008c7d,0x100210c,0x40084,0x1002,0x402121151ee136a85,0x100a212213d4f9052e219,0x4021211c147b84d756d,0x1010a1473389cee,0x100a21269f11996947b8ad,0x101050688e28f1d,0x402887285418e,0x402185947b81aa85,0x4a21c2100b67f55f3dd8f,0x100a212a51199694,0x100a40d5c71411806061e1,0x10105d0921,0x100a4176c1d09,0x5c418186cd575,0x100a20d5c715976061,0x101063d7401c5f4073d21,0x4000fe1]
def lit11 : Array Nat := #[0x63fee8917243e70bf8,0x406a63a078f4193a,0x40686b88666a4d4e394511e32,0x4049a1b6b8866353a045b911,0x4035452541,0x6e81564e9e,0x1026353a0ea48c42c78ef,0x10120b54aa0a4f1f6,0x13957d64832f9bb47a,0x10113d20867e7b5,0x40482d51b6918104ee9,0x401908a29b88669154b497fd72,0x4049a1b6b88668104e45b935,0x10065208a29da4789154e,0x18730a60d78749bd,0x401948228a7691e24,0x14809823aa0d49,0x406b0481d,0x14809823aa89,0x14809823aa,0x10023a2212,0x10288ae21733811b296a49,0x420de005c18b4a,0x400a22131f4378c51101a57062d,0x406882150c706e9,0x10022006050c706,0x40088801637c25,0x400886d11dd,0x100223c11,0x40088f22,0x100223c,0x1ba14b580dfd59d2a05,0x4008885420d2a19454,0x4008825dd,0x4008825,0x10022394651,0x1fd8b4a1a3d84e7,0x40088e5,0x10022341946c,0x40088d12,0x40088d06,0x1002234,0x40088,0x10021d0915c0c695c7147,0x1e0730301aa70db1faef39,0x400876f4256454c75,0x1955a8b0479,0x10824b4c19c3d,0x1002092d95ed155b0a0c69194,0x5ac2812c63a,0x1691ad670a0e44b18,0x10021d095915c0c696d,0x400b87b4639604,0x10021d15be1,0x101a580781ca523814d65,0x102850c505f1,0x101039e6161c415058ad68c562,0x100240e7aa63071,0x100242830a5e6163009b11a0455c04705,0x1002416a0a5e61b18c026c468115,0x100240e7ac630,0x1002f1,0x1002610654d7addec,0x100229031297,0x4008a40c5e,0x4068a419564d1377ea,0x10023139852931124985f,0x100229031,0x1002290124d1,0x1002290124,0x40698128b019fa,0x4008a404,0x4008a7aa,0x407a4e919e0,0x4008a7ba,0x100229e89b,0x100289f,0x1002292,0x4008a,0x110c706ddf7d5d,0x10041963d5d71f4c,0x4010f5c24f,0x4010658f575c,0x111601792739519d8e,0x40116c86420179,0x10045b2094b5,0x40132190974f7e,0x10045b28d1909411,0x1004c8c094d9c11f,0x4010c09473e25890d,0x4010c09473e2589,0x40101628d91f,0x4011a314fa2831bfc,0x100458253e898,0x40116094fa2,0x100458253e,0x1d04,0x103b1d,0x109399,0x10d30cf,0x1f24,0x7c143,0x1ad9d,0x1ada1,0x19d31,0x1183a9,0x11e31df,0x121320f,0x4223f,0x4a0d2,0x16d4d,0x14373bb,0x50eda,0x14abc1,0x1054eb,0x171503,0x5d66,0x17551,0x724a,0x15b3c9,0x15f75eb,0x16135ff,0x54cd,0x78cd,0x168365f,0x16e76db,0x1737d9,0x17cfd9]
def lit12 : Array Nat := #[0x181f77b,0x177f35,0x18bf35,0x763d,0x187781b,0x183f41,0x182745,0x18c745,0x184749,0x1e1e,0x62dd0,0x190755,0x4695b,0x1c965,0x1d169,0x6275,0x6879,0x4881,0x62a5,0x66ad,0x68b5,0x48bd,0x19be,0x4f2fe,0x68e1,0x111e5,0x48f9,0x70fd,0x1622,0x5230b,0x4801,0x14eb01,0x151b36b,0x70373,0x1626,0x5211,0x5e15,0x5015,0x4f48,0x5fac8,0x1608,0x14b0,0x149563,0x7a57b,0x5e21,0x5021,0x545f3,0x1e9a,0x535a,0x545a,0x634da,0x52763,0x18ab41,0x18b37e3,0x1498,0x7a683,0x5e31,0x5031,0x546e3,0x54843,0x191b4d,0x192b51,0x5576,0x5676,0x1510,0x5459,0x42280,0x42900,0x108240,0x10803af,0x1382,0x42a84,0x4212c,0x4212e,0x108441f,0x10840d,0x108442f,0x4243fe9,0x42477ed,0x424aff1,0x4258c,0x5872b1,0x16df1c,0x4671dd,0x17db9c,0x11d85,0x468925,0x788d,0x191d20,0x195395d,0x11a65c,0x11a09d,0x465da1,0x4d9c0,0x151f280,0x1527280,0x1537280,0x128053f,0x1547280,0x555cddc0,0x15b7900,0x10245c7,0x575c140,0x41405e7,0x400960f,0x4a4e,0x1c8e,0x4b4e,0x597cefce,0x74a84,0x1a84777,0x13912c,0x178f12c,0x1b847b7,0x447bf0d,0x119f5,0x131629,0x4c5b2,0x13162d,0x4c29f5af,0x4635fa9,0x4619b9,0x11dc1,0x4625c5,0x78cd,0x1d5d20,0x4673c,0x11a0d9]
def lit13 : Array Nat := #[0x100aa1,0x58c1,0x103170,0x1cd404,0x1004d9,0x100add,0x1e17bf647,0x17b639,0x11d12e,0x100870,0x12d404,0x4012a,0x100a31,0x4045507,0x101658,0x48404,0x103639,0x4012e,0x100a5d7,0x5952,0x5c3ca55,0x40857,0x4065,0x5ae0a,0x40110,0x100a49,0x402b8,0x1aaf89,0x10bc15,0x428bc,0x13bc85,0x10b4bd6,0x10a6d3f,0x1094b5,0x5440f0d,0x14a454,0x1f8e,0x7e95bd,0x6b5d6,0x5e64e9,0x495e4e,0x1c1f99,0x404764,0x4ef101,0x50fd601,0x1aef19,0x4e05f5,0x511c156,0x41519e6,0x1af7b1,0x1c379d,0x145fd7fa9,0x132421,0x138cf9,0x4c41715,0x13113d6,0x4caa6,0x4c3119,0x132263f,0x148c11,0x763e011,0x6c1ce,0x765dc,0x54767dc,0x1c67c9,0x1b27d1,0x769dc,0x1c6fd5,0x149cdaf,0x721e8,0x1b47437,0x1c8f43b,0x5229dd7,0x5e8152f,0x602981,0x1de712a,0x40def4bf,0x1ca751b,0x1b6754f,0x77fd8,0x171553,0x17157b,0x14b81d8,0x18383d8,0x1e1712e,0x10387f0,0x175763,0x17565b,0x789c46bf,0x1cd7773,0x40e2f45,0x1873733,0x187751,0x1e3f5d,0x6ebe0,0x1e4761,0x16d7ef,0x16d84f,0x1098a7,0x400959,0x100276,0x1bc75d,0x1bcf61,0x1d0f8e3,0x1d178eb,0x1004e57,0x100218441,0x10884d5327d7a2b9,0x4218858ff9354c924f5f5e0d,0x4008613a,0x1002184,0x40086fd3ded92b41,0x10021ace5,0x190708842b6c695a3c5f,0x18ff08b484235a6c7f2,0x10021ac,0x40086,0x40088d10,0x1002234,0x40088,0x100268d54,0x4009a35,0x10026b8,0x4009a,0x40693,0x4081f,0x103ad0968a5,0x1004e9568]
def lit14 : Array Nat := #[0x40106546d25a9,0x40128510,0x4012c19f4e31,0x1004a1408362,0x1027540ded,0x40116b069b2,0x40128502ad,0x40128502,0x10043065a4,0x4010c19689,0x4010c196e4f,0x4010c196,0x40106b5d157e72,0x4010c18778,0x10043061d,0x1004306,0x4010c,0x101049,0x1004b1,0x40124,0x40128,0x40136,0x1004,0x18ff212aae58e4e,0x4008899,0x100220556,0x4008815,0x1cd18474,0x10081172e,0x400882d,0x40088e18,0x1002238,0x4031da4be460c5,0x400889cf,0x40088f1a3d,0x100223c95,0x100292c,0x40088,0x1d90862128a4264,0x40198d093981,0x7d62b9a4efdd8f,0x4008a69029,0x4009c2d,0x100229a,0x1002290,0x4008a,0x1002,0x1000586521,0x6ceb450,0x40e98836,0x100691f,0x402886923a2f9e,0x100a21a48edd8be,0x100a21a4571241014d,0x100a218490,0x100a21a45712417b001,0x100a61ec0d6a,0x100a218c9712,0x1006818,0x402a09b83d0,0x101e8a48fe,0x100f6678e734d6f,0x4098ed505,0x4029e35ab0,0x401a0,0x4018c,0x401a4,0x1006,0x40,0x1c1,0x1e5,0x1843,0x189b,0x1903,0x1bd,0x1e1,0x183b,0x1893,0x1bcf,0x1e47,0x159,0x171,0x18fb,0x1f1,0x1bc7,0x1e3f,0x1d0b,0x1a8b,0x1977,0x19a7,0x18af,0x1d03,0x1a83,0x18e3,0x7c,0x66,0x1d2b,0x1d5b,0x1e9,0x7a,0x6a,0x54,0x185,0x42,0x161,0x175,0x105,0x19b7,0x1c37,0x151,0x72,0x1a07,0x1c87,0x19df,0x1c67,0x1b9,0x125,0x1ca7,0x15d,0x1987,0x19af,0x179,0x1d6b,0x1af3,0x1a5,0x1a1,0x1dbb,0x1b43]
def lit15 : Array Nat := #[0x1d9,0x1a9,0x1b1,0x181,0x1c9,0x1cd,0x189,0x6c,0x76,0x191,0x18d,0x129,0x119,0x7e,0x131,0x1c5,0x1d5,0x185,0x1e1,0x1dd,0x195,0x1d1,0x1e5,0x674f5e8924c,0x402965d406,0x10027a2,0x4e4b0,0x40132,0x40a52043a4,0x4008810e,0x1002204,0x4029b4648c,0x100a20641271,0x40286420,0x1002238,0x40088,0x1002,0x100639,0x1006,0x446b44d,0x101a69,0x1018,0x40,0x58,0x44,0x6a,0x4c,0x12d,0x105,0x109,0x125,0x199,0x135,0x60,0x1e9,0x56,0x175,0x161,0x145,0x1b9,0x1bd,0x1a1,0x1ad,0x121,0x11d,0x115,0x101,0x7c,0x68,0x66,0x4251c,0x1094,0x42,0x179,0x151,0x141,0x7a,0x17d,0x159,0x165,0x111,0x5c,0x10d,0x1c1,0x6e,0x1b5,0x155,0x1]
def litRead (i : Nat) := ((if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then lit0 else lit1) else (if i < 384 then lit2 else lit3)) else (if i < 768 then (if i < 640 then lit4 else lit5) else (if i < 896 then lit6 else lit7))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then lit8 else lit9) else (if i < 1408 then lit10 else lit11)) else (if i < 1792 then (if i < 1664 then lit12 else lit13) else (if i < 1920 then lit14 else lit15))))).getD (i % 128) 0
def litA : Array Nat := #[0x116d534ff384dd360b3294942447c1000c00547414a223854110da3649f24c8d1540336c902303f,0x5ad535354c46d1240c40871c7651885b11c414fb3be4e8c606809f579c0095547410ff765d66fdd5,0x691624d90c3c0da2905e1400481944378a0041a2548d82c890238402480e00938289d62c09e6508c,0x1563089a18822067c9381144101638751a26588d9624e870ee2459800e4a91a2e65136622500fc01,0x144257d5dd65d352849f8fdf17acfb38455066398be3b106358c4916fcff764db235d551e590fe55,0x24c8d050130140400affab6618c5d565c8f10c3f00e4b8e441d4f4bbf665d26470440fd3e5596401,0x28c971e0601605515051066b566557534b127c932345311c0f7670b9cc8faec43d6f5d10753d843f,0x2ecba2cca628c9818457c5ec99f6758bdf955cb1242cd825372e496daf1bb1c9fc65bfc76cbd8f61,0x46511434fede689a1e3f82dbf664fb380dfb46cfa34ff3c771c84dbdecd9c8cefc96d5ddcdddd6d3,0x759c36ada568d885a55352146e2f83e072da66558fe09761d45172bb86ddb6e597cf877d5994ddbf,0x7e5f2755615111d39cb82c4a411793c66358219958d523e80fcf775518ff0072527c907654787659,0x3148d755d43e802d4e352e09e105a54d84076631001573fcdb8199827f617a911518555480124259,0x2387d8ba27871d964554415013fcfe3b8e12c239891eb7519627e588e22623c4136d36964910048d,0xd574991a317add46657f5b544474fe25c8d10df936cb97554524f537ddd923f6191d472423900659,0xd15e2781d43bc9f24009010db1e6097a9d555cb037441dd7614dcff23c8d03c8c8c5990023951e59,0x304b72cc9e26c9624c9223c7b1404810800819f2661974e0d928c8e6893727c01b3e07104407508c]
def litB : Array Nat := #[0x581504c1003c0b028078ddd972d524ed37475043f8ef3b4e0378d02e4b12bca42849e2688f204791d06d1a8671805a1442a0940801402001444e10d3e8f03b8e6370b8280841e06111c430781903809,0x3c4b62c8aa2909e9424a91e418f2378aa278921782a087cdf2795e3781dd761cf709c16759965d8b6096d5a5635815252546515244751946113439013e0428ee2f8520981dff7c5e9785d4715b168998,0x250781b86c190621804c0b82c088180500801a2e8b22a85a087e9f8779b06b16a58156531464611244104400ee320c0258561204404a4682a007a998621724f8fe3e8dc310a815052118420021c851f2,0x2f4af29c9f2749b24c8f1a4671745310e44902318b22a8821e85a147e1d56a99e6718c6296d5a1625813c45910404f23b4e02eca12647918451026328920a80a007f9dd765d669156551473fce137097,0x13c4b0f43b0e4370c42b0a41f0740d02e49906378ce257fdef7b5e57859363d515354938cb12747d1d4430d4150440989e096456d5a5053bced39c971e4591140f91d995fd454dd2f46501364bb23c61,0x1143c0e8380d8320c02f0a828098220781c06c1a05c160540e0300a0025d926338adeb78de170d474dd19415013ccef374af294a127c5f124470d02408c18022fbbe6b3abeabaa65b765554d4ff2c4a3,0x18861168591384a124440d43109c2508c1d0541102403d7f55ade7199e097fdf779d9d63d6d5553543d0540d013fcf93d4e736cc530cb326c992446617c571404501757c1f059be6d78537474ef374a5,0x2f4b72c0a12809a24c922287e1e4721705915453dbf6dda767d9715b16839ee418c5f578dd56959f6759751d3d46100368cd314bc2b0ab294a22708f230811d46317c459de3f82df7765994e511364c1,0x4691845d154491043d0e42908419033e0f73d4f43ccf23b8ea3a0e5c7e5592e358be2585df97dde977da768d5d52d4951d3748d1c41101400e638ce236b73966418c6097fdf57cdd9755a567d5754d39,0x5c16f5b56c5a96857955551505394951d3a4db85df737ccf31bb6dfb66a3a8697a46418e6358ce2f87e1d82a07809f7789af65d6355d565313f4ed39e478fcef29b8ed7a4e498c6278960b7fdf97a9e0,0xd5f43cff1dbd6f3a9e759ce5592a458d21785206809fe7cddd761bf695363f8f13bcdd36cb2294a12348c1002300395d86c7a1e4991a3a8e6077d5ea78dd46e9374b4dc23c5510c41d173ba964b8e231,0xdc76bd2705b0e879cdeb761c26e99f62d6b51105411013eca12445f15c5411023d2f3dc8e398299e5f95654d4d368b22c04582ddd58d38364a3c5e338259947443dd73b92c0f00f25ad64a9194c51d37,0x2889e2749b25c932489022c851e4781d46e1ac611785b150531484f1083d0ec390dc350c42b09422064180480d024080180391e408fa328c20e7fdf67c9e1755a464d8f5fd625152f4590e424e738cd8,0x3e8f93d4f3398dd368d9354d1308c12ecba2b4a127c9e2749b25895230891e06e104310501303f77dc757cc72bbb62f8ae2789617825f37a9e16ed9855d4d4d9253fcfb3bce7384992447506793d775b,0x82e08819f67add86e1b66bda567d9d65d8e6097c5e96b5494644510415013e8ee398e2380d92ecb32787d1dc751885710c350cc310941800c01e06d591a2f8294d51544368b128c8e184601584502353,0x384df374dc364d835cd634ed3331c8f15b82d8b4ac8b1ec4ace97a3e87a0e739be5f8c62f8761c825ff7f9c26c1a6691a0659725b568559555515353d494d92345d0d3dcf13b8e1374cb]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (10 * ((x >>> 1) % 32))) % 1024) :: litDecode p q n (x >>> 6)
    else if x % 4 = 1 then ((q >>> (10 * ((x >>> 2) % 64))) % 1024) :: litDecode p q n (x >>> 8)
    else ((x >>> 2) % 1024) :: litDecode p q n (x >>> 12)
def litList (i : Nat) := litDecode (litA.getD (i / 128) 0) (litB.getD (i / 128) 0) 18 (litRead i)
def reason0 : Array Nat := #[0x8cec44c,0x8cfc44c,0x2353a6780,0x19c980,0x671f4db,0xce5c40a,0x8d2c40a,0x8d3c40a,0x67174e3,0x8c2c006,0x8c3c006,0x921c006,0x939c006,0x96cc006,0x986c006,0x995c006,0x9b5c006,0xcc5c006,0x6627513,0xcc6c57e,0x8f9c114,0x26efa7994,0x26eba7996,0x8d7e9cfa5,0x8d9e9d7a5,0x8d6e9ce39,0x8d8e9d639,0x8e4e654,0x2abb1cea3b6a9f88a15e38fd53b59d6c600,0xb32d97e7ff673aa5cb2eea136acf48912e19f04bb48d3109dbda414d30e0f4230c04,0x291863c24fda56f7ab24d8368e2b17,0xcdbd17736b4d37b4f584d08c,0x2b575c9ad9cc7686b1b7ce0e6d736f45d80d08c,0x5106d12fbc84e40e32b04,0x291863c2ff51a3fcaffb7f193aca3eda416323bac7de0af71be885fb70170ebc25fbe0aa00,0xcc0e5cf00b975ae3d0264575abb443d6b6726a1ad25f58754500,0xcd52067c37819f635949567160bd4fbe40f837f36f74ec8c7497875c00c,0x8fece2abf60ba7a855ca83f,0x19b5cdbe6fe8bb58a6801dd6e2a6b80b8ddc6684202,0xd54c0b1f7897da682,0x2a8322bd75a8ea7f3239fbe65ee0f62b989cc5fb191ec5b19a1,0x925ce2344c6bf2b19d17ec8fcd38402a830258,0x2f0347fc63e33056d952304c8efeaf2b9f9af358ab57bd16b34b5be93d34810c037db1055e58f19b7e9e8461e1492f97e5e59f1e252af9b84f09e5a2fafc524e2172fcf6d7366db2ed9346b849025306e234bd839f34ee8b547a59228b453a5002010ca810b54bc57e1ad8,0x1e0e43e5407d130734cb9e28e6a5ee817609a2bd5b18f7819f410cd280,0x3c39394f42bac07fe9579bd5e2c157f9c48ee4abe8d5ddb3f19b24a57e2d979e855dfa6f977cda49db26e152a30e122146d468a791ca8f4b245149e16821a880c3007e0850554,0x28ffabdcd5522bb,0x27a78ebbe9e22818f5bf2cdbe27f25bc61ddf60a7569e4cf7e76724a54fa30300,0x1a439c5e8ff3ffa41c7523f58354d61c4cefd3ec6b2d5fd824f579e6b16f45afa4f7b62291855e58f19b7e9e1492f97c4a55f37f5f8a49db36d976c98c5cde6d570a95187b1848851b51a29e472a3d2c9145a293d53bd280100837e0835282aa0c,0x24977bdafbe0a6ad2bd74d1a12df675874f382,0xbe9d7d71f335115edc71d0c676bbcbd0c602,0x70b2c7c4d63d3cf59340bf2c96ef2b053aa5ec6ddb3eba9dd26e976e188040260c,0x181fc0edc0f077661bd597ec16779c4957658d5976093d735d46c5749c5acab6e979eb72db87b9b7e4ab16263115ec447f0910a35c35152d14f23e53d95e8b547a59228b452cd10280141839c012a06fc35,0xc59e42bfb18abacaadffaafc10e7ae1b6dfb21deb17378b058aaff38c55c146477255977c96f6578d847a2d5abb925c88d1b4cb03b81f89ee227204b7251715c0af732977b38428d04fc7d0354947a59228b45208723057e08351058a5866e0,0x32118c59caadbbaafc10dfae1b6fdb21deac7be8b5492e44f8782bced36f03b81f89ee227204b7251715c0af734e10a3413f1f40d5251e9648a2d14c6acf821839fc106a20b0ab0cd,0x642318b3955b768c724b91424428d04fc7d0354947a59228b45208600fc106a20b0a,0x65272b3957960db9ec73,0x65cf30f977de5146db324b91413c428d04fc7d0350f4b245168a45e6bd928218cdfc106a20b0a,0x2fa78f9a0622fcb8e792dcf2ebeb573cd6b56f0387bab6b5ef1583ff586625b7ed69de464df641b06b4717f14b545a49722346d32bbadde61a34dbc44e409651715c0af73025c2a5defc7d0354e77dc6acf89eee49410c1c96668429605081afe,0x116bc1cc9fe127443c10e286e1b2d5b21db0ec19abc8d8de773343cf5fb1578b5c58d8b5b38d59f24b9aded73081a2775bbcc3469b781dc0fc4f77251715c0af73765c2a5dece848851a09f8fa06a928f4b245168a450c1ce9407e08351058114b0cd,0x1ed5a7e8c5bd157e69a1fd24615b7528277bf2226fa44012eab9251e965aa45168a734e0050b08140820d7f58,0x67ceddf88f17a6c46d237e0faf233b2e02808125c8b332b3a08016,0x8c64255209f7d7f6a7baeaa1e72d4f67fb42d620ff894df6867607471352300558500,0x35bfb4a9,0xdb5b281a1bbe9c631f32ac444971cf3cbbd2de56f5ba4846a5608660,0xbcf079617ac67cf129a83b0aba76806b96bebae3f26b8732f6f7b6cc9a2519946d5cfa6479d32dc450264e7902c644071352302edee9d8118083030a0021516,0x2f1db67988bac5c21fd7ce6985615747bf76826ce02314ff,0x2817d3afaedad9a1b8c63e741b88895e3a679f34f4f5f3d650fee222f39f88f9d7c3cade3d6df201ae9f24f267ab414908ec47435b516f2395d5088266832a5608e2a0958c14a803016,0xe8e469e069c8ec1fa059d53b11fc8a222ee2ab2ac2f174c9288da47dbb7e0faf233b2e028086c47020c70016,0x3393caa1de577c29edc9ee4b4cd0218,0x9e5e4e4eaad360fba34a973480ff472e15dfa05a7623f914445d62e1b355a3dd865518c92668d60c7f4ee728676076d576d535d786b6a2de472bb111feaae78b7fb3103885a084393134d07e92309c1c31098cbc8044da17714771b45bdd3b560418e542c20218b000514,0xa765644c9a9d6ae59a79e4333439cec9a3ab4c3ac3b7568d2a5c0366901f827f403dc1c7c9c76e377658b8dba51a1488005f21ab020850508,0xa765644cad5ca7ae095c56611e18e02,0xa765644ca0cd07e1574edb41dd819af59eb8257159847863158e02,0x668734f9a39a9cf7679b5c900be4c04,0x26a7aefcd3fd33430ccd1f623bc3b5f31939a4e8175efe15e700be5d96ec31c7ae095c56611e2e36e946852fec21c85608505080470300,0x9a34b07f41d79256e857c14254dc9eb550a02008316,0x80ac0b6287d002f3f3f271982,0x2bf754b47c33eddb7c7bb6d406,0x281b6bf1c02bf376da80c63e92cdf170535695ebb6534684b1d9a55d283c92151bfc67d0663af08b74a34290430001141422a60,0x3603829267dda5b2ed334d1fc4d4e95219cd3c92ac79a1c69dd4d1cea1561db07d856821103d71402ac18a16,0x319e2f01723da549e4ceb1a38d39252a84b5eb9ab05a8b03f0aff8776108c335fb30d02f8a4db8ee368b40fa13999dba516cc9a14a12c64406020d58e085450504,0xa39d327594a1f4e8c,0x318fb0148bda5480,0x36d40b65f8f47ba319f2e8e64b37c1be2e0b693d38a0c70e7ae3664d0a50963220006085450302,0x3693d3c163aef8b8892ce3de7c77d1bf0d036d6cd1ee8c746bb0d805da79bb0bba0aa81d0673dfb09877606542f5ebb07f8795f76cdd649468389f3d2acff611e25843c8af1c771b45e2dee9db117612c644071352301802a043158a08147012a,0x502fc7b6afcc024b376be2ec2e10018,0x150fd82f2588de57dd5571d547e3556ed9b34526df15d46ea7829a749da57aee3cae974d1a12eb3711c61d44a5611e2581fec748524c881df643215fea7ee06719b889a7fe0ee9f306a0bc43f9a72098ac644077e440e99a06115824c395010c6696a958a3001558,0x1b09d83fc3cafb89471771715b32685284b1910bdd3b085450200,0x6b96015f5bb6b8f17760f8e171900830c00,0x6c2760f,0x855d30bec5e68da658bbd8ccebe1e1e5630d88fc8b15b664d0a48212c644077e440e99a45cc225dc57ba7651927cf129bc926a460085000d8021810a8a16,0x30d58b63cc65e3ef1024093c47f08740b190e4cd02180021516,0x945bb42c6f4bfb63be49026a4617ba769f3c4a6881450100,0x4f2212383fec66d0bf0cff78d4f3caaad51eab7e297482b186c8b15e45a8e0cec0eb88ee368b627107997f6bf9105d242299a3664d0a50963220181085450218c072b00,0x136994d1e5fdfa4106,0x339b21aa1e2577baa7bf6b7af324a52ecea2dad242299a4a433b03a411c08300ac10c60,0x154b80edd202d5a6a272b5685d90dc33feaad5fb0906c9587f723fcf592e520bb0cec0e85cd04f2e7b63bf220bb13883d334a48476a65f20d44a2d9934294258c88560c701085450504c060016,0x322c575db8edac6d93e8bb5bdf90fb8b8dba51a148801fc0072920e2e9d81b916ae2ab6125b8708081801c053061415a1,0xe8021f25adf05abb95d73671322fc81fd47dd25f5823fc31669fd5410400254,0x8161ff20768c7dc22f7d2bb80,0x13469609e8bcf262f08b7b95ce2775b8c02d02ead8778aeecb699a4b3d4422185c4822818218,0xe8e469e069caec13213b443d719324a57e27139482febd708784182,0x1949d4cd97dca7917d57366c9380c84f2920a8fe12fad6887ae1ff22cc629bc40dc8b51c9186b816206042004c,0x8c6876552978b0dbee8a3250a35cbd4479ca99949dc9e1dcad47441808300,0x547e4184bafed2242786bb80c0b7580ddc5fff28f295b7dca866a2a4a326dc0ae7c655ea2807904c56322099a4b41be1dcae4c23b8208300393040430a8516,0x9a34b04f45e79317845bdcae713213dd603771805cb3f0b892a1fd68b6d9bc8a05c9654577e9ddaacdea172618531203933496e206f575a0aa0638026080860514,0x3557161b359248ee8658eeaeb6ce608e00,0x17cbc02973fc435e166df748f86cd71373ddf6e6494a5d9d447acee547529d9cfabad08ac6440726692d06820c026080861560,0x20587fc07cb2741209903c316173497a40c218,0x178abed5d645f2c7b80d92766702b61ddc220547968358cec6b711e69d10104b022614,0xd70e830d6afc07ed064ebf44d48c2cff680067df2a8c687652f67fa15beed0b44c07c3101f6e98db9eea856bf7db28b6fd827b399351525f251b702b8206fb3a655ea2807b34e4099a284bb881b67b529ac6442457ac704140010610392ccd5530c58,0x31177192aa9db0ca2499dce5b43c8af58e3818100,0x178abad5f76572c7d99e03e45f275976cf6e3828544ba542e4c3a950a0a0cd6ca67912e001ca4823b1544a254364d0a498f6cfc258c884b41b3042a28085000c10b1c,0xa4ad8103d2408fd00,0x6d1e297b49ab64371fb395d464073eb28cb3e53430a78834b128931ff55cd9f6cdc298d9ed0a8974a85c98752a11c808041050506045801c,0x2f157dabacb1ee03b3381603e45fa0b8e0a1512e950b930ea5425438cbe81b895a5c72c648084b41a4ebb3d849820b2a0018e02,0x255b3fd70c630d8cbb7ae42da9364fbc114cd0bbd3b704da68544ba542e4c366fd4a28cac648084812dc346d3292626695f1ed9e50da001e206c07b3f1f40dc3a33f5bf64ad2e087258508013032a3810c60,0x16adc8fc81e92047ead36d1b3da1512e950b3fda16e2b50b930c656324009f87279dfbe81b895a5c74c487075369f04284002ca831c,0x8c64255957a4bdbcec082729349027959936d473142a25d2a1726150a02166fd4b854bbdf8fa06e256971d381001410a58105831c,0x463212a904fbebfbb539a36994f6e256971c08300,0x375b8816017105cfdd5153f1fd9c4b9f0d7859a4612ead3e982ac2299a5aac53e2b3165820c007380218,0x480ea7768b804bd6f994184,0x2ae71fd92ece2f6f2e3816d66cfb78d27f024ff0c478d7773dd581aa2d3a682b263dabc586c1243ae1f64d14bed6d5629f910878ac93decef2b7a3e68cac648086665674f176eca09f8fa008fc7467e897e7020c00504b0392c21560,0x7d123d22c4e47e58f,0x75b09768a461ff0d7,0x7d123d22afd815ddd274c2a4f741dd4fe777100b6bfb5d8fece378b8eda74f3b7cd387000420258,0x3e891e9157ee9815dc2a9d341d80,0x2a77ae805516f980fbc429d51282b139df545b1cf2e24b8fbc81e821030c]
def reason1 : Array Nat := #[0xdabc5864c7428a7c336,0x363b1c5ecd51d068267231dad72e9a4db659ca2d24f058d36623b11b897cd265a1f875f084d4567873ab9d788ffda5810a54005ab06040c6d,0xb3eda4ed1712797ac717b354a64cf24792d973e75ea6d6d6ec6da76cf883db0ed6ead7858e62a6bb0ecf1e786fa756217b3855211482699d79a289877bd5492993288fde8f08712f887c0df43f51ffb50ee409716252385b364a2d24f022c9af1810a002d581061b5b08541aa14,0x3425aa13a39bfceeb26b64bfbedb24766c07e5077192d805025cf8d00136,0x289c1a30e132cb21eaa409021410014,0x321edfde8118c5b02da5ed3767db45cbdf34f9a1a0668f79ba66e7adb16aab5e36f82ad1217bc4c57e9d7709b76f15c8948e206899979412a18184a10754,0x188397ad02d17bccfbadb1693ab5e3711b0a95ede070f387b987088d5b8d25b7f13b13be307b5a8d8f29d0a9e2e6c87b15c8948e20f1e982e68999100de4eeeb777b72deb09f2874cb0c368214184a104001d5152c,0x188dbc5dd6e15aeab5da7587b7ad7e016ef98a1be25c19762234ea34823948adf8a71ba0852c,0x4706907153db6ef5676c1643a796eb235ee6a2587208b99b88123d39fa11b0cc93c3001050104,0xb3bd97f58e0ecc376a2703c87103f74600303b78594ffc1dedbf55496ef951caccc257f62db9c8123d8ae44a471078f4c17344cc8806f27775bbbdb96f584ce7ef954026c8608dd18250020da3aa14,0x201951b3bcc3598bf154ce3cb855b230055d3c4de686edb2fdc26a5661b21d8f759065e15d4f25beba4fb1c1cd605d2fd112251c719b7108381f82581881dc541bed5019653ff0774f9f6444e22310bd548123c00606082504a05086caca97b75b14,0x2cd648068cf2a34e1dbce7170e125523353accdc4091e00501045429,0x4c38adfa234ddb789855e179df1e8b762e388b44cca125523353ade492a66e2048f1c042830e18100145599,0x130b16df6a9a6eb68b4942c1642068999424aa466a75bc9254cdc4091e74f1d3a2dfe2d0c38604005012a,0x1b6d86630724f9c7b3549eaf4001686,0x17639a8ebbb1db7aa3a1d7c21347c3ae9c41cd260cb5efa1b8f0cb66c99d06826720853755664006,0xd74cd1810d7bdf1d0c7561d41bf763b63fe515300dc2f6a79b83f4ed21029f641a099cdc0edff059a7c840a0c4d26869a68f0965092b8df091c8fa9a96fcb7675bcdd3b91291c2d9b22494e9d181d3c99b88123c2814050104aa870c0050354,0x158be2d6a4b3ea9f1e3aefc32ea85e3df60f7d1e268371d1b69315d7348ac278f119d8ff8727ddc54cb002de4eeeb777b72deb09c6e44a761fbb0ff8f5e9d0e6c8517ad99cdd6f5d769c349a4524b86c28524a8cc17603cc840d1d3cc499942fd33710247ae44a47062e50c2200214002541c50636546d,0x196d86e85a46d84de9f613cff444ae24ba35d06cd2c932b3686e3c333bdc4e69eeb79a1d74a3347769bd6dc170d339936c9a4524b84f25ac28524a8d8062e5c57225238c174840d133285fa66e2048f3a790050210a1ba2d001870c0852a36,0x58561134be710a1fdf500ef76d8e28140,0xd58da269f226ab80298b8d96edbb2eb6b55c6fb32bb06987720962bb67547e2a9047dc5e420c4d133285fae44a470b2495a10b81d3c99b88123c31728a04104a0070c1050354,0xb359201a39c60e5bd2876baf864b6d6d3d6538f7152a05cb7ab3b60b21062689994298e5f717d7fd2a91557961c8d73aa34db91291c2d45a49e4929d3a303a790010e083000b4354,0x623617a29ba9e89ee93a2bba5d4ce8df1bd8e18104aa0108,0xf8f561f6014b5d15acd27865972a69d59852cf4e767696d3a85d4d68df0ea685c9c46622f2048b7a743614292546cd91fb723080072c180a02a6c20314,0x38db1fe4797062c6c8377bf8215855c3ea43c2d82088aeb0a1492a36074f1fbad00bdc8ee56100548c70c0cd8108,0xc26442398993ee97f687820c,0x18eb977ab1efb2be8f83eecceecd64d1aec36319c8241b2deeda3a1d8af1a63235d7e0937d3a1b0a1492a366c981d3c4c7b67e8090cd264db4658f36253c4f85b4fe3d030cf1149319be9da4b5952dc7ee5ec177c10a002a150020e0418636,0x2056adc5f5b5a375b483fb8dc64c1bb904d47e2799d737c49ba1a65d932698f92b68db3f5952dc7e45cbcfb81d3a5e21745c8948e16492907c140010c0c38254,0xf3629e7de51935e88,0x3012aadff82d5df66b5fdeafbc0ae8b6ae1efe61621187fad7fa7d4d1c879bda29fd395cfd7aa0108,0x422c435f1ab7d0f641321cf63209408,0x95603c3f365fac7cd6165d033c71e12e76b3ada74fa110f7af6d128635cdd0e1ae39b17478c29b0420236,0x936d76454049681674d167643820c,0x170daeee9e2d37c9c4ec25ffd89e9053341204a37e40c177c0038436045020c,0x10295543fc2d3ecd39ebef0e7c0492f855bfbdeefab57a1bd35815afa35122586eff7b4b8841c0fdfde620770332cc1dc8127c9c58ad53a7160bbe0a09014026c8c0038414,0x511ab0bdefa2497c2c73d7df7d2ebecf031f344d96b27c0a2557b7ac56a9d38b05df010a101000e,0x11ab0584fc90cac0e14779813cc5fde69fe6c2b617ac1febf980dd6d8a6195ddd2cdc63d02ea5f270b425ffd89e9053341204a37ed2dd4e1b757082010aa55b6005030c,0xb09c6a57fe49ebe146b0304bae61fef7f86b8f766a8eb043a1930faf2e043314469856b07fafe562b54e9638c25ffd89e9053341204a37e10085046c00a06,0xd0ee55665309a65670f31259f46bd1e4d86146515cbdbe1ff0d73718f4b305df34a61c2260866f33120484002808252ac706,0x46b29a9fceef65d9d821d0cbebc886633a79db9024710410014,0x46ac18779d8c326214f257b4a91d1a409041008014,0x6b27c391557a056abe68da8efc45cba6238f0833b5f34508,0x18f5974dbf1d78c3f57a597b487fa117cfdd7f8722aaf40ad57cd1b49d74e78e632f13c9890e85dbd730cb2c7114201400d95,0x8d70b777bee0512f43bb9945ede3da176f5cc32ce2c177c1cc65e25820280232a1800e,0x3caeb6bd1e8175376bb5d93482454c926825908985f1b843da23577b204907c1cc65e25a1a0820a11950c38014,0x7f08,0x100788,0x40bf4fb,0x40e74d3,0x103b88,0x103d88,0x104188,0x104388,0x73b99,0x419f99,0x41d74d3,0x4206d9,0x722a,0x10b9aa,0x434f507,0x10ff80,0x5e395,0x5ea6d,0x11458a,0x451e2d,0x114980,0x114b80,0x115786,0x45e6d9,0x117dac,0x117f82,0x74b4ab,0x11838a,0x118980,0x119bac,0x6204,0x11a384,0x46af4e7,0x11b586,0x11b786,0x17c8c,0x11cd8c,0x11cf8c,0x11d1a8,0x11d3a8,0x11e3ac,0x11e9ac,0x570e,0x11efac,0x11f582,0x121d80,0x121f86,0x13a80,0x123f86,0x124180,0x11880,0x126580,0x126786,0x126d80,0x7300,0x4a374f7,0x4b06,0x4a7e29,0x6700,0x4b1629,0x4b8629,0x1dea8,0x12fb80,0x4bf74f7,0x14286,0x4c1629,0x4c4629,0x1321a8,0x1327ac,0x13298e,0x132d80,0x1e080,0x4cd629,0x134fa8,0x1355ac,0x1357c0,0x135dac,0x1888e,0x13618e,0x13638a,0x750a,0x6d0a,0x13698a]
def reason2 : Array Nat := #[0x13135,0x4d10,0x4e10,0x13d39,0x500e,0x5116,0x520a,0x530a,0x540a,0x550e,0x560e,0x5716,0x580a,0x590a,0x5a0a,0x5b00,0x5c00,0x5d00,0x5e00,0x2f8300,0x6000,0x6100,0x6200,0x6300,0x6400,0x6500,0x6600,0x6700,0x6800,0x6908,0x6a06,0x6b02,0x6c02,0x6d02,0x370604,0x6f02,0x380904,0x7102,0x7202,0x7302,0x7402,0x7502,0x3b0400,0x7700,0x7800,0x7900,0x7a00,0x7b00,0x7c00,0x7d00,0x7e00,0x7f00,0x10080,0x10280,0x824300,0x834300,0x844300,0x10a80,0x10c80,0x10e80,0x11080,0x11280,0x11480,0x11680,0x8c4100,0x11a88,0x11c88,0x11e88,0x4833d,0x12282,0x12482,0x934604,0x12882,0x954904,0x12c82,0x12e82,0x13082,0x13282,0x9a4604,0x13682,0x13882,0x13a82,0x13c82,0x13e88,0x14082,0x14282,0x14482,0x14682,0x14882,0x14a82,0x14c82,0x53b45,0x15082,0x15282,0x15482,0x15682,0xac4104,0x15a82,0x2b9a482,0x2bda682,0x16082,0x16282,0x16482,0x16682,0x16894,0x16a80,0x16c94,0x16e86,0x17080,0x17280,0x17480,0x5db41,0x17884,0xbd4300,0x17c88,0x17e80,0x18080,0x18280,0x18490,0x18680,0x18880,0x18a80,0x18c80,0x18e80,0x19080,0x19280,0x19480,0x65b31]
def reason3 : Array Nat := #[0x5b06c1,0x5b66c1,0x5b6ec1,0x5b76c1,0x5b7ec1,0x5b86c1,0x5b8ec1,0x5ba7503,0x1711a6,0x172fa6,0x5cdf507,0x2ea7a53a6,0x1771a6,0x5e274b7,0x5e3611,0x2f2708a6,0x5ed729,0x17c3a6,0x60c74b7,0x60ce11,0x61a729,0x1889a6,0x631f523,0x18cda6,0x637e81,0x63e681,0x64674b7,0x647611,0x324308a6,0x64df29,0x64ef53b,0x1945a6,0x1963a6,0x65c681,0x661e81,0x664f4c3,0x665729,0x66c681,0x66e74c3,0x670e81,0x67374ef,0x33a3a6fa6,0x33c308a6,0x19eda6,0x33ef08a6,0x19fda6,0x68074e7,0x342f08a6,0x686f52b,0x687e81,0x688e11,0x68a611,0x68af29,0x68d729,0x693e81,0x6ec76bbe0b9eeefe2dc73fcd2e77425574d34f1c988d65b2a6ac18add09937be1965ce6e77a88c00887cbe9d47981897440a,0x2c272bfaa2cf5f01f049a17b2a77,0x249bbebea5c2ffbaf9ec55d8f191c9275bbbdd85fa8b,0xc8dee446f43adfd0e603f15ae5cf74ef91537bb3879b4c87df5638117589df933e740a821642b8b7c73dc58a73cbdbd955d34d3c72623596ca9aba6d7b10815a8730312eae46004436883bab98cd,0x1689d3a9ff0e5bb775b9b1abddb1081415,0xea7db253052ec716fe0c06efff34b9dd0955d34d3c72623596ca9ab062b74264def8659,0x6d2063c885fd3bac67b6a2a41ddf8e49aebf3589248654477f0b1c3191c722e45f22790f50873da072d54c66e973ba12aba69a78e4c46b2d953560c56e84c9ded505dbe1432cb21b77615,0x5e679cfb18d7bdaf492f1a73dbbafdd9e29,0x1bee0603e84742813ef6ea8b54d864fb390f7ea77d3bde8e7b15,0x1813df6e97812c7a11c316b5f581864edbe13dfadfd5ce0a3e0c06cb77fde58e778e4d349df248654209d3afd50e9ef0d5603f4b9dd0b062b7426c2ddd6eefc9fdf1c9a65574d34f1c988d65b3595877c9ded505dbe1432cb21b77615,0x8e62aebfbbfe2782a16ff85b68c5b19140d73dd13ea74efb326ab4d572afbcf4176fc9dc214ed61978770dbbbd2e77425574d34f1c0acc6516553062b7420d65b35,0xc062dff09a528b66813937904968e23e9216fc22601324f69c9a730c906d2d68a9598cd,0x1ba3fc50c35e78f0a7570c79d7ef5eca41b5c96bc15315ba12633439761a2e55ed3934e695,0x161f980cbe7ed97334837214ea7fbdb6961a2e55ed3934e695,0x68f746333bd1cdf771e79ebafd6f7a83b6be4d6cefa7625ea1f6671c38e5e4ccbc710f4185fc058e5d8fc9d33c33e14878b1b246b916e00f00f319a3210f9274a926f28685d9ddc468e,0x4aaea63d41db56cf1e7435d1ce8c747b1e199dc0a501396b5ef98df1a0d33c33e1465d732116f1634c66e48c6421f24f1c38e5e4cd7b12fc95a57007807,0x71cfd3448f549fc688dfe37bc0fbf6dfbf454ae42e83711a3b017be7,0xee351e3ec7039cfe3c33fad3fe8f2e38fd3b77d47ceacc4ecd7cfa67cb9a0df5ef9c40a7edbf7e8b1c38e5e4cd2b90ba0dc468e,0x28a94ebe44eafa6ddf1cf8e3,0x1453afa53ab913c7a2daa60c56e84,0x6aae11f197800858a259,0xc412834c07613f7fc64ceaefc8b87e4e6a158fefeeb785f2bdf537f1e30d78ec23cc31f5a0012e64e9b5ec5e5f4ea3cc0c4ba2050ded0145fa7d70f1116,0x3f1577980fc22557bc478836b474c2f8f2157d4dc1afe002c60625d34d81e995d36bd8840a,0x1ccf925681f12401f77f909e2f716b2925dabe665df99784bc28e16b9e1ae26f701f00f2f63a4cf9170fc9cd43ad3d4fde5d80430312eba6d7b129552d904b99081478e4e70004e945fa7d70f1116,0xb06ede61e7d0f825cc8c0c4bbb8d76,0x481e554979841b104b2afe05ca4e566f522386ac2ef0ff7bfd81e99460044278e4e70007ea74fae1e222cd380ee9b5ec42050e,0xef4ab28c20d8825,0x5cf6e73b79b9dc12e65b8d76a88c0088440a,0x2ed8cb24c915cddff13b8bdcddca4d9c13b676a98782fc13f5a2e48ff81fae7137b80d804a88c008859380029552d904b990b4fae1e222cd380ee9b5ec42050e,0x189d95cfd324f44ddddb726ce13391fed9ca412e1fe618b99e424e157d6fc1afe706c7461801109a6c0f4cac952aa5b20970815acfc49e001f56b9debd90b4fae1e222dc07,0xd51d20cadf3ea33024b7a09646e50933a352369d38db8d76a88c008859381c3c44014aa96c825ccbcbe9d479818975a3a6d7b12c34d81e99440a,0x49465e3eed6f1b24f725730b5c4ee2d65012259bbc49b38376ced53085783f65dfdc07c35e5992a554b6412e102b59f893fab5cef5ec8f1c9ce070f1100e5c2fb81c4a8e11aa08300221,0x313f28f504cacdab2932cdf05e55e91129e3939c0e1e22e05910da3a6d7b10814d4f91fdcd1e8016a9b1085f09d5b09715a8e11aa0809732,0x4aabffb79d9fcc20d89c2b2a5848c77ed4fe0fc8fd1b737f7a2a4cf5b1085f09efaadc0c279625c57c14708e32a0800b025cc860044260625ddc6bb1a6c0f4cad1d36bd8840a,0x311b78bbadc90e5bbf19763f267ceed24df2d4bf0b8a15d8a61594a82025cc8600443b8d7664cf2f6f678e4e7038788802c34d81e99440a,0x40a50cee09989112eaee2417c1a7930c12d6a12fb4ed801b53d5bc984f2715f05133f5411938003d5abc333e8b4b38788af1784742df4f85e09732,0x1999d50f15721783c66112863d034da67d236373c05f0dd938002c34d81e99440ae2c67ad52f147b8d76e199f45a59c3c4578bc23a16fa7c2f,0x627e50b3609488962034c30c78509b2cbf0edabc333ede2dea2d42e11efa7c2f8c5812e64e1e22,0xf2dfdf0a2ccdf7a559bc3f,0x341c858e,0x7ba7ffc8ccb565c15e3753818deca2925ff56b317be430e1b7ccc9ce4b7a25d791b998b933a36831b01e1371aec12bd67e24f038788807d5ae77afc3de5df10ea1d4fa9552d904b9908145b88fc43,0xbe7348662485a93810a37d7124933acc57a02ab4b7a46e300dc6bb3a6d7b15e5d6711f88669b03d328815c4b,0x783fbffe25f2e1c4f,0x40a712999232549136af001b9924f85872ef78bd6ccbca3dc2eb17ffda20aa08e9b5ed69e5ef8962e7517dfc4ddf9f3cf2f6f678e4e7038788802ce23f10cd3607a65102812e6565e29f2e1c4f,0x980fe22553fc462bf641b71541d5bf526457997bfe2bb59f57f65323f14d5b09e4e2be0a389f97be25e1ef2efc4352aa5b261c0218bc5c5d44ca30814a8216,0x30956a02dace03b53ff77b391507a7b,0x1ca7af4dc7e606ac23731bb3e123956baef57e457e2f992c9b950ca8e8a0d549233ec3511fc892482c3dde4c1ae973fef341a79eb9a786edcd6c579a1d843b6e67b8cd1c3baf7d49e69ef6732f7ea9804be58a5a3e0310,0x1693de6346d3b2bde0dff00cea320ddbe3b9aeaf759bf5d43008f977cde78db26fadef18b057ca0ead6d104dabdc6e79ff26e726864d1252e77efe8a0a4c4417f4310,0x33f7dc1d8af13e85be9f19c643bc15f283ab50cecafa2bd418da4e79e23f905fd3c73a48a4d1d1bdf3fc062168826d,0x90bc027a0740fdedf0af7a7,0x2e27b01ebeec0230e931cbcde1bed40e9b8ae82d13a9d25e77ef383fd9257913b4ef4dfa9b488f06f83b547d55d6cfc06603755390bc40a541031e39d2452217a7,0xb4ae34ec0351bdc2ca2cb06d7b17704c4aca24dc0a0476699c707f7965db54da2eccf49b981b072540ea5eb58b9a8ebec60230ad74987cc8b0df6a0681ba6f44e89d4df9f4967f7cefec92bc8ae44fa9b488eaaeb477b3f1029804018773c73a48a42968f80c5136f1cea3967101ce1,0x2c0369598bcfb5a2fa92f5ecc4ae756e4665760e455892deeb4c26f4039ed35c675b79aa6011a3e16266b3faa395c338728c65f2e1b5941d5ada209b4310,0x1bcb4bda2f18b2f79b9f724dd839a2449781a75f64e4c73e7ac77b958cbecaf52f76635139e786fe4171ee50756b7ef0ca86010f1ce92290a6d104dbfaa395c3387062159,0x814e2512314b8930ba0fe6459f2f7,0xd1ee8c671a39815725064948b9a3e41dd52408292ccde3dd98f41a4b2cfe69175198bbfaba906ca4a26230d01e0526de39ac4cd67f5472b867062038557c7f,0x814a1c62bf47b6fbd18f0a7473c2a8ce7ce82797b7b3c73a48a5c7fcc92012a07505c875899fd51cb383100039f56acb85726d,0x814e251232589b57a0de6458f2f3ccfc29f497c8b68303c645f02a3e3fc290be7324804a81d41721d6267f5472ce0c4000e7d5ab2e18c6d,0x1d19c23d00ceac3bc310,0x41251aa052c9c70a3c340a3b1c78ce479175a6d392734f9a1cd1f36bad2402540ea0b90e2a3e3fac7c99ad59fd51cae136809c39a3e0310,0xa4819893ea15922fd1,0x144ec86ea05953aac685a250138014b6032f0010310,0x1f0abdd5dff1cb6e57,0x316ff85172f25b6b04d6b660086bd3ca7b8fc6bca380bc484e4d8eec6cd1e5124900feb41be0d74b9f343acc7ad6f782bebae649c9f0ca8e4dac4c80c47cef09d50871ea22057ea9b1bddc3bca2fdae961d797cc98a4310,0x92814121d6eab20bafb66382749836e1ae9b44e77f6489f5488eabb3f0138f1ce92290e1486209dae96,0x794ed395753637bb877862038a2fdae96,0x8d5c7fca3ca7909d7a601f31cd60dbc6b5bde02701b7d6b340562909b2dfe4f8654726cd2c24cb4d322f796da87f668d33798fcc9de5ef27833c078cbc004c538e1486385a74a2fdae96843d5756cd13914672bcf1ce922910,0xb9eeb06e73229b9df656bdc6e79ff20adc648a2c8116f9fbebfd27cdc3babf36a6e0271b759be26d25f2a923356f70ca824877aa9d7b0b4e59d5756cd13914672bd8603c2003c73a48a4d1f01afd631b3858b53ab6b5a9adbc9175d2d3880e,0x18049250cc757cb2b3a34ff5b580525779fc47497a17a4a0e5ba76ba3840a0058310,0x391597ddf4f1607bf8ca2ccbe298be0add7bac69d41d1711afdb7efc74f3ad0e85797618800,0x72325b935e1ef2ff977,0x205287104a444b128367e3867906e137ae4379f8e9e75a1d0c4003542bcbb7cc6,0x27e3a0dc33e24248c26cb3659720bb39d9ef05665b03e27fdd29922b7a7b60bcce63edae6d736fceda15fc644b7afae61be797e91da14f099eb3fead77046020f115f3e99e939738ca82629e7625e8379fd9de8b88d7edbf7e3a0209679d68742bcbb0d8b7e922910]
def reason4 : Array Nat := #[0x354fab3e29e8a0800402,0x1a6cbeea385c8c219ccfdd19ccc81200,0x98ee50f030a9d85f86554e83016c4b9a760c7f6a20e20c0f013de1d62214c21102bcf84cc81200,0x11d10818ee5302ad728752e1452bd84b110a2040504f874210e00,0x2c0f20399ee417e6ba242b07028200102d94fa602,0x9a9ee3e2d25ada631311948a0800402,0x124db9a701b063fb510710e71cd3d5355cb5af7d79fcdfedd32b417a8ce6da662b7b6b9b5cdbf5af9af4c8b320488560e050816ca7d301235220504f874210e00,0x31534c974e29edb6ae4a9b8aa355bc8eb4d7bf8c3207bd818c8e2068b94c0305a21f107807850f0be6b9ce55785bb9d1bb0348ebadbb7a1443116ca7d30e5e6c02812683ea04504002010d59b84b34a6,0x3aab1c6172130336e224a636c3c32e9ca8d4a9da68340bfa58751a4826aa629c8e357b0962214408e0034a6,0x29146e71e7a387c5ba31008200,0x43b41fa1da06e2bf1674cd0602d8973cf1ef3839ab9a2e0182de2c466d26442840d737f3e79e5edef1af82b94fa60208026d736fcedaa6ab9d3,0x15e9af3f29ec1b71fc59dc5e99725c54cd657cbd3a3dafa8960e05040020168,0x9a9ee3e2d25ada6313113fd8a0800402,0xe236a4ec9555cd36ca99dfcbd39f7d1edcff203b9ef34f54d573a7812ade7af6461879df29794db173df256cdc879d66919788530c4e6600a0497d3ea0513a10ac1c0a080040b653e98086acd,0x24b9e6d8da67731cfb6296e7fc97c10909a8c7375d22690fb4590bdc24ce61872ade7af6461874ae9910c73005024d07d40a15838141000816ca7d3010d59bad,0x24b1365298ce0b9b3f6ab2fa76369fed322583814106acd028265460da4b17aa407474b3dd47ddd4028126818eb4402c69c002985d07,0x7b447a5b559769f6dc6ae671382a96ad789e85caec1b4962f5480e8e967ba0547d824c1e29c6af6eb0ba0fad58885322189c00a0488960e05040020168,0x1d35efef1866b217bef5af43c5043800402,0x1c5da8,0x1c75a8,0x1c77a8,0x1c81a8,0x1c83a8,0x6fc7d17,0x6fefb1,0x7047d1f,0x1c13ce,0x654e,0x1dbfce,0x1cafce,0x1cf9ce,0x705fd27,0x702fd33,0x1dcbaa,0x1dbbaa,0x17dd3b,0x679fd3f,0x55c7d43,0x58d7d47,0x749fd4f,0x6887d53,0x6757d57,0x198d5,0x67a7d5f,0x67afd5f,0x55b7d63,0x58cfd67,0x675fd73,0x6767d73,0x39f70c45,0x3a2b0c45,0x3a0f0c45,0x3a3f0c45,0x39630c45,0x1bd5ee,0x1c1dee,0x486e,0x1d65ee,0x1beac,0x1c31ac,0x140ac,0x5c2c,0x5d3fbd,0x7607bd,0x6fb649,0x13849,0x14849,0x6f1edd,0x56cedd,0x593fda7,0xe52faffdab,0x11ddaf,0x5ad7db3,0xe54faffdb7,0x39c3ebdae,0x4fbdbf,0x161dc3,0x5d27dc7,0x5dcfdcb,0x141dd7,0x565fddb,0x56afddf,0x5937de3,0x64bde7,0x83cfb1fde7,0x758fdef,0x523df3,0x5fe7df7,0x877f8bdf7,0x7637dff,0x760fe07,0x1cde0b,0x5657e0f,0x643e1b,0x5a0fe1f,0x51be27,0x5fdfe2b,0x63ffe2f,0x59ffe47,0x63f7e53,0x26837afcd7e24639a9ca9d520d9a5cade37674f1e59e4bb15b8713aad1f22efe5abc3644a398ff5a2c5d626c9ccae6f360d3b59db15078310682e,0x2f950bfef015af52c93b4d16c94,0x33596c366339cefe74a1174f12b18a2ea3a8f1e4f97f5470918fc16c0b6ef30475d7af1fc163030f1455abc06d9e0b1bbdff,0x33586cb644c6b1e,0x52ae8a3a5a99dccea2841,0x627c343d8dbb20abedda0663ac1d0dc656d95e07493a99bd0cec2f934a9adcd66faf28bb2cb350ab207225adc9daed7f35934a065ca35745f61e,0x657e0d23dca7fd46dcd6f653c922ed862a4c338bddd68604bb8ba7bc758d91e3208b4fc9a5ddb2572b5f39ce7cd6ed2c61d56edb5d7af1e40e44b589bca728d941c21952e3cdddeac,0x2792edc5c19d43379368ecb01c9da286416c95c924c91ef1f3b8e44b22b13493ff93bca80668ae3dc1d849,0x18a974e27959f9c9fd0e4cb717462590f53c37d65bbad3d6279919a23fad03de3f2086e0f0,0xbe4df7efab1ffc6cd94ec992ed1956c1f4adb29959ee1d24197c37d0cec3c9bfd975ce46333db78cf3ff2d8ae505386c,0x5e4699f880f939d2c1d60d98cd85381e,0x633cbc1130959e417e8391e87c0fe4e9631e7b70aa5849,0x15d3ad0cd1c622cefe195d7a855bf48de50ba2c9ff0497cb5f391e8e61a1512c80ce28f136cb78ce75d927e8b689f9ef91630cfb69fd028ab606f0bb6772c,0x2ca332d4f4517ea568aeb07c92f8f42a1bf0cc45ae6ad92e6b54f00f69df99ef3e8f67d9669f98faea5418a6e59c1,0xd767ba5fb159b502b19803c03ba5abe4bdc9472f0,0x8449c6f16371b146437817b6bcd362e236afe641eb20aaf2da067d2c1d0db58d5b0e3d2aecc3ae976efe7dc5c27f2cef92d1bf6baa1a2e07f03780d37a9f4b969d9d78afc6fc074aa20b94a063cbbcaee1ec7b55a3b5,0x158bfc6a3d7deaf70eb9193460ab43bb8b33f845e46c399a0c83a832e55b5,0xdcd87bd5daaf5080eb53502ff4feb0c4d786726f375795fc6ee5,0x42a3d0cfcca3ae1fd2eb09ee0386bc41ebb09d2fdeac9bffd46fe7c6fc0fe9379b803c03ba43503de43f25b55c3b9,0x89deb392056cb52553698192b950bc5f2edf53f3603a466e4339682e68f0,0x6152,0x1bad2,0x1bcbd2,0x390be2d2,0x3987e2d2,0x3a9f6cd2,0xeaaca52,0x453eaf]
def reason5 : Array Nat := #[0x48291,0x12c82,0x3a8802,0x47a95,0x1048e44c4,0x13684,0x12884,0x9a4f299,0x21d209d,0x89604a,0x42aa1,0x442a5,0x8c5a00,0x8b4500,0x2293880,0xda78b1,0x361e4c,0xe07cb5,0xde7cb9,0xa23459856d0701a4d589131e0c20046904874e1810138,0x817f7a00d431890044a66544550c97a1841075109235b4c0029a0c,0x7b16e88bc1a1ab0f9c372e0cf260e43c6558192084d1804884e9527d56ce0410638,0x4aac5,0x12ed0,0x3b2050,0x4e0e24c9,0xdc94cd,0x986cd1,0x924ead5,0xa000d9,0x4728584dd,0x5752,0x5952,0x98502e5,0x150e9,0x251c2ed,0x15429eaf1]
def reasonRead (i : Nat) := ((if i < 384 then (if i < 128 then reason0 else (if i < 256 then reason1 else reason2)) else (if i < 512 then reason3 else (if i < 640 then reason4 else reason5)))).getD (i % 128) 0
def reasonA : Array Nat := #[0xa8b3c245bad73ae71c7b8b6f8c4d4ca0337a6cc8a54c73ca207e54da854ca7acf352d4a69141f772a6ce94eb9d4ea9521cf33613e7348c6d03429d9b128721d321d136d4ad79d40a8f4c5b1d6e2934ba97d28a6151a9652d,0x37327b4f289b126243e4710a6cd915d28613e7e48e63a748d99521fd4ee731cf2ae0b2dec8b52a342dad2ba4523243c22a993ee7a9be1eb51ea05329e6c61441ccb555b8db41f2935354b1bda634be9852ea5b4a296546,0x4528a113a2644a89111a224428810fa1e43a8710da1943084d082034027d4f51e83c8788f09e03be778ee9dc3b6768ec9d73ac754ea1d23a2740e79ce39a730e59c73826f8de9b6a8f50297d46a574a698d42a834a29652e,0x47e5409d0addd3b9b4d630a4729a52c8b63aa9348cce92921dfd3cb6423ef73ec0c6d85ad5513d2b4120f3c3631b5b694c89244f33fe3f6d04031f62fa503fb4c63cc6b82a912f3dfb121dcf16def07f4b634c675b9b1efc,0x8fb0ba00c0054aa9076f8eec9d4ba56fcd9db2e8e4917f0f299c96329a3f7d5784e91b9f736dcdafaaf2ee02a273220f6c5a3d1ae3540deddd97a6f44dfbb3714c87f198830b4057f5dea8c33265e4fb36e33ebb73b8b72e,0x64aba9712d259ab256418d314610c097228e458839021fe2e82d8540a201fe8fc9f89f07dd7b9f71ed3d97b1f5de23c2767eb5d4b6be94c45552674c89071f61b42d68ccf0be1762a6517e2f8eef5d93a6b4f67ded7d87be]
def reasonB : Array Nat := #[0x50c9ed2ea584a47d8e09b83646b8bf96d2b0498900f81e63045209008d68aa4541a4f48e8ad139fd29a52c9490714e01bfa7dcf31e1b69538a25329cc34a670cc15729a4687d8e50ad646b350f9fb3c649470883061e5bc277aed18fab5560955299be35e674cb13ea873f224318520945281a82784007a82da4d49226c1e82cff5fdbe4788ec5d7b1d5f0bd10f1d00af57282cfb91d124c394c2895269bd049d131e1140d62ec515329549e72ce1929,0x5eaae55aaaf50c9ed3926541882cf49e53b275ce89982f258c931011f83e06008104d4fe99cfe9fb3e658ca694b25241c818fb08df4bd2754d958fb1c62ec5189b11586ac1562905029d12c21241c788e59af3365309d12e1f63944c0860c0116e1d89a9550e93524a3d46255ca28b7079e63cb786dcdb1b1b5f4ae1542a35129e4bf97127c48c8e5cea93416824a48e1111f9bca73ce75ce2b63865409e129a854d694d27a47249dcaf354ca90e2174,0xa9b532a5549a874ca9852d6bed79a93516a0d0d9bb3666acb191b22636c5d8b311618be96e2c3566ac1572ac536a694ca9752ca5549a92522a4147a8d516a2944a885049e53c2764de9b936a6b4d49a532a644c69892fa5d4b296124a4247a8f11da3a46c8d519a324628c117a2e45a8b115a2a,0x708d95adb015ecae15b2b554aa7139a5a3f46a0ce12e21040448044d8b95a7e4f59e72e659c9189b11e22bfd7f6cf99db135aaa9ce1875e4bc7769ec8d79a0323e20c25826f05ccaff4ca29c2c82cf09da3696ccd09979c43125cc9f1131f80b38df1adb7aef5b690c8d8b2ff52e89310602c0267ec698c9832e218f7a6e3d9b9ef0d52c997035bb174e31b134266ecb7862dad5ca4d4921040379cea9c5af83362bb7268bcdb8c6e752fa0b1662a422,0x2a0514a092b226424830790c012c1d808f4de63ba773ecdd6fad746e81b4363eb6d59a7f4f662cc18c70fe1ac21812f2526a4948a8ed1ba2f44a68cba9732ae4f44f87f011d13a173ee25b3b63676ce16620033c66cc49662804ec890fb087e93c9f7eed1d87ab74be65a833f672cc792f23603a113425049890712215c2183f05a093f77ecf71e92c94c25c4b393a25e3f87e04ef37d9fb1760db1a531e636c5b87affd6ea0935e6b4ce94924e4948b,0x3eb7d5fa9f4fe97d0f9ff3be6fccf97f2be47c7f8df0fe17c0f7fef7de7bbf6fedbd9faff5beb3cb761ec1d77adf4bdb9b5356ea8c6f887015ffbf944a67cb59692164143986f0c21441e746e81cfb48676ce595b29]
def reasonDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (11 * ((x >>> 1) % 64))) % 2048) :: reasonDecode p q n (x >>> 7)
    else if x % 4 = 1 then ((q >>> (11 * ((x >>> 2) % 128))) % 2048) :: reasonDecode p q n (x >>> 9)
    else ((x >>> 2) % 2048) :: reasonDecode p q n (x >>> 13)
def reasonList (i : Nat) := reasonDecode (reasonA.getD (i / 128) 0) (reasonB.getD (i / 128) 0) 104 (reasonRead i)
def db (i : Nat) := litList i
def hints (i : Nat) := reasonList (i - 1331)
def rowOK (i : Nat) : Bool := W93Rup.run db opp i ((db i).foldl W93Rup.mark 0) (hints i)
def rangeOK (start len : Nat) := (List.range len).all fun t => rowOK (start + t)
def Slice (start stop : Nat) := ∀ i, start ≤ i → i < stop → rowOK i = true
theorem sliceOfCheck {start n : Nat} (h : rangeOK start n = true) : Slice start (start+n) := by
  intro i hlo hhi
  have hx : i - start ∈ List.range n := List.mem_range.mpr (by omega)
  have hy := List.all_eq_true.mp h (i-start) hx
  have he : start + (i - start) = i := by omega
  simpa only [he] using hy
theorem joinSlices {a b c : Nat} (p : Slice a b) (q : Slice b c) : Slice a c := by
  intro i ha hc; by_cases hb : i < b
  · exact p i ha hb
  · exact q i (Nat.le_of_not_lt hb) hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1331 : PLift (Slice 1331 1355) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1355 : PLift (Slice 1355 1379) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1379 : PLift (Slice 1379 1403) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1403 : PLift (Slice 1403 1427) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1427 : PLift (Slice 1427 1451) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1451 : PLift (Slice 1451 1475) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1475 : PLift (Slice 1475 1499) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1499 : PLift (Slice 1499 1523) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1523 : PLift (Slice 1523 1547) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1547 : PLift (Slice 1547 1571) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1571 : PLift (Slice 1571 1595) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1595 : PLift (Slice 1595 1619) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1619 : PLift (Slice 1619 1643) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1643 : PLift (Slice 1643 1667) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1667 : PLift (Slice 1667 1691) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1691 : PLift (Slice 1691 1715) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1715 : PLift (Slice 1715 1739) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1739 : PLift (Slice 1739 1763) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1763 : PLift (Slice 1763 1787) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1787 : PLift (Slice 1787 1811) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1811 : PLift (Slice 1811 1835) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1835 : PLift (Slice 1835 1859) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1859 : PLift (Slice 1859 1883) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1883 : PLift (Slice 1883 1907) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1907 : PLift (Slice 1907 1931) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1931 : PLift (Slice 1931 1955) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1955 : PLift (Slice 1955 1979) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1979 : PLift (Slice 1979 2003) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2003 : PLift (Slice 2003 2008) := ⟨sliceOfCheck (n := 5) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 1331 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 2007) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice1331.down slice1355.down) (joinSlices slice1379.down slice1403.down)) (joinSlices (joinSlices slice1427.down slice1451.down) (joinSlices slice1475.down slice1499.down))) (joinSlices (joinSlices (joinSlices slice1523.down slice1547.down) (joinSlices slice1571.down slice1595.down)) (joinSlices (joinSlices slice1619.down slice1643.down) (joinSlices slice1667.down slice1691.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice1715.down slice1739.down) (joinSlices slice1763.down slice1787.down)) (joinSlices (joinSlices slice1811.down slice1835.down) (joinSlices slice1859.down slice1883.down))) (joinSlices (joinSlices (joinSlices slice1907.down slice1931.down) (joinSlices slice1955.down slice1979.down)) slice2003.down))) i lo (by omega)) 2007 (by decide)
  have he : db 2007 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx
  simp at hi
end W99Proof
namespace W99Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[0x12,0x13,0x14,0x15,0x16,0x19,0x1c,0x23,0x24,0x25,0x34,0x35,0x36,0x37,0x39,0x3c,0x3d,0x45,0x46,0x47,0x49,0x4c,0x56,0x57,0x67,0x68,0x69,0x6a,0x6c,0x9c,0xac,0x123,0x124,0x125,0x126,0x127,0x128,0x129,0x12a,0x12c,0x134,0x135,0x136,0x137,0x139,0x13c,0x13d,0x145,0x146,0x147,0x148,0x149,0x14a,0x14c,0x156,0x157,0x15c,0x15d,0x167,0x168,0x169,0x16a,0x16c,0x16d,0x19a,0x19b,0x19c,0x1ab,0x1ac,0x1cd,0x234,0x235,0x236,0x237,0x238,0x239,0x23a,0x23b,0x23c,0x245,0x246,0x247,0x248,0x249,0x24a,0x24b,0x24c,0x256,0x257,0x258,0x259,0x25b,0x267,0x269,0x26a,0x26c,0x278,0x279,0x27a,0x289,0x28a,0x28b,0x29a,0x29b,0x29c,0x2ab,0x2ac,0x2cd,0x345,0x346,0x347,0x348,0x349,0x34a,0x34b,0x34c,0x34d,0x34f,0x356,0x357,0x358,0x359,0x35a,0x35b,0x35c,0x367,0x368,0x369,0x36a,0x36b,0x36c,0x36d,0x36e,0x36f,0x378,0x379,0x37a,0x37c,0x38a,0x38b,0x39a,0x39b,0x39c,0x39d,0x39f,0x3ab,0x3ac,0x3ad,0x3af,0x3bc,0x3bd,0x3cd,0x3cf,0x3de,0x456,0x457,0x458,0x459,0x45a,0x45b,0x45c,0x45d,0x467,0x469,0x46a,0x46b,0x46c,0x46e,0x46f,0x478,0x479,0x47a,0x47b,0x47c,0x47d,0x489,0x48a,0x48b,0x48c,0x48d,0x49a,0x49b,0x49c,0x49d,0x49f,0x4ab,0x4ac,0x4ad,0x4af,0x4bc,0x4bd,0x4cd,0x4ce,0x4cf,0x4de,0x567,0x569,0x56a,0x56b,0x56c,0x56e,0x56f,0x578,0x579,0x57a,0x57b,0x57c,0x57d,0x589,0x58a,0x58b,0x58c,0x58d,0x59a,0x59b,0x59c,0x5ab,0x5ac,0x5ad,0x5bc,0x5bd,0x5cd,0x5de,0x678,0x679,0x67a,0x67b,0x67c,0x67d,0x689,0x68a,0x68b,0x68c,0x68d,0x69a,0x69b,0x69c,0x69d,0x69f,0x6ab,0x6ac,0x6ad,0x6af,0x6bc,0x6bd,0x6cd,0x6cf,0x6ef,0x789,0x78a,0x78b,0x78c,0x78d,0x78e,0x78f,0x79a,0x79b,0x79c,0x79d,0x7ab,0x7ac,0x7ad,0x7ae,0x7bc,0x7bd,0x7be,0x7cd,0x7de,0x89a,0x89c,0x8ab,0x8ac,0x8ad,0x8ae,0x8bc,0x8bd,0x8bf,0x8cd,0x8de,0x9ab,0x9ac,0x9ad,0x9af,0x9bc,0x9cd,0x9cf,0x9de,0xabc,0xabd,0xabe,0xabf,0xacd,0xacf,0xade,0xaef,0xbcd,0xbde,0xbef,0xcde,0xcef,0xdef,0x1106,0x1107,0x1108,0x1109,0x110a,0x110c,0x1116,0x1117,0x1118,0x1119,0x111a,0x111b,0x111c,0x111d,0x1129,0x112a,0x112b,0x112c,0x112d,0x1139,0x113a,0x113b,0x113c,0x113d,0x113e,0x113f,0x114a,0x114b,0x114c,0x114d,0x114e,0x114f,0x115e,0x115f,0x116b,0x116c,0x116d,0x116f,0x119f,0x1205,0x1206,0x1207,0x1208,0x1209,0x120a,0x1217,0x1218,0x1219,0x121a,0x121b,0x121c,0x1226,0x1227,0x1228,0x122a,0x122b,0x122c,0x122d,0x123a,0x123b,0x123c,0x123d,0x124a,0x124b,0x124c,0x124d,0x125b,0x125c,0x125d,0x125f,0x126b,0x126c,0x126d,0x126e,0x126f,0x127c,0x127d,0x127f,0x128f,0x1305,0x1306,0x1307,0x1308,0x1309,0x130a,0x1317,0x1318,0x1319,0x131a,0x131b,0x131c,0x1326,0x1327,0x1328,0x132a,0x132b,0x132c,0x132d,0x133a,0x133b,0x133c,0x133d,0x134a,0x134b,0x134c,0x134d,0x135b,0x135c,0x135d,0x135f,0x136b,0x136c,0x136d,0x136e,0x136f,0x137c,0x137d,0x137f,0x138f,0x1406,0x1407,0x1408,0x1409,0x140a,0x140c,0x1416,0x1417,0x1418,0x1419,0x141a,0x141b,0x141c,0x141d,0x1429,0x142a,0x142b,0x142c,0x142d,0x1439,0x143a,0x143b,0x143c,0x143d,0x143e,0x143f,0x144a,0x144b,0x144c,0x144d,0x144e,0x144f,0x145e,0x145f,0x146b,0x146c,0x146d,0x146f,0x149f]

def point16 (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag12 (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def atom (i : Nat) : Atom :=
  let n := physical.getD i 0
  if n < 4096 then .inl (point16 (n / 256), point16 (n / 16), point16 n)
  else .inr (tag12 ((n - 4096) / 256), point16 (n / 16), point16 n)

def asLit (v : Nat) : Atom × Bool := (atom (v / 2), decide (v % 2 = 1))
def model (h : Coloring) (v : Nat) : Prop := atomValue h (atom (v / 2)) = decide (v % 2 = 1)

theorem opposite (h : Coloring) (v : Nat) : model h v → ¬ model h (W99Proof.opp v) := by
  intro hp hn
  have d : (W99Proof.opp v) / 2 = v / 2 := by unfold W99Proof.opp; split <;> omega
  have e : (W99Proof.opp v) % 2 ≠ v % 2 := by unfold W99Proof.opp; split <;> omega
  unfold model at hp hn
  rw [d] at hn
  have eq := hp.symm.trans hn
  by_cases a : v % 2 = 1 <;> by_cases b : (W99Proof.opp v) % 2 = 1 <;> simp_all

def units : List W40Rules.Unit := [((6,7,8),false),((7,8,9),false),((5,6,7),true),((8,9,10),true),((12,13,14),false),((6,9,11),true),((1,2,3),false),((7,8,11),false),((5,6,9),true),((11,13,14),true),((7,9,12),true)]

/-- Recover a geometric rule from a numeric clause. Every proposed rule is tested below. -/
def guess : AtomClause → Rule
  | [(.inl (a,b,c), s)] => .unit a b c s
  | [(.inr (k,a,b), _), (.inr _, _)] =>
      if k.val = 3 then .joined44 a b else .joined35 a b
  | [(.inl (a,x,b), _), (.inr _, _)] => .end3True a x b
  | [(.inl (a,x,y), s), (.inl (_,_,b), _), (.inr _, _)] =>
      if s then .end4False a x y b else .end4True a x y b
  | [(.inl (a,x,y), _), (.inl (_,_,z), _), (.inl (_,_,b), _), (.inr _, _)] =>
      .end5False a x y z b
  | [(.inl (a,b,c), _), (.inl (_,_,d), _), (.inl (_,_,e), _), (.inl (_,_,f), _)] =>
      .noFalse6 a b c d e f
  | [(.inl (a,b,c), f), (.inl (_,y,d), m), (.inl (z,_,e), _)] =>
      if f = m then .noTrue5 a b c d e
      else if b = y then .packet a b c d (if z = a then 0 else 1) (!f)
      else .packet a b y d (if c = y then 2 else 3) (!f)
  | _ => .unit 0 0 0 false

def translated (i : Nat) := (W99Proof.db i).map asLit

def sourceOK (i : Nat) : Bool :=
  let c := translated i
  let r := guess c
  decide (r.Valid units) && decide (r.clause = c)

theorem sourceSound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    {i : Nat} (ok : sourceOK i = true) : W93Rup.Satisfied (model h) (W99Proof.db i) := by
  have hpair := Bool.and_eq_true_iff.mp ok
  let r := guess (translated i)
  have valid : r.Valid units := of_decide_eq_true hpair.1
  have shape : r.clause = translated i := of_decide_eq_true hpair.2
  have raw := clause_sound hp hn hu valid
  obtain ⟨entry, hentry, hv⟩ := List.any_eq_true.mp raw
  rw [shape] at hentry
  obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hentry
  refine ⟨v, hm, ?_⟩
  simpa [asLit, model] using hv

def SourceSlice (a b : Nat) := ∀ i, a ≤ i → i < b → sourceOK i = true
theorem sourceChecked {start n : Nat}
    (h : ((List.range n).all fun k => sourceOK (start+k)) = true) : SourceSlice start (start+n) := by
  intro i hlo hhi
  have hmem : i-start ∈ List.range n := List.mem_range.mpr (by omega)
  have hy := List.all_eq_true.mp h (i-start) hmem
  have he : start + (i-start) = i := by omega
  simpa only [he] using hy
theorem sourceJoin {a b c : Nat} (l : SourceSlice a b) (r : SourceSlice b c) : SourceSlice a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact l i ha hb
  · exact r i (Nat.le_of_not_lt hb) hc

end W99Geom


namespace W99Geom
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source0 : PLift (SourceSlice 0 64) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source64 : PLift (SourceSlice 64 128) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source128 : PLift (SourceSlice 128 192) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source192 : PLift (SourceSlice 192 256) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source256 : PLift (SourceSlice 256 320) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source320 : PLift (SourceSlice 320 384) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source384 : PLift (SourceSlice 384 448) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source448 : PLift (SourceSlice 448 512) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source512 : PLift (SourceSlice 512 576) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source576 : PLift (SourceSlice 576 640) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source640 : PLift (SourceSlice 640 704) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source704 : PLift (SourceSlice 704 768) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source768 : PLift (SourceSlice 768 832) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source832 : PLift (SourceSlice 832 896) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source896 : PLift (SourceSlice 896 960) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source960 : PLift (SourceSlice 960 1024) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1024 : PLift (SourceSlice 1024 1088) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1088 : PLift (SourceSlice 1088 1152) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1152 : PLift (SourceSlice 1152 1216) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1216 : PLift (SourceSlice 1216 1280) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1280 : PLift (SourceSlice 1280 1331) := ⟨sourceChecked (n := 51) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W99Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source64.down) (sourceJoin source128.down source192.down)) (sourceJoin (sourceJoin source256.down source320.down) (sourceJoin source384.down source448.down))) (sourceJoin (sourceJoin (sourceJoin source512.down source576.down) (sourceJoin source640.down source704.down)) (sourceJoin (sourceJoin source768.down source832.down) (sourceJoin source896.down source960.down)))) (sourceJoin (sourceJoin (sourceJoin source1024.down source1088.down) (sourceJoin source1152.down source1216.down)) source1280.down)) i (Nat.zero_le i) hi)
end W99Geom
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h hp h0 h1 h2 h3 _ hn4 h5 _ hn6 hn7 h89 h10
  have neg (v : Bool) (hv : ¬v = true) : v = false := by
    cases v with
    | false => rfl
    | true => exact False.elim (hv rfl)
  have h4 := neg _ hn4
  have h6 := neg _ hn6
  have h7 := neg _ hn7
  obtain ⟨h8, h9⟩ := h89
  apply W99Geom.finiteOutcome h hp
  intro u hu
  simp only [W99Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
