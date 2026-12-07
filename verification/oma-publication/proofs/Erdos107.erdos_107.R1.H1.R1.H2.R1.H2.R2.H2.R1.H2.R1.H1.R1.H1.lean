import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# The eight-anchor case of Erdős 107

The statement and reflection reduction are by @paulogeyer. The finite coloring
rules and semantic bridge reuse the W40 and W93 formalizations. The numeric
table encodes a new reverse unit propagation proof for these eight signs.
Every source clause is matched to a valid geometric rule. The kernel checks
each learned clause against earlier rows and derives the empty clause.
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



namespace W93Proof

def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1


def clauses0 : Array Nat := #[0x204801800,0x214001800,0x214009800,0x205002800,0x214c02001,0x214802800,0x214c0a001,0x205c03001,0x205803800,0x215403001,0x21540b001,0x216005800,0x217c07001,0x208c02003,0x209804802,0x21a004802,0x21a805802,0x21cc03005,0x21cc16005,0x20d407005,0x21ec07005,0x21f41b005,0x22540600b,0x225c0700b,0x22840800f,0x20b40b015,0x22ec0b015,0x22ec16015,0x22f80d814,0x230c19015,0x23140f015,0x23141a015]
def clauses1 : Array Nat := #[0x231c10015,0x231c1b015,0x235c0f017,0x211c0e01b,0x23b40e01b,0x23c40f01b,0x242c1001f,0x246c16023,0x247013822,0x24cc14025,0x250815826,0x26041a02d,0x26041e02d,0x26041e035,0x260c1b02d,0x21041802f,0x26401982e,0x267c1a031,0x21341b035,0x27841d039,0x278423039,0x27941e039,0x27cc1e03b,0x281c1f03d,0x281c2603d,0x289c22041,0x22a429051,0x22a432053,0x21a02b850,0x21ac2c051,0x22bc2c051,0x22b82c850]
def clauses2 : Array Nat := #[0x22c42d051,0x21cc2a053,0x22ec2a053,0x22ec39053,0x22f02b852,0x21dc2c053,0x22fc2c053,0x22f82c852,0x23042d053,0x23082e852,0x23143d053,0x231c30053,0x22082c854,0x23442c055,0x23402c854,0x234441059,0x22142d055,0x234c2d055,0x234842854,0x221c2f055,0x235c2f055,0x235c43055,0x235c4305f,0x236430055,0x236444061,0x237431055,0x22342c057,0x22542d059,0x23b42d059,0x23b44a059,0x23b82e858,0x225c2f059]
def clauses3 : Array Nat := #[0x23c42f059,0x23c44b059,0x22742f05b,0x23ec2f05b,0x22843005f,0x242c3005f,0x242c50061,0x246c39065,0x247034864,0x247835864,0x223435069,0x225c3806b,0x25e83b872,0x221c3d073,0x26043d073,0x260443073,0x260c3e073,0x278442083,0x27844a083,0x279443083,0x27944b083,0x27cc43085,0x281c44087,0x281c50087,0x282c45087,0x289c4908d,0x292450093,0x2a4c4e09b,0x22ec550a9,0x246c550a9,0x246c5d0a9,0x22f4560a9]
def clauses4 : Array Nat := #[0x2474560a9,0x24745e0a9,0x22fc570a9,0x247c5f0a9,0x2304580a9,0x2484600a9,0x230c590a9,0x248c590a9,0x2494620a9,0x249c630a9,0x24ac650a9,0x233c560ab,0x2344570ab,0x2340578aa,0x24c8688ae,0x235c5a0ab,0x24e46b0ab,0x24ec6c0ab,0x2390598ac,0x2508728ac,0x2508728b2,0x239c5a0ad,0x2520758ac,0x23b0588ae,0x2534760af,0x2530768b0,0x2538778b2,0x23c45a0af,0x2544780af,0x2560598b0,0x256c5a0b1,0x25ac850b5]
def clauses5 : Array Nat := #[0x25e0678bc,0x23445f0bb,0x23405f8ba,0x25e85f8ba,0x25e8688be,0x25f0698ba,0x25f0698c0,0x235c620bb,0x2604620bb,0x26046b0bb,0x26046b0c5,0x260c630bb,0x260c6c0bb,0x261c6e0bb,0x23845f0bd,0x263c710c1,0x2640618bc,0x2640728bc,0x2640728c2,0x2650748bc,0x2658758bc,0x23b0608be,0x266c760bf,0x23b8618be,0x2670778be,0x2670778c2,0x23c4620bf,0x267c780bf,0x267c780c5,0x2680798be,0x26987c8c0,0x26987c8c2]
def clauses6 : Array Nat := #[0x26c4820c5,0x26d0848c2,0x26e4850c5,0x2384680cf,0x2758728ce,0x2758728d4,0x2768748ce,0x2770758da,0x2784690d1,0x2784760d1,0x2784760d3,0x2780768d2,0x2788778d0,0x23c46b0d1,0x27946b0d1,0x2794780d1,0x2794780d7,0x2798798d0,0x27c07c8d2,0x23ec6b0d3,0x27cc6b0d3,0x27cc7d0d7,0x23f46c0d3,0x27dc7f0d3,0x27e4800d3,0x27ec810d3,0x2804830d5,0x28086d8d4,0x281c6c0d7,0x281c850d7,0x28246d0d7,0x2824860d7]
def clauses7 : Array Nat := #[0x24386e8d6,0x282c6e0d7,0x282c870d7,0x28488a8dc,0x2888768e2,0x289c730e1,0x289c780e1,0x28a4790e1,0x28d8748e2,0x2428748e6,0x2920748e6,0x2924850e7,0x29807c8ec,0x298c780ed,0x2988788ec,0x298c7d0ed,0x29947e0ed,0x29a47a0ed,0x29a4800ed,0x29bc780ef,0x29bc820f1,0x29e0798f0,0x29f47a0f1,0x29f4870f1,0x29f0878f0,0x2a4c7d0f9,0x241c7e0f9,0x2a547e0f9,0x2a7c7e0fb,0x2a78858fc,0x2b648710b,0x2b7c8710d]
def clauses8 : Array Nat := #[0x2b948c10f,0x2bac8a113,0x2bc48c115,0x24c48e11b,0x25e08e91a,0x25e09891a,0x25e09891c,0x24cc8f11b,0x24c88f91a,0x25e88f91a,0x25ec9911b,0x25f09091a,0x25f09a920,0x24e49211b,0x26049211b,0x26049c11b,0x260c9d11b,0x24fc8f11d,0x263c9011d,0x26409191c,0x2640a191c,0x25189391c,0x2650a391c,0x2650a3926,0x2658a491c,0x2670a791e,0x2670a7922,0x25449211f,0x2698ac920,0x259093922,0x26c893922,0x26d0b3922]
def clauses9 : Array Nat := #[0x26d0b3928,0x26e8b6924,0x270894926,0x24fc99131,0x27589b930,0x2758a1930,0x2758a1936,0x2770a4930,0x27849a133,0x2808b3936,0x282cb7139,0x253ca113f,0x289ca213f,0x289ca813f,0x28a4a313f,0x28c8a1940,0x28c8ac942,0x2900a3942,0x2904b2147,0x25a8a3944,0x2924b5145,0x2948b8946,0x2950a5946,0x2980ac94c,0x298ca814d,0x298cad14d,0x29f4ab151,0x2a4cad159,0x2a54ae159,0x2a5cb315f,0x2a78ae95a,0x2a78b595c]
def clauses10 : Array Nat := #[0x2af0b2962,0x25b0b3962,0x25c0b3964,0x2b08b3964,0x2b08b8964,0x2b08b8966,0x2b10b4964,0x2b28b4966,0x2b3cbb167,0x2be0bb974,0x2634bd179,0x263cbe179,0x2754be179,0x2750c797c,0x2758c8978,0x2758c897e,0x2764c9181,0x2768ca978,0x2770cb978,0x266cbe17b,0x2784be17b,0x2780cd97c,0x2788ce97a,0x2788ce97e,0x267cc017b,0x2678c097a,0x2698bf97c,0x27c0bf97c,0x27c0d397c,0x26a0c097c,0x27d0c197c,0x27d0d597c]
def clauses11 : Array Nat := #[0x2800d997e,0x2808da97e,0x2810db97e,0x26e0c1980,0x281cc1181,0x281cdc181,0x2818dc982,0x282cc3181,0x282cde181,0x282cde187,0x2834c4181,0x2834df181,0x2840e1982,0x284cc3183,0x284ce2183,0x2854e3183,0x285ce4183,0x2864c3185,0x2874e6187,0x287ce7187,0x2884e8189,0x2674c818d,0x267cc918d,0x289cc918d,0x289ccf18d,0x28a4d018d,0x28b4d218d,0x2698c898e,0x28c8c898e,0x28c8d3990,0x28d4d418f,0x28d4d4193]
def clauses12 : Array Nat := #[0x28dcd518f,0x26c0c9990,0x28fcd8193,0x26ccca191,0x2904ca191,0x2904d9195,0x2900d9994,0x290cda191,0x2908da990,0x26e0ca992,0x2920ca992,0x2924dc193,0x2928dd992,0x2930de992,0x2980ce99a,0x2980d399a,0x2980d399c,0x298ccf19b,0x2988cf99a,0x298cd419b,0x298cd419f,0x2994d019b,0x2990d099a,0x2994d519b,0x29a0d799a,0x29bcd819f,0x26ccd019d,0x29c4d019d,0x29c0d999c,0x29c0d99a0,0x29e0d099e,0x29e0dc99e]
def clauses13 : Array Nat := #[0x29e0dc9a0,0x29f4de1a5,0x2a08e19a0,0x2a4cd41a7,0x2a4cd81a9,0x2a54d51a7,0x26f4d71a9,0x2a8cde1a9,0x2aa0e19aa,0x2aa8d79aa,0x2af0d99b0,0x2b00db9b0,0x2b08da9b2,0x2b10db9b2,0x2b5cdd1b9,0x2b5ce11b9,0x2b64e21b9,0x2b6ce31b9,0x2b7cde1bb,0x2b94e61bd,0x2bace21c3,0x2bc4e61c5,0x2888f09d4,0x278ceb1d3,0x2794ec1d3,0x289cec1d3,0x289cf21d3,0x28b4f51d3,0x28bcf61d3,0x28c4f71d3,0x28c8f89d6,0x27d4ed1d5]
def clauses14 : Array Nat := #[0x28f4fe1d5,0x28f8ff9d6,0x2804ed1d7,0x280cee1d7,0x2808ee9d6,0x2909019d6,0x2925031d9,0x292d041d9,0x293d061d9,0x2945071d9,0x2980f19e0,0x2980f89e0,0x27ccf21e1,0x27c8f29e0,0x298cf21e1,0x2994f31e1,0x2994fa1e1,0x2990fa9e0,0x299cf41e1,0x299cfb1e1,0x29a4f51e1,0x29a4fc1e1,0x29e1039e4,0x2824f41e5,0x29f5051e5,0x29fd061e5,0x2a15091e7,0x2a4cf91f1,0x2a4cff1f3,0x2a54fa1f1,0x2a55001f5,0x2a5d011f7]
def clauses15 : Array Nat := #[0x2a7cfa1f3,0x282cfc1f3,0x2a8cfc1f3,0x2a8d051f3,0x2a8d051f9,0x2a89059f8,0x2a95061f3,0x2a9d071f3,0x2aa5081f5,0x284cfc1f5,0x2adcfd1f9,0x2add0e1f9,0x2ae50f1f9,0x2aed101fb,0x2b5d04207,0x2b5d08207,0x284d05207,0x2b6505207,0x2b6509207,0x2b6d06207,0x2b6d0a207,0x2b750b207,0x2b7d05209,0x28750620b,0x2b950620b,0x2b950e20b,0x2b9d0f20b,0x2bad09211,0x2bad0c213,0x2bc50e213,0x298112a22,0x298119a22]
def clauses16 : Array Nat := #[0x28d113a22,0x298913a22,0x28d914a22,0x299114a22,0x29911ba22,0x29a116a22,0x29c120a24,0x29c921a24,0x29d122a24,0x29e114a26,0x29e124a26,0x29e124a28,0x294915a28,0x2a0915a28,0x295116a28,0x2a1116a28,0x2a4d1f235,0x2a5520237,0x2a5d21239,0x29211ba34,0x2a7d24235,0x2a7924a34,0x2a8125a38,0x2a9d28235,0x2a9928a34,0x29491ca36,0x2aa11ca36,0x2aa129a36,0x2aa129a38,0x2aa91da36,0x2ac11da38,0x2ae51e23b]
def clauses17 : Array Nat := #[0x292120a3e,0x2af921a3e,0x2b0122a3e,0x2b0921a40,0x2b0929a40,0x295122a40,0x2b1122a40,0x2b112aa40,0x2b2922a42,0x2b292ca42,0x2b5d25249,0x2b5925a48,0x2b5d29249,0x2b5929a48,0x295928a48,0x2b9d2824d,0x2ba52824f,0x2bad2a253,0x2bad2c253,0x2bad2c255,0x2bb92ea52,0x29c132a60,0x29e132a62,0x2a7d3c263,0x2a7d3c265,0x2a8d34263,0x2a8d3e263,0x2a953f263,0x2a9d40263,0x2aa533265,0x2a1534265,0x2aad34265]
def clauses18 : Array Nat := #[0x2add35269,0x2add46269,0x2ae547269,0x2aed4826b,0x29e138a6e,0x2af53c271,0x2b053e26f,0x2b0d41271,0x2a153a271,0x2b2d44273,0x2b2944a74,0x2a093da78,0x2b593da78,0x2b5941a78,0x2a113ea78,0x2b613ea78,0x2bad42283,0x2bad44285,0x2af54f293,0x2afd50293,0x2b0d54295,0x2b1555295,0x2aa55029f,0x2aa150a9e,0x2b5950a9e,0x2b5954a9e,0x2aad5129f,0x2aa951a9e,0x2b6155a9e,0x2b6956a9e,0x2b7958aa0,0x2b85592a1]
def clauses19 : Array Nat := #[0x2b9152aa2,0x2b915baa2,0x2b915baa4,0x2b9d5c2a3,0x2bad552a9,0x2bad582a9,0x2bad582ab,0x2bb5592a9,0x2bb159aa8,0x2bb95aaa8,0x2bc55b2ab,0x2bcd5c2ab,0x2bdd5b2b1,0x2bdd5b2b3,0x2be95dab2,0x2bf55c2b7,0x2bf55d2b7,0x2b095fabc,0x2bad622c3,0x2bad652c3,0x2bad652c5,0x2bb166ac2,0x2bb967ac2,0x2b4166aca,0x2bd966aca,0x2be96aacc,0x2bad6c2d7,0x2bad6f2d7,0x2bb56d2d7,0x2bb5702d7,0x2b956d2d9,0x2bc5722d9]
def clauses20 : Array Nat := #[0x2bcd732d9,0x2bd5742db,0x2bdd722df,0x2bed742e1,0x2bf5732e5,0x2bf5742e5,0x2bc5762eb,0x2bdd762eb,0x2bdd782eb,0x2be5792eb,0x2bed7a2ed,0x2bf5792f1,0x2bf57a2f1,0x2bf17aaf0,0x2bf17daf6,0x2bf17daf8,0x22a828000,0x22b028000,0x22b828000,0x22c028000,0x22c828000,0x22d828000,0x22e028000,0x22f029000,0x22f829000,0x230029000,0x230829000,0x231029000,0x23382a000,0x23402a000,0x23482a000,0x23502a000]
def clauses21 : Array Nat := #[0x23582a000,0x23902b000,0x23a02b000,0x23a82b000,0x23b82c000,0x23c82c000,0x23e02d000,0x23e82d000,0x24202e000,0x24282f000,0x247032002,0x247832002,0x248832002,0x249832002,0x24a032002,0x24c033002,0x24c833002,0x24d833002,0x250834002,0x251834002,0x252034002,0x253835002,0x255035002,0x256036002,0x25f039004,0x26403a004,0x26583a004,0x26703b004,0x26883b004,0x275840006,0x278841006,0x28c847008]
def clauses22 : Array Nat := #[0x290848008,0x29804a00a,0x24c055012,0x250856012,0x251856012,0x252056012,0x252856012,0x253857012,0x254857012,0x256058012,0x259859012,0x25a85a012,0x25c05b012,0x25d85c012,0x25f05d014,0x26405e014,0x26705f014,0x275867016,0x276867016,0x278868016,0x27c069016,0x28186b016,0x290872018,0x29807601a,0x29d07701a,0x25f08d022,0x26408e022,0x26508e022,0x26588e022,0x26708f022,0x269890022,0x26c891022]
def clauses23 : Array Nat := #[0x26e092022,0x270893022,0x275898024,0x27c09a024,0x28c8a0026,0x2900a1026,0x2908a1026,0x2918a1026,0x2920a2026,0x2948a3026,0x2950a3026,0x2a08a9028,0x2b08b202a,0x2b30b302a,0x27c0be02c,0x27c8be02c,0x28c8c702e,0x2908c802e,0x2948ca02e,0x2b08d9032,0x298111040,0x2b3121042,0x24c055050,0x250856050,0x251856050,0x252056050,0x253857050,0x255057050,0x256058050,0x25f05d052,0x26405e052,0x26505e052]
def clauses24 : Array Nat := #[0x26585e052,0x26705f052,0x26805f052,0x269860052,0x26c861052,0x26d061052,0x26d861052,0x26e062052,0x270863052,0x275867054,0x276867054,0x278868054,0x279868054,0x27c069054,0x27c869054,0x27d869054,0x28006a054,0x28186b054,0x28c871056,0x290072056,0x290872056,0x292073056,0x294874056,0x298076058,0x29c077058,0x29e078058,0x2b088305c,0x2b308405c,0x25f08d064,0x26408e064,0x26508e064,0x26588e064]
def clauses25 : Array Nat := #[0x26708f064,0x269890064,0x26a890064,0x26c891064,0x26d091064,0x26d891064,0x26e092064,0x270893064,0x275898066,0x278899066,0x27c09a066,0x27c89a066,0x27d09a066,0x28009b066,0x28089b066,0x28c8a0068,0x2900a1068,0x2908a1068,0x2910a1068,0x2918a1068,0x2920a2068,0x2948a3068,0x2980a606a,0x29c0a706a,0x29d0a706a,0x29e0a806a,0x2af0b106e,0x2b08b206e,0x27c0be072,0x27c8be072,0x27d0be072,0x28c8c7074]
def clauses26 : Array Nat := #[0x2908c8074,0x2980cd076,0x2b5903086,0x29811108c,0x2b3121090,0x2b594f09c,0x28189c0aa,0x28289c0aa,0x28c8a00ac,0x2908a10ac,0x2948a30ac,0x2980a60ae,0x29c8a70ae,0x2a08a90ae,0x2b08b20b2,0x2758bc0ba,0x27c0be0ba,0x27c8be0ba,0x27d8be0ba,0x2808bf0ba,0x2818c00ba,0x2840c10ba,0x28c8c70bc,0x2980cd0be,0x29e0cf0be,0x2a08d00be,0x2b08d90c2,0x2b58dc0c4,0x2980f00d0,0x2b59030d6,0x2981110e0,0x2a791a0e2]
def clauses27 : Array Nat := #[0x2aa11b0e2,0x2af11f0e4,0x2b09200e4,0x2b81250e6,0x2bb1290e8,0x2bc12a0e8,0x2b593c0f0,0x2b613c0f0,0x2b893d0f0,0x2b913e0f0,0x2758bc11a,0x2788bd11a,0x2798bd11a,0x27a0bd11a,0x27c0be11a,0x27c8be11a,0x27d0be11a,0x27d8be11a,0x27e0be11a,0x2808bf11a,0x2818c011a,0x2820c011a,0x2840c111a,0x2848c111a,0x28c8c711c,0x2900c811c,0x2908c811c,0x2910c811c,0x2920c911c,0x2948ca11c,0x2950ca11c,0x2960cb11c]
def clauses28 : Array Nat := #[0x2968cb11c,0x2970cb11c,0x2978cc11c,0x2980cd11e,0x29c0ce11e,0x29c8ce11e,0x29e0cf11e,0x2a08d011e,0x2a78d4120,0x2aa0d5120,0x2ac8d6120,0x2af0d8122,0x2b08d9122,0x2b10d9122,0x2b28da122,0x2b30da122,0x2b38da122,0x2b40db122,0x2b58dc124,0x2b90de124,0x2bb0e1126,0x2bb8e1126,0x2bc0e2126,0x2948ed130,0x2980f0132,0x29c0f1132,0x2b5903138,0x2b7904138,0x29811113e,0x2a791a140,0x2aa11b140,0x2ac11c140]
def clauses29 : Array Nat := #[0x2ac91c140,0x2af11f142,0x2b0920142,0x2b1920142,0x2b2120142,0x2b2921142,0x2b3121142,0x2b3921142,0x2b4122142,0x2b8125144,0x2b9126144,0x2bb129146,0x2bb929146,0x2bc12a146,0x2bf12f14a,0x2b593c150,0x2b613c150,0x2b895015a,0x2b915115a,0x2bc15515c,0x2bd95815e,0x2bb161164,0x2bb961164,0x2bc162164,0x2bd163164,0x2bd965166,0x2be165166,0x2be966166,0x2bf168168,0x2bf17216e,0x2be976170,0x2bf178172]
def clauses30 : Array Nat := #[0x2bf17b174,0x28c8ea178,0x2900eb178,0x2908eb178,0x2910eb178,0x2920ec178,0x2948ed178,0x2950ed178,0x2980f017a,0x29c0f117a,0x29c8f117a,0x29e0f217a,0x2a08f317a,0x2a78f917c,0x2aa0fa17c,0x2aa8fa17c,0x2ac8fb17c,0x2ad8fc17c,0x2ae0fc17c,0x2af0ff17e,0x2b090017e,0x2b210017e,0x2b290117e,0x2b310117e,0x2b390117e,0x2b5903180,0x2b6103180,0x2b7904180,0x2b8104180,0x2b9105180,0x2bb108182,0x2bb908182]
def clauses31 : Array Nat := #[0x2bc109182,0x2bf10e186,0x29811118c,0x2a791a18e,0x2aa11b18e,0x2aa91b18e,0x2ac91c18e,0x2ad91d18e,0x2af11f190,0x2b0920190,0x2b1120190,0x2b2921190,0x2b3121190,0x2b3921190,0x2b8125192,0x2b9126192,0x2bb129194,0x2bb929194,0x2bc12a194,0x2be12c196,0x2b593c19e,0x2b613c19e,0x2bc1421a0,0x2b594f1a8,0x2b91511a8,0x2bc1551aa,0x2bc9551aa,0x2be9591ac,0x2bf15b1ae,0x2b595e1b0,0x2b815f1b0,0x2b91601b0]
def clauses32 : Array Nat := #[0x2bb1611b2,0x2bb9611b2,0x2bc1621b2,0x2bd9651b4,0x2be1651b4,0x2be9661b4,0x2bf1681b6,0x2be9761c2,0x2bf1781c4,0x2bf17b1ca,0x2981111d2,0x2ac9331e0,0x2ad9341e0,0x2b593c1e4,0x2b613c1e4,0x2b813d1e4,0x2b913e1e4,0x2bf1461ea,0x2bf17220a,0x2a4930222,0x2a5130222,0x2a5930222,0x2a6130222,0x2a6930222,0x2a7130222,0x2a7931222,0x2a8131222,0x2aa132222,0x2aa932222,0x2ab132222,0x2ab932222,0x2ac133222]
def clauses33 : Array Nat := #[0x2ac933222,0x2ad133222,0x2ad934222,0x2ae134222,0x2ae935222,0x2af137224,0x2b0938224,0x2b1938224,0x2b2138224,0x2b2939224,0x2b3139224,0x2b3939224,0x2b413a224,0x2b493a224,0x2b513b224,0x2b593c226,0x2b613c226,0x2b693c226,0x2b713c226,0x2b813d226,0x2b893d226,0x2b913e226,0x2bb141228,0x2bb941228,0x2bc142228,0x2bd94422a,0x2be14422a,0x2be94522a,0x2bf14622c,0x2b594f234,0x2b8150234,0x2b9151234]
def clauses34 : Array Nat := #[0x2bb154236,0x2bb954236,0x2bc155236,0x2bc955236,0x2bd156236,0x2bd958238,0x2be158238,0x2be959238,0x2bf15b23a,0x2b595e23e,0x2b815f23e,0x2b895f23e,0x2b916023e,0x2b996023e,0x2bb161240,0x2bb961240,0x2bc162240,0x2bc962240,0x2bd163240,0x2bd965242,0x2be165242,0x2be966242,0x2bf168244,0x2be16f24a,0x2bf17224c,0x2be976252,0x2bf178254,0x2bf17b258,0x2bb16b278,0x2bb96b278,0x2bc16c278,0x2bd16d278]
def clauses35 : Array Nat := #[0x2bd96f27a,0x2be16f27a,0x2bf17227c,0x2bf17b288,0x2be9702a0,0x2bf1722a2,0x2be9762a8,0x2bf1782aa,0x2bf17b2b0,0x2bd96f2be,0x2be16f2be,0x2be9702be,0x2bf1722c0,0x2be9762c2,0x2bf1782c4,0x2bf17b2ca,0x12362a428801,0x123e2a428801,0x124a2a428801,0x124e2a428801,0x12562a428801,0x125a2a428801,0x125e2a428801,0x12762ac28801,0x127e2b428801,0x12a22bc28801,0x12b62c428801,0x12f62ec29801,0x13022ec29801,0x13062ec29801,0x130e2ec29801,0x13122ec29801]
def clauses36 : Array Nat := #[0x13162ec29801,0x131a2f429801,0x133e2fc29801,0x134a2fc29801,0x135230429801,0x137231429801,0x137a31429801,0x137e31429801,0x138231429801,0x138a31c29801,0x138e31c29801,0x139231c29801,0x139a32c29801,0x139e32c29801,0x13a233429801,0x13e634c2a801,0x13f234c2a801,0x13fa34c2a801,0x140e35c2a801,0x141635c2a801,0x141a35c2a801,0x141e35c2a801,0x14263642a801,0x142a3642a801,0x142e3642a801,0x143a3742a801,0x143e3742a801,0x144237c2a801,0x144e3842b801,0x14c63b42c801,0x14d23b42c801,0x14da3b42c801]
def clauses37 : Array Nat := #[0x14de3bc2c801,0x14fa3c42c801,0x14fe3c42c801,0x15023c42c801,0x150a3cc2c801,0x151a3d42c801,0x151e3d42c801,0x15223dc2c801,0x154a3ec2d801,0x154e3ec2d801,0x15623fc2d801,0x156e4042d801,0x15724042d801,0x157640c2d801,0x15b242c2f801,0x15b642c2f801,0x15ba42c2f801,0x15be4342f801,0x15ca43c2f801,0x15ce43c2f801,0x15d24442f801,0x15d644c30801,0x15e245430801,0x15ea45c30801,0x15fa46431801,0x130246c32803,0x130646c32803,0x130e46c32803,0x137249432803,0x15ca5bc38803,0x140e60439805,0x141660439805]
def clauses38 : Array Nat := #[0x141a60439805,0x141e60439805,0x143a61c39805,0x143e61c39805,0x15ca6f43d805,0x15fa7343f805,0x14c678441807,0x14ca78441807,0x15627dc42807,0x156e7e442807,0x15b281c43807,0x15b681c43807,0x15ba81c43807,0x15be82443807,0x15ca82c43807,0x15ce82c43807,0x15d283443807,0x15e284c44807,0x15fa87445807,0x14fa89c46809,0x154698c4a80b,0x156e9a44a80b,0x15ca9f44b80b,0x15faa344c80b,0x15faadc4f80d,0x15d6b5c5080f,0x15e2b645080f,0x15eab6c5080f,0x15fab945180f,0x15eebac52811,0x15fabc453811,0x12f646c54813]
def clauses39 : Array Nat := #[0x130246c54813,0x130e46c54813,0x131a47454813,0x139a4ac54813,0x139e4ac54813,0x144e4fc56813,0x140e6045d815,0x14166045d815,0x141a6045d815,0x141e6045d815,0x143a61c5d815,0x143e61c5d815,0x14426245d815,0x14c666c5f815,0x15b26e462815,0x15fa73465815,0x14c678468817,0x15467cc69817,0x154a7cc69817,0x154e7cc69817,0x15567d469817,0x156e7e469817,0x15727e469817,0x15b281c6b817,0x15b681c6b817,0x15ba81c6b817,0x15ca82c6b817,0x15ce82c6b817,0x15d28346b817,0x15d68446c817,0x15fa8746e817,0x154698c7681b]
def clauses40 : Array Nat := #[0x154a98c7681b,0x154e98c7681b,0x15569947681b,0x156e9a47681b,0x15729a47681b,0x15ca9f47881b,0x15ce9f47881b,0x15d29fc7881b,0x15d6aa47e81d,0x15faadc8081d,0x15d6b5c8581f,0x15e2b648581f,0x15e6b648581f,0x15eab6c8581f,0x15fab948781f,0x15eebac89821,0x15f6bb489821,0x15fabc48a821,0x150289c9f827,0x156e9a4a6829,0x15b281cc082d,0x15b681cc082d,0x15ba81cc082d,0x15be824c082d,0x15ca82cc082d,0x15ce82cc082d,0x15d2834c082d,0x15d6844c182d,0x15e684cc182d,0x15ea854c182d,0x15fa874c382d,0x1556994cd831]
def clauses41 : Array Nat := #[0x156e9a4cd831,0x15d6b5cdc835,0x15f6b84dd835,0x15eebace1837,0x15f6bb4e1837,0x15fabc4e2837,0x154698cf0839,0x154a98cf0839,0x154e98cf0839,0x1556994f0839,0x156e9a4f0839,0x15729a4f0839,0x15be9ecf2839,0x15ca9f4f2839,0x15ce9f4f2839,0x1596a5cf883b,0x15d6aa4fa83b,0x15faadcfc83b,0x15d6b5d0383d,0x15e2b650383d,0x15e6b650383d,0x15eab6d0383d,0x15fab950583d,0x15eebad0883f,0x15f6bb50883f,0x15fabc50983f,0x15d6a0d14841,0x15d6b5d24845,0x15eab6d24845,0x15eeb7d25845,0x15faadd34847,0x15fab953e849]
def clauses42 : Array Nat := #[0x15d6b5d4f84b,0x15eebad6b84d,0x15fabc56c84d,0x15fabdd7584f,0x12f646c54851,0x130246c54851,0x130646c54851,0x130e46c54851,0x131246c54851,0x131646c54851,0x131a47454851,0x133e47c54851,0x135248454851,0x135648454851,0x136648c54851,0x137249454851,0x137a49454851,0x137e49454851,0x138249454851,0x138a49c54851,0x138e49c54851,0x139249c54851,0x139a4ac54851,0x13a24b454851,0x13e64d455851,0x140e4e455851,0x14164e455851,0x14264ec55851,0x144e4fc56851,0x14524fc56851,0x14564fc56851,0x14c653457851]
def clauses43 : Array Nat := #[0x14de53c57851,0x15b25ac5a851,0x15ba5ac5a851,0x13a65e45d853,0x13ca5ec5d853,0x13d65ec5d853,0x13da5ec5d853,0x13de5ec5d853,0x13fe5fc5d853,0x140e6045d853,0x14166045d853,0x141a6045d853,0x141e6045d853,0x142660c5d853,0x143a61c5d853,0x143e61c5d853,0x14426245d853,0x144e6345e853,0x146e63c5e853,0x149264c5e853,0x14c666c5f853,0x14de6745f853,0x14fa67c5f853,0x15466a460853,0x15ba6e462853,0x15be6ec62853,0x15d26fc62853,0x15d670c63853,0x15fa73465853,0x146a75467855,0x14a276467855,0x14c678468855]
def clauses44 : Array Nat := #[0x15467cc69855,0x154a7cc69855,0x154e7cc69855,0x15567d469855,0x155a7d469855,0x15627dc69855,0x156e7e469855,0x15727e469855,0x15767ec69855,0x15827fc6a855,0x158a8046a855,0x15b281c6b855,0x15b681c6b855,0x15ba81c6b855,0x15be8246b855,0x15ca82c6b855,0x15ce82c6b855,0x15d28346b855,0x15d68446c855,0x15ea8546c855,0x15fa8746e855,0x14fa89c70857,0x14fe89c70857,0x15128ac70857,0x151a8b470857,0x151e8b470857,0x154698c76859,0x154a98c76859,0x154e98c76859,0x155699476859,0x156299c76859,0x156e9a476859]
def clauses45 : Array Nat := #[0x15729a476859,0x15769ac76859,0x158a9c477859,0x15969cc77859,0x15be9ec78859,0x15ca9f478859,0x15ce9f478859,0x15d29fc78859,0x15faa347a859,0x1596a5c7c85b,0x15aea7c7d85b,0x15d6aa47e85b,0x15faadc8085b,0x15d6b5c8585f,0x15e2b648585f,0x15e6b648585f,0x15eab6c8585f,0x15fab948785f,0x15eebac89861,0x15fabc48a861,0x14fe67c8f865,0x14aa76c98867,0x15ca82c9c867,0x154698ca686b,0x154a98ca686b,0x156299ca686b,0x15d6a0ca986b,0x15d6b5cb5871,0x15b281cc0873,0x15b681cc0873,0x15ba81cc0873,0x15be824c0873]
def clauses46 : Array Nat := #[0x15ca82cc0873,0x15ce82cc0873,0x15d2834c0873,0x15d6844c1873,0x15fa874c3873,0x15468d4c7875,0x154a8d4c7875,0x154698ccd877,0x154a98ccd877,0x1556994cd877,0x156299ccd877,0x15d6a0cd0877,0x15d6b5cdc87b,0x15eebace187d,0x15fabc4e287d,0x154698cf0883,0x154a98cf0883,0x154e98cf0883,0x1556994f0883,0x156299cf0883,0x156e9a4f0883,0x15729a4f0883,0x158a9c4f1883,0x15969ccf1883,0x15a29d4f1883,0x15be9ecf2883,0x15ca9f4f2883,0x15ce9f4f2883,0x15d6a0cf3883,0x15e2a14f3883,0x15f2a24f4883,0x15faa34f5883]
def clauses47 : Array Nat := #[0x1596a5cf8885,0x15d6aa4fa885,0x15faadcfc885,0x15d6b5d03887,0x15e2b6503887,0x15e6b6503887,0x15eab6d03887,0x15fab9505887,0x15eebad08889,0x15fabc509889,0x15d6aa532895,0x15e2aad32895,0x15fab953e897,0x15d6b5d4f89d,0x15eebad6b8a1,0x15fabc56c8a1,0x15fabdd758a5,0x13a65e48d8a9,0x13ca5ec8d8a9,0x13d65ec8d8a9,0x13da5ec8d8a9,0x13de5ec8d8a9,0x13fe5fc8d8a9,0x140e6048d8a9,0x14166048d8a9,0x141a6048d8a9,0x141e6048d8a9,0x142660c8d8a9,0x142a60c8d8a9,0x142e60c8d8a9,0x143a61c8d8a9,0x143e61c8d8a9]
def clauses48 : Array Nat := #[0x14426248d8a9,0x144e6348e8a9,0x14526348e8a9,0x145a6348e8a9,0x145e6348e8a9,0x146a63c8e8a9,0x146e63c8e8a9,0x147663c8e8a9,0x14826448e8a9,0x14a264c8e8a9,0x14ae6548e8a9,0x14b265c8e8a9,0x14c666c8f8a9,0x14d266c8f8a9,0x14fa67c8f8a9,0x150267c8f8a9,0x150a6848f8a9,0x151268c8f8a9,0x151a6948f8a9,0x151e6948f8a9,0x153a69c908a9,0x15466a4908a9,0x154a6a4908a9,0x15566ac908a9,0x15626b4908a9,0x158a6cc918a9,0x15b26e4928a9,0x15b66e4928a9,0x15ba6e4928a9,0x15be6ec928a9,0x15c26ec928a9,0x15ca6f4928a9]
def clauses49 : Array Nat := #[0x15d670c938a9,0x15fa734958a9,0x146a754988ab,0x1476754988ab,0x14a2764988ab,0x14aa76c988ab,0x14c6784998ab,0x14fe794998ab,0x151a7ac998ab,0x15467cc9a8ab,0x154a7cc9a8ab,0x154e7cc9a8ab,0x15567d49a8ab,0x156e7e49a8ab,0x15727e49a8ab,0x15b281c9c8ab,0x15ba81c9c8ab,0x15be8249c8ab,0x15ca82c9c8ab,0x15d68449d8ab,0x15fa8749e8ab,0x14fa89c9f8ad,0x14fe89c9f8ad,0x150289c9f8ad,0x15468d4a08ad,0x154e8d4a08ad,0x158a904a18ad,0x159690ca18ad,0x15b2924a28ad,0x15ba924a28ad,0x15d694ca38ad,0x154698ca68af]
def clauses50 : Array Nat := #[0x154a98ca68af,0x154e98ca68af,0x1556994a68af,0x155a994a68af,0x156299ca68af,0x156699ca68af,0x156e9a4a68af,0x15ca9f4a88af,0x15faa34ab8af,0x1596a5cac8b1,0x15d6aa4ae8b1,0x15faadcb08b1,0x15d6b0cb28b3,0x15d6b5cb58b5,0x15b281cc08bb,0x15b681cc08bb,0x15ba81cc08bb,0x15ca82cc08bb,0x15ce82cc08bb,0x15d2834c08bb,0x15d6844c18bb,0x15ea854c18bb,0x15ee864c28bb,0x15fa874c38bb,0x15468d4c78bd,0x154e8d4c78bd,0x15568dcc78bd,0x159690cc88bd,0x15b2924c98bd,0x15ba924c98bd,0x15d694cca8bd,0x154698ccd8bf]
def clauses51 : Array Nat := #[0x154a98ccd8bf,0x154e98ccd8bf,0x1556994cd8bf,0x155a994cd8bf,0x156299ccd8bf,0x156e9a4cd8bf,0x15729a4cd8bf,0x15be9eccf8bf,0x1596a5cd38c1,0x15faadcd78c1,0x15beafcd88c3,0x15d6b5cdc8c5,0x15eab6cdc8c5,0x15eeb7cdd8c5,0x15fab94de8c5,0x15eebace18c7,0x15fabc4e28c7,0x15828fceb8cf,0x159690ceb8cf,0x154698cf08d1,0x154a98cf08d1,0x154e98cf08d1,0x1556994f08d1,0x155a994f08d1,0x156299cf08d1,0x156699cf08d1,0x156e9a4f08d1,0x15729a4f08d1,0x15769acf08d1,0x158a9c4f18d1,0x15be9ecf28d1,0x15ca9f4f28d1]
def clauses52 : Array Nat := #[0x15ce9f4f28d1,0x15d29fcf28d1,0x15d6a0cf38d1,0x15e2a14f38d1,0x1596a5cf88d3,0x15d6aa4fa8d3,0x15faadcfc8d3,0x15d6b5d038d7,0x15e2b65038d7,0x15e6b65038d7,0x15eab6d038d7,0x15eeb7d048d7,0x15fab95058d7,0x15eebad088d9,0x15f6bb5088d9,0x15fabc5098d9,0x15fabdd0c8db,0x15d6b0d208e5,0x15caa8d318ed,0x15cea8d318ed,0x15d2a95318ed,0x15d6aa5328ed,0x15e2aad328ed,0x15eeac5338ed,0x15faadd348ed,0x15d6b0d388ef,0x15fab953e8f1,0x15d6b0d4a8f9,0x15d6b5d4f8fb,0x15eebad548fd,0x15fabc5558fd,0x15eebad6b90b]
def clauses53 : Array Nat := #[0x15f2bad6b90b,0x15f6bb56b90b,0x15fabc56c90b,0x15fabdd75913,0x15b281cc091b,0x15ca82cc091b,0x15fa874c391b,0x154698ccd91f,0x15fab9505939,0x15eab6d24945,0x15d6b0d4a959,0x15d6b5d4f95b,0x15d6b5d03981,0x15e2b6503981,0x15e6b6503981,0x15eab6d03981,0x15eeb7d04981,0x15fab9505981,0x15eebad08983,0x15fabc509983,0x15fabdd0c985,0x15d6b0d20991,0x15eeb2d21991,0x15caa8d3199b,0x15d6b0d3899d,0x15eeb2d3999d,0x15d6b0d4a9a7,0x15eeb2d4b9a7,0x15d6b5d4f9a9,0x15eebad6b9b9,0x15f6bb56b9b9,0x15fabc56c9b9]
def clauses54 : Array Nat := #[0x15fabdd759c3,0x15d2a951a9d5,0x15d6b5d249d9,0x15e2b65249d9,0x15eebad299db,0x15fabc52a9db,0x15bea85319e1,0x15caa8d319e1,0x15cea8d319e1,0x15d2a95319e1,0x15d6aa5329e1,0x15e2aad329e1,0x15eeac5339e1,0x15f6acd339e1,0x15faadd349e1,0x15beafd379e3,0x15cab05379e3,0x15d6b0d389e3,0x15f6b853d9e5,0x15fab953e9e5,0x15eebad419e7,0x15fabc5429e7,0x15d6b0d4a9f1,0x15eeb2d4b9f1,0x15fab454c9f1,0x15d6b5d4f9f3,0x15eebad549f5,0x15fabc5559f5,0x15fabdd589f7,0x15eebad6ba07,0x15f2bad6ba07,0x15f6bb56ba07]
def clauses55 : Array Nat := #[0x15fabc56ca07,0x15fabdd6fa09,0x15fabdd75a11,0x15eebad6ba49,0x15fabc56ca49,0x15fab9551a63,0x15eebad54a65,0x15f6bb554a65,0x15fabc555a65,0x15d6b5d5ea93,0x15eebad61a95,0x15f6bb561a95,0x15fabdd65a97,0x15eebad6ba9f,0x15f2bad6ba9f,0x15fabc56ca9f,0x15fabdd75aa9,0x15fabdd75ad7,0x5a83ae,0x6062fe,0x57f806,0x57f816,0x57f82c,0x2ebc2a000,0x2d448d823,0x181a2ac28801,0x181a46c32803,0x181a46c54813,0x5a93b0,0x2d4c34803,0x2ec467016,0x5aa3b2]
def clauses56 : Array Nat := #[0x607300,0x58080a,0x58081a,0x580830,0x580838,0x2ecc2c000,0x2d542c801,0x2ecc35002,0x2d5435803,0x2ecc3b004,0x2d543b805,0x2ecc41006,0x2d5446809,0x2ecc57012,0x2d5457813,0x2ecc5f014,0x2d545f815,0x2ecc68016,0x2d5470819,0x2ecc8f022,0x2d548f823,0x2ecc99024,0x2d5499825,0x2d549f827,0x2eccbd02c,0x2d54bd82d,0x2d54c682f,0x181e2bc28801,0x181e2fc29801,0x181e3842b801,0x181e47c32803,0x181e4cc33803]
def clauses57 : Array Nat := #[0x181e4fc34803,0x181e5ec39805,0x181e4fc56813,0x181e5ec8d823,0x181e6348e823,0x5ab3b4,0x608302,0x58181c,0x58183a,0x581846,0x2d5c2d801,0x2ed4be02c,0x182230429801,0x182234c2a801,0x18223b42c801,0x18224d433803,0x182248454813,0x182266c8f823,0x5ac3b6,0x2d642e801,0x2d6437803,0x2d6459813,0x2edc6a016,0x2edc7701a,0x2edc7c01c,0x2d64a1827,0x2edcc802e,0x2edcce030,0x2edcf1038,0x2edcf803a,0x5ad3b8,0x609304]
def clauses58 : Array Nat := #[0x58280e,0x58281e,0x582834,0x58283c,0x582848,0x58284a,0x2ee42f000,0x2ee438002,0x2ee443006,0x2ee44e00c,0x2ee45a012,0x2ee462014,0x2d6c62815,0x2ee46b016,0x2d6c6b817,0x2d6c7881b,0x2ee492022,0x2d6c92823,0x2ee4c002c,0x2d6cc082d,0x2d6d13841,0x2d6d1f843,0x18262d428801,0x182631429801,0x182635c2a801,0x18263c42c801,0x18263ec2d801,0x18264142e801,0x182649432803,0x18264e433803,0x182654435803,0x182656c36803]
def clauses59 : Array Nat := #[0x182660439805,0x18266a43c805,0x182679441807,0x18267cc42807,0x182649454813,0x18264e455813,0x18266045d815,0x18266a460815,0x182679468817,0x18267cc69817,0x18267fc6a817,0x182698c7681b,0x18269bc7781b,0x18266048d823,0x182667c8f823,0x18267cc9a825,0x182689c9f827,0x18268d4a0827,0x182698ca6829,0x182698ccd831,0x182698cf0839,0x18269bcf1839,0x60a306,0x583810,0x583820,0x583836,0x58383e,0x58384c,0x182a2dc28801,0x182a31c29801,0x182a3642a801,0x182a3cc2c801]
def clauses60 : Array Nat := #[0x182a3f42d801,0x182a49c32803,0x182a4ec33803,0x182a60c39805,0x182a81c43807,0x182a49c54813,0x182a4ec55813,0x182a60c5d815,0x182a6845f815,0x182a6e462815,0x182a7d469817,0x182a81c6b817,0x182a9947681b,0x182a81cc082d,0x182a994f0839,0x60b308,0x58484e,0x182e32429801,0x182e36c2a801,0x182e4342f801,0x182e8246b817,0x182e824c082d,0x5ae3ba,0x60c30a,0x585858,0x58586a,0x585876,0x585882,0x2d7457851,0x2eec5f052,0x2eec68054,0x2d7470857]
def clauses61 : Array Nat := #[0x2d748f865,0x2eec99066,0x2d749f869,0x2eecbd072,0x2d74c6875,0x183247c54851,0x18324fc56851,0x18325ec5d853,0x18326345e853,0x183274c67855,0x18325ec8d865,0x18326348e865,0x183274cbc873,0x5af3bc,0x60d30c,0x586884,0x2d7c58851,0x2d7c71857,0x2d7c76859,0x2ef4be072,0x183648454851,0x5b03be,0x60e30e,0x58789a,0x2d8459851,0x2d846a855,0x2d8472857,0x2efc77058,0x2efc7c05a,0x2d8491865,0x2d84a1869,0x2efcac06c]
def clauses62 : Array Nat := #[0x2d84c8875,0x2efcce076,0x2efcd3078,0x2efcf1082,0x2efcf8084,0x2efd30094,0x183a48c54851,0x183a50c56851,0x5b13c0,0x60f310,0x58885e,0x58887a,0x588886,0x588896,0x58889c,0x2f045a050,0x2f0462052,0x2d8c62853,0x2f046b054,0x2d8c73857,0x2d8c78859,0x2f047d05a,0x2f0492064,0x2d8c92865,0x2f049c066,0x2d8ca2869,0x2d8ca886b,0x2d8cad86d,0x2f04c0072,0x2f04f9084,0x2d8d1388d,0x2d8d1a88f]
def clauses63 : Array Nat := #[0x2d8d1f891,0x2f0531094,0x2d8d31895,0x183e49454851,0x183e4e455851,0x183e51456851,0x183e54457851,0x183e56c58851,0x183e6045d853,0x183e64c5e853,0x183e67c5f853,0x183e6a460853,0x183e6c461853,0x183e79468855,0x183e7fc6a855,0x183e89c70857,0x183e8d471857,0x183e98c76859,0x183e9bc77859,0x183e6048d865,0x183e67c8f865,0x183e6a490865,0x183e6c491865,0x183e7cc9a867,0x183e89c9f869,0x183e8d4a0869,0x183e8fca1869,0x183e98ca686b,0x183e9bca786b,0x183e8d4c7875,0x183e98ccd877,0x183e9bcce877]
def clauses64 : Array Nat := #[0x183e98cf0883,0x183e9bcf1883,0x5b23c2,0x610312,0x589860,0x58987c,0x589888,0x5898a0,0x2f0c63052,0x2f0c6c054,0x2d9474857,0x2f0c79058,0x2f0c7e05a,0x2d947e85b,0x2d948385d,0x2f0c8505e,0x2f0c93064,0x2d9493865,0x2f0c9d066,0x2d949d867,0x2d94a3869,0x2f0cae06c,0x2f0cb5070,0x2d94ca875,0x2f0cd0076,0x2d94d0877,0x2f0cd5078,0x2f0cdc07a,0x2f0cf3082,0x2f0cfa084,0x2f0d03086,0x2d951488d]
def clauses65 : Array Nat := #[0x2d951b88f,0x2d9520891,0x2f0d32094,0x184249c54851,0x18424ec55851,0x184259459851,0x18425ac5a851,0x184260c5d853,0x18426cc61853,0x18427d469855,0x18428046a855,0x184281c6b855,0x18428dc71857,0x184299476859,0x18429c477859,0x184260c8d865,0x18426cc91865,0x18426e492865,0x184281c9c867,0x18428dca0869,0x1842904a1869,0x1842994a686b,0x184281cc0873,0x18428dcc7875,0x1842994cd877,0x1842994f0883,0x18429c4f1883,0x611314,0x58a8a4,0x18464a454851,0x18468246b855,0x184699c76859]
def clauses66 : Array Nat := #[0x184699ca686b,0x1846824c0873,0x184699ccd877,0x612316,0x58b862,0x58b87e,0x58b88a,0x58b898,0x58b89e,0x58b8a2,0x58b8a6,0x184a82c6b855,0x184a84c6c855,0x184a8b470857,0x184a8ec71857,0x184a9a476859,0x184a9f478859,0x184aa1479859,0x184aaac7e85b,0x184ab648585f,0x184a61c8d865,0x184a6f492865,0x184a71493865,0x184a84c9d867,0x184a9a4a686b,0x184aa14a986b,0x184ab64b5871,0x184a84cc1873,0x184a864c2873,0x184a954ca875,0x184a9a4cd877,0x184a954ed881]
def clauses67 : Array Nat := #[0x184aa14f3883,0x184aa8d1a88f,0x5b33c4,0x613318,0x58c8d0,0x2d9c9f8ad,0x2f14bd0ba,0x184e6348e8a9,0x5b43c6,0x61431a,0x58d8d2,0x58d8ec,0x2da4a08ad,0x2da4a68af,0x2f1cbe0ba,0x185263c8e8a9,0x185266c8f8a9,0x1852754988ab,0x5b53c8,0x61531c,0x58e8d4,0x58e8ee,0x58e8f8,0x2dac918a9,0x2daca18ad,0x2dacc88bd,0x2f24ce0be,0x2dacce8bf,0x2f24d30c0,0x2f24eb0ce,0x2daceb8cf,0x2f24f10d0]
def clauses68 : Array Nat := #[0x2f24f80d2,0x2f25300ec,0x18566448e8a9,0x5b63ca,0x61631e,0x58f8c4,0x58f8d6,0x58f8f0,0x58f8fa,0x2db4928a9,0x2f2c9c0aa,0x2db4a28ad,0x2db4a88af,0x2db4ad8b1,0x2db4b18b3,0x2f2cc00ba,0x2db4c98bd,0x2db4cf8bf,0x2db4d88c3,0x2db4ec8cf,0x2f2cf90d2,0x2db5138e1,0x2db51a8e3,0x2db51f8e5,0x2f2d310ec,0x2db5318ed,0x2db5378ef,0x185a6048d8a9,0x185a64c8e8a9,0x185a67c8f8a9,0x185a6a4908a9,0x185a6c4918a9]
def clauses69 : Array Nat := #[0x185a764988ab,0x185a794998ab,0x185a7fc9b8ab,0x185a89c9f8ad,0x185a8d4a08ad,0x185a8fca18ad,0x185a98ca68af,0x185a9bca78af,0x185a89cc68bd,0x185a8d4c78bd,0x185a8fcc88bd,0x185a98ccd8bf,0x185a8d4ea8cf,0x185a8fceb8cf,0x185a9bcf18d1,0x5b73cc,0x617320,0x5908c6,0x5908d8,0x5908f2,0x5908fc,0x59090a,0x2dbc938a9,0x2f349d0aa,0x2dbca38ad,0x2dbca98af,0x2dbcae8b1,0x2dbcb28b3,0x2f34b50b4,0x2f34c10ba,0x2dbcca8bd,0x2f34d00be]
def clauses70 : Array Nat := #[0x2f34d50c0,0x2dbcd58c1,0x2dbcd98c3,0x2f34dc0c4,0x2dbced8cf,0x2f34f30d0,0x2f34fa0d2,0x2dbcfa8d3,0x2f35000d4,0x2dbd008d5,0x2f35030d6,0x2dbd148e1,0x2dbd1b8e3,0x2dbd208e5,0x2f35320ec,0x2dbd328ed,0x2f35380ee,0x2dbd388ef,0x2f353c0f0,0x2dbd4a8f9,0x185e60c8d8a9,0x185e6548e8a9,0x185e6848f8a9,0x185e6ac908a9,0x185e6cc918a9,0x185e6e4928a9,0x185e7d49a8ab,0x185e8049b8ab,0x185e81c9c8ab,0x185e8a49f8ad,0x185e8dca08ad,0x185e904a18ad]
def clauses71 : Array Nat := #[0x185e994a68af,0x185e804bf8bb,0x185e8dcc78bd,0x185e904c88bd,0x185e994cd8bf,0x185e9c4ce8bf,0x185e904eb8cf,0x185e994f08d1,0x185e9c4f18d1,0x5b83ce,0x618322,0x59190c,0x591912,0x2dc4b38b3,0x2f3cb80b6,0x2dc4b88b7,0x2f3cc20ba,0x2dc4cb8bd,0x2f3cd10be,0x2dc4d68c1,0x2dc4da8c3,0x2f3ce10c6,0x2f3cf40d0,0x2f3cfb0d2,0x2dc4fb8d3,0x2f3d010d4,0x2dc5018d5,0x2f3d040d6,0x2f3d080d8,0x2f3d1c0e2,0x2dc51c8e3,0x2f3d210e4]
def clauses72 : Array Nat := #[0x2dc5218e5,0x2dc5258e7,0x2f3d330ec,0x2dc5338ed,0x2f3d390ee,0x2dc5398ef,0x2f3d3d0f0,0x2dc53d8f1,0x2f3d410f2,0x2f3d540fc,0x2f3d6b10a,0x18626148d8a9,0x18626b4908a9,0x18626d4918a9,0x18626ec928a9,0x18628249c8ab,0x18628ac9f8ad,0x186299ca68af,0x1862824c08bb,0x18628acc68bd,0x18628e4c78bd,0x186290cc88bd,0x186299ccd8bf,0x186299cf08d1,0x18629ccf18d1,0x5b93d0,0x619324,0x5928ca,0x5928dc,0x5928f4,0x592900,0x59290e]
def clauses73 : Array Nat := #[0x592914,0x2dcc958a9,0x2dccb48b3,0x2dccb78b5,0x2f44b90b6,0x2dccb98b7,0x2dccba8b9,0x2f44cc0bc,0x2dcccc8bd,0x2f44d20be,0x2f44d70c0,0x2dccd78c1,0x2f44db0c2,0x2dccdb8c3,0x2f44de0c4,0x2dccde8c5,0x2dcce28c7,0x2f44e50c8,0x2f44ef0ce,0x2f44f50d0,0x2f44fc0d2,0x2dccfc8d3,0x2f45020d4,0x2f45050d6,0x2f45090d8,0x2f450c0da,0x2f451d0e2,0x2dcd1d8e3,0x2dcd228e5,0x2f45260e6,0x2dcd268e7,0x2dcd2a8e9]
def clauses74 : Array Nat := #[0x2dcd2c8eb,0x2f45340ec,0x2dcd348ed,0x2f453a0ee,0x2f453e0f0,0x2f45420f2,0x2f45510fa,0x2f45550fc,0x2f4562106,0x2dcd62907,0x2dcd65909,0x2f456c10a,0x2f456f10c,0x186661c8d8a9,0x18666948f8a9,0x18666bc908a9,0x18666dc918a9,0x18666f4928a9,0x1866714938a9,0x186672c948a9,0x186682c9c8ab,0x186684c9d8ab,0x18668b49f8ad,0x18668eca08ad,0x1866954a38ad,0x1866a14a98af,0x1866a24aa8af,0x1866a8cad8b1,0x1866b14b28b3,0x1866b2cb38b3,0x1866b64b58b5,0x1866bacb88b7]
def clauses75 : Array Nat := #[0x186682cc08bb,0x186684cc18bb,0x1866864c28bb,0x18668ecc78bd,0x1866934c98bd,0x1866954ca8bd,0x1866964cb8bd,0x18669a4cd8bf,0x1866a14d08bf,0x1866a8cd48c1,0x1866aacd58c1,0x1866b04d88c3,0x1866b64dc8c5,0x1866b7cdd8c5,0x1866bace18c7,0x1866954ed8cf,0x18669a4f08d1,0x18669d4f18d1,0x18669f4f28d1,0x1866a14f38d1,0x1866a8cf98d3,0x1866b15008d5,0x1866b7d048d7,0x1866bad088d9,0x1866a8d1a8e3,0x1866aad1b8e3,0x1866b051f8e5,0x1866b65248e7,0x1866a8d318ed,0x1866aad328ed,0x1866ac5338ed,0x1866b15388ef]
def clauses76 : Array Nat := #[0x1866b2d398ef,0x1866bad418f3,0x1866b2d4b8f9,0x1866bad548fd,0x1866b7d5f905,0x1866bad6b90b,0x61a326,0x5938cc,0x5938de,0x5938f6,0x593910,0x593916,0x593918,0x186a86cc28bb,0x186a874c38bb,0x186aa34d28bf,0x186aa94d48c1,0x186aaccd68c1,0x186aadcd78c1,0x186ab6cdc8c5,0x186ab84dd8c5,0x186ab94de8c5,0x186aa34f58d1,0x186ab6d038d7,0x186ab85048d7,0x186ab95058d7,0x186abb5088d9,0x186aab5328ed,0x186aacd338ed,0x186aadd348ed,0x186ab853d8f1,0x186ab953e8f1]
def clauses77 : Array Nat := #[0x186abb56b90b,0x5ba3d2,0x2dd4c891d,0x2f4cf1132,0x2f4cf8134,0x2f4d3014c,0x5bb3d4,0x2f54c011a,0x2f54f9134,0x2ddd1393f,0x2ddd1a941,0x2ddd1f943,0x2ddd3194d,0x2ddd3794f,0x2ddd49959,0x5bc3d6,0x61b328,0x59496a,0x2f5cc111a,0x2f5cca11c,0x2de4ca91d,0x2f5cd011e,0x2f5cd5120,0x2de4d5921,0x2de4d9923,0x2f5cdc124,0x2f5ced130,0x2de4ed931,0x2f5cf3132,0x2f5cfa134,0x2de4fa935,0x2de500937]
def clauses78 : Array Nat := #[0x2f5d03138,0x2de51b941,0x2de520943,0x2f5d3214c,0x2de53294d,0x2de53894f,0x2f5d3c150,0x2f5d4f15a,0x186e8dcc791d,0x186e904c891d,0x5bd3d8,0x2f64c211a,0x2f64d6120,0x2decda923,0x2f64dd124,0x2f64e1126,0x2f64fb134,0x2f6504138,0x2f650813a,0x2ded1c941,0x2ded21943,0x2ded29947,0x2f653314c,0x2ded3394d,0x2ded3994f,0x2f653d150,0x2f6541152,0x2ded4b959,0x2f656b16a,0x5be3da,0x61c32a,0x59592a]
def clauses79 : Array Nat := #[0x59593c,0x595960,0x2f6cc311a,0x2f6cd211e,0x2f6cd7120,0x2f6cde124,0x2f6ce2126,0x2df4e2927,0x2f6ce5128,0x2df4e5929,0x2f6cf5132,0x2f6cfc134,0x2f6d05138,0x2f6d0913a,0x2f6d1d140,0x2f6d22142,0x2df522943,0x2f6d26144,0x2df526945,0x2df52a947,0x2df52c949,0x2f6d3414c,0x2df53494d,0x2f6d3a14e,0x2df53a94f,0x2f6d3e150,0x2df542953,0x2df544955,0x2f6d5115a,0x2f6d5515c,0x2df560963,0x2df562965]
def clauses80 : Array Nat := #[0x1872b6503939,0x1872b7d04939,0x1872bad0893b,0x1872a8d1a941,0x1872b051f943,0x1872b1520943,0x1872b2d21943,0x1872bad29947,0x1872a8d3194d,0x1872aad3294d,0x1872ac53394d,0x1872b153894f,0x1872b154a959,0x1872bad61965,0x1872bad6b96b,0x61d32c,0x59692c,0x1876b6d03939,0x1876b9505939,0x1876ab53294d,0x1876acd3394d,0x1876add3494d,0x1876bdd75971,0x61e32e,0x59792e,0x597976,0x187aa44f6933,0x187ab7503939,0x187ab9d05939,0x187ab7524945,0x187abf578973,0x5bf3dc]
def clauses81 : Array Nat := #[0x2dfceb979,0x2f753019a,0x5c03de,0x2f7cf917c,0x2e051f991,0x2e053799d,0x5c13e0,0x2f84fa17c,0x2f8503180,0x2e0d1498d,0x2e0d1b98f,0x2e0d20991,0x2f853219a,0x2e0d3299b,0x2e0d3899d,0x2f853c19e,0x2e0d4a9a7,0x2f854f1a8,0x5c23e2,0x2f8cfb17c,0x2f8d04180,0x2f8d08182,0x2e151c98f,0x2e1521991,0x2e1529995,0x2f8d3319a,0x2e153399b,0x2e153999d,0x2f8d3d19e,0x2e153d99f,0x2f8d411a0,0x2e15419a1]
def clauses82 : Array Nat := #[0x2e154b9a7,0x2f8d501a8,0x2f8d541aa,0x2f8d5f1b0,0x2e155f9b1,0x2e15619b3,0x2f8d6b1b8,0x5c33e4,0x61f330,0x598986,0x5989a4,0x5989ae,0x5989bc,0x5989c4,0x2f94f517a,0x2f94fc17c,0x2f9505180,0x2f9509182,0x2f950c184,0x2f951d18e,0x2e1d1d98f,0x2e1d22991,0x2f9526192,0x2e1d2a995,0x2e1d2c997,0x2f953419a,0x2e1d3499b,0x2e1d3a99d,0x2f953e19e,0x2e1d3e99f,0x2f95421a0,0x2e1d429a1]
def clauses83 : Array Nat := #[0x2e1d449a3,0x2f95511a8,0x2f95551aa,0x2f95581ac,0x2e1d609b1,0x2e1d629b3,0x2e1d659b5,0x2f956f1ba,0x2e1d6f9bb,0x2e1d759c3,0x187eb7d04981,0x187ebad08983,0x187ea8d1a98f,0x187eaad1b98f,0x187eac51c98f,0x187eb051f991,0x187eb1520991,0x187eb2d21991,0x187eb6524993,0x187eb7d25993,0x187ebad29995,0x187ea8d3199b,0x187eaad3299b,0x187eac53399b,0x187eb153899d,0x187eb2d3999d,0x187eb7d3d99f,0x187ebad419a1,0x187eb2d4b9a7,0x187ebad549ab,0x187eb7d5f9b1,0x187ebad619b3]
def clauses84 : Array Nat := #[0x187ebad6b9b9,0x5c43e6,0x620332,0x599988,0x5999be,0x5999c6,0x5999cc,0x2f9cfd17c,0x2f9d0a182,0x2f9d0e186,0x2e2523991,0x2f9d27192,0x2e252f999,0x2e253b99d,0x2f9d3f19e,0x2f9d431a0,0x2f9d451a2,0x2e25459a3,0x2f9d461a4,0x2e25469a5,0x2e254d9a7,0x2f9d521a8,0x2f9d561aa,0x2e25569ab,0x2f9d591ac,0x2f9d5b1ae,0x2e25639b3,0x2e25669b5,0x2e25689b7,0x2f9d701ba,0x2e25709bb,0x2f9d721bc]
def clauses85 : Array Nat := #[0x2f9d761c2,0x2e25769c3,0x2f9d781c4,0x1882b8504981,0x1882b9505981,0x1882bb508983,0x1882a951a98f,0x1882add1d98f,0x1882b6d24993,0x1882b9526993,0x1882a953199b,0x1882ab53299b,0x1882acd3399b,0x1882add3499b,0x1882b453a99d,0x1882b953e99f,0x1882bc5429a1,0x1882bb5549ab,0x1882bc5629b3,0x1882bb56b9b9,0x1882bc56c9b9,0x1882bdd6f9bb,0x1882bdd759c3,0x621334,0x59a98a,0x59a9c0,0x59a9c8,0x59a9ce,0x59a9d0,0x1886b7503981,0x1886b7524993,0x1886a9d3199b]
def clauses86 : Array Nat := #[0x1886ae53499b,0x1886b9d3e99f,0x1886bf55b9af,0x1886bbd6b9b9,0x1886bcd6c9b9,0x1886bd56d9b9,0x1886bed709bb,0x1886bf5729bd,0x1886be5759c3,0x1886bed769c3,0x1886bf5789c5,0x1886bf57b9cb,0x5c53e8,0x2e2d1f9d7,0x2fa5311e0,0x5c63ea,0x2e351b9d5,0x2e35209d7,0x2fad321e0,0x2fad3c1e4,0x5c73ec,0x2e3d159d3,0x2e3d1c9d5,0x2e3d219d7,0x2e3d339e1,0x2e3d399e3,0x2fb53d1e4,0x2e3d4b9f1,0x2e3d549f5,0x2fb56b206,0x5c83ee,0x622336]
def clauses87 : Array Nat := #[0x59b9ea,0x59b9f8,0x59ba0a,0x59ba12,0x2e45229d7,0x2e452a9db,0x2e452c9dd,0x2fbd341e0,0x2e45349e1,0x2fbd3e1e4,0x2e45449e9,0x2e454c9f1,0x2e45559f5,0x2e45589f7,0x2e45609ff,0x2e4562a01,0x2e4565a03,0x2fbd6c206,0x2fbd6f208,0x2e4575a11,0x188aa8d1a9d5,0x188aac51c9d5,0x188ab051f9d7,0x188ab15209d7,0x188ab2d219d7,0x188ab7d259d9,0x188abad299db,0x188aaad329e1,0x188aac5339e1,0x188ab05379e3,0x188ab15389e3,0x188ab2d399e3]
def clauses88 : Array Nat := #[0x188abad419e7,0x188ab2d4b9f1,0x188ab7d509f3,0x188abad549f5,0x188ab7d5f9ff,0x188abad61a01,0x188abad6ba07,0x5c93f0,0x623338,0x59c9ec,0x59c9fa,0x59ca0c,0x59ca14,0x59ca1c,0x2e4d239d7,0x2e4d2f9df,0x2fc5351e0,0x2e4d359e1,0x2e4d3b9e3,0x2fc53f1e4,0x2e4d459e9,0x2fc5461ea,0x2e4d469eb,0x2e4d4d9f1,0x2e4d569f5,0x2e4d599f7,0x2e4d5b9f9,0x2e4d66a03,0x2e4d68a05,0x2fc56d206,0x2e4d6da07,0x2fc570208]
def clauses89 : Array Nat := #[0x2fc57220a,0x2fc576210,0x2e4d76a11,0x2fc578212,0x2fc57b218,0x188ea951a9d5,0x188eadd1d9d5,0x188eb35219d7,0x188eb95269d9,0x188ebc52a9db,0x188ebdd2c9dd,0x188ea95319e1,0x188eab5329e1,0x188eacd339e1,0x188eadd349e1,0x188eb35399e3,0x188eb453a9e3,0x188eb853d9e5,0x188ebc5429e7,0x188ebdd449e9,0x188eb354b9f1,0x188eb454c9f1,0x188eb95519f3,0x188ebb5549f5,0x188ebc5559f5,0x188ebdd589f7,0x188eb95609ff,0x188ebc562a01,0x188ebdd65a03,0x188ebb56ba07,0x188ebdd6fa09,0x188ebdd75a11]
def clauses90 : Array Nat := #[0x5ca3f2,0x62433a,0x59d9ee,0x59d9fc,0x59da0e,0x59da16,0x59da1e,0x59da20,0x2fcd481ec,0x2e554e9f1,0x2e55579f5,0x2e555c9f9,0x2e5573a0b,0x2fcd77210,0x2e5577a11,0x2fcd7c218,0x2fcd7d21a,0x2fcd7e21c,0x1892a9d1a9d5,0x1892ae51d9d5,0x1892b9d269d9,0x1892a9d319e1,0x1892abd329e1,0x1892ae5349e1,0x1892b8d3d9e5,0x1892b9d3e9e5,0x1892ba53f9e5,0x1892bcd429e7,0x1892bd5439e7,0x1892bed459e9,0x1892bf5469eb,0x1892b9d519f3]
def clauses91 : Array Nat := #[0x1892ba5529f3,0x1892bbd549f5,0x1892bd5569f5,0x1892be5589f7,0x1892bed599f7,0x1892bf55b9f9,0x1892bbd6ba07,0x1892bcd6ca07,0x1892bd56da07,0x1892bed70a09,0x1892bf572a0b,0x1892be575a11,0x1892bed76a11,0x1892bf578a13,0x1892bf57ba19,0x5cb3f4,0x2fd533222,0x2fd53d226,0x2fd550234,0x2e5d61a41,0x5cc3f6,0x62533c,0x59ea2c,0x2fdd34222,0x2fdd3e226,0x2fdd42228,0x2fdd51234,0x2fdd55236,0x2e6560a3f,0x2e6562a41,0x2e6565a43,0x2e6575a53]
def clauses92 : Array Nat := #[0x1896b7d5fa3f,0x1896bad61a41,0x5cd3f8,0x62633e,0x59fa2e,0x59fa4e,0x2fe535222,0x2fe53f226,0x2fe543228,0x2fe54522a,0x2fe54622c,0x2fe552234,0x2fe556236,0x2fe55b23a,0x2e6d63a41,0x2e6d66a43,0x2e6d68a45,0x2fe57224c,0x2e6d76a53,0x2e6d7ba59,0x189abc562a41,0x189abdd65a43,0x189abdd75a53,0x5ce3fa,0x627340,0x5a0a30,0x2fed40226,0x2fed4722c,0x2fed4822e,0x2fed53234,0x2fed57236,0x2fed5c23a]
def clauses93 : Array Nat := #[0x2e7567a43,0x2fed6e248,0x2fed7324c,0x2e757da5b,0x2e757ea5f,0x189ebf568a45,0x189ebf572a4d,0x189ebf578a55,0x5cf3fc,0x628342,0x5a1a68,0x5a1a7c,0x2e7d58a67,0x2e7d65a73,0x2ff56c278,0x18a2bad54a65,0x18a2b7d5fa6f,0x18a2bad61a71,0x5d03fe,0x629344,0x5a2a7e,0x5a2a8c,0x2e855ba69,0x2e8568a75,0x2ffd6d278,0x18a6bb554a65,0x18a6bdd65a73,0x18a6bdd75a83,0x62a346,0x5a3a6c,0x5a3a80,0x5a3a8e]
def clauses94 : Array Nat := #[0x18aabed59a67,0x18aabf55ba69,0x18aabed70a7b,0x18aabf572a7d,0x18aabf578a85,0x5d1400,0x62b348,0x5a4aa2,0x2e8d65a97,0x30056c29e,0x18aebad61a95,0x5d2402,0x62c34a,0x5a5aa4,0x5a5ab6,0x2e9563a95,0x2e9566a97,0x2e9568a99,0x300d6d29e,0x300d702a0,0x300d722a2,0x2e9576aa9,0x300d782aa,0x2e9578aab,0x2e957bab1,0x18b2b855fa93,0x18b2bb561a95,0x18b2bc562a95,0x18b2bdd65a97,0x18b2bb56ba9f,0x18b2bdd75aa9,0x5d3404]
def clauses95 : Array Nat := #[0x62d34c,0x5a6aa6,0x5a6ab8,0x5a6aba,0x2e9d64a95,0x2e9d67a97,0x2e9d69a99,0x2e9d6aa9b,0x30156e29e,0x2e9d6ea9f,0x3015712a0,0x3015732a2,0x3015742a4,0x3015772a8,0x2e9d77aa9,0x3015792aa,0x30157a2ac,0x2e9d7aaad,0x30157c2b0,0x2e9d7cab1,0x30157d2b2,0x2e9d7dab3,0x30157e2b6,0x2e9d7eab7,0x18b6bed66a97,0x18b6bf568a99,0x18b6bbd6ba9f,0x18b6bd56da9f,0x18b6bed70aa1,0x18b6be575aa9,0x18b6bed76aa9,0x18b6bf578aab]
def clauses96 : Array Nat := #[0x18b6bf57bab1,0x5d4406,0x301d722c0,0x2ea576ac3,0x5d5408,0x3025732c0,0x2ead7dacd,0x5d640a,0x62e34e,0x5a7adc,0x5a7ae6,0x5a7ae8,0x2eb577ad7,0x302d7e2e4,0x18babe575ad7,0x18babed76ad7,0x18babf57badf,0xa23,0xa61,0x8a8,0xaea,0x97d,0xa79,0xa92,0xa94,0xa96,0xa98,0xa9a,0xa9c,0xa25,0xa33,0x840]
def clauses97 : Array Nat := #[0x88c,0x8e0,0x93e,0x98c,0x9d2,0x292202adc,0x10b2a7ceb91d,0x10b298ceb9e15850ae1791d,0x42c9d553d1148eaa3,0x2164eaa9e4811156291d,0x2aa585acb4c675c8e9e1,0x14c8c2dbcacb236a78eb91d,0x441c034c67cd3e9e1,0xaab6165d9282cb2cc2ae01c053aa7654f243584fed4691d,0x220d4faa11a2b08f0a69,0xb0b53ea84ca1d6486345611e1,0x21654faa1584b85348ed,0x2a7d50a3c584b84c72b6,0x29902ca0353e8f08eac23c0b85782cb,0x53229f4787648e9d658511e24ae15e0bf4b18ec,0x14c816501a9f4787648e994584780b62f0,0x10b29888d94a56e75df79e0,0x554a50585125512b33246017ebe5,0x4092f06de6cd65b87,0x554a503b2b0a23c49544accc93e5,0x10b27591aafd002b946ba7d,0xa263c89549827c,0x2aa42ca5023a759614495444991aab338a9f57e801,0x5548594a0474ecac288f125512f05666cd3e964,0x14c81652829e23a758ecac22f6bc12a8ec,0x2aa42cac25443c559a7d,0x14c81652829e23a650eb1d95844d8f02f0]
def clauses98 : Array Nat := #[0x8594a0a788eaa7,0x14c8c2d2829e23a650eb2433b2b089b2f0,0xa646165d92829e23a90c559d53b2b097e40351b11d1d0ec,0x2aa42ca63486add7e0ed,0x14909918597e6f25d92822c406a788e9d6,0x29213230b2fcde4bb25045880d4f11d,0x299041a6356e90d789e1,0xa484c8c2cbf3792ec9408ea9e,0x10b263c5d97b4fa6511a801,0x55485931e759611b32f6bc1b7a7d5fa651fbaa2,0x10b2471612594a6b91732e10023c05ea4c,0x21648e193176b08bda2c4b29f57e9945c8b9970801,0x55485923864d4f1d65846ccbd80b5e0dbd7e994,0x2aa42c91b5851253eafd7caace01aa2,0xaa90b2470c9a9e3ac641612032f6bc1b7afd,0x55485931e2ed6117b0a111c05b6f1c89f57e3f77a300cca2a2,0x1552164c799353c2ed6117b0a111c05b6f1c89f57e28d7eef4601994,0x55485923864d4f1d6320b090197b23e2e57836f,0xa640b26088e19353c758c82c24067805caf0,0x2aa54f20388f124b32f7,0x1552a882f8ad5fa94d462ed,0x1552c2cf82c23c27955100615abf5b7a53,0x1552c2c8e1f023608d611e13caa880308115abc17eb6f,0x53230b238a78f11f023608d611e11022b5782fd,0x42c9f03c201934801,0x53230b238a78f11f048246c11ac23c220456af0,0x14c8c2c8e29e3ac08d611e1,0x5548593aa46d612b388f12405bf78070145ba7d5e0f942baa2,0x2aa42c9d553c2ec8dac24026ccbda025966d0ee00b7ef00dfcc0516f02d7836f,0x14c816531ac256606d3ebcd,0x55485934c98d6111b5445ed202f0,0x53205930498d610bb2f614224a42286bc5b7afd]
def clauses99 : Array Nat := #[0x2aa54f44789290901af7,0x10b298c5d97b588dbcda001,0x42ca633c2018f8001,0x554b0b6f24716111b544784f28065e0dbd7ea41,0x2aa585b79238b088daa23c2794030005e0dbc682fd,0x16f275c092c55ca9f00ba41,0x554b0b6f2471319d75848048daa23c27957836f,0x29904191c4c67cceb91b5447861780050af357ea41,0xa64106471319f33aeb090091b5447842fc2f000bc1e6afd,0x16f298ceb9e10250bc0027c58ab94f1241,0xa64616de48e2633e675d61201236a88f0af0,0x48e2633389a12c822,0x2aa44191a,0x53230b3b2b094f1e03ac475283d7,0xa484c8c2d6129e3c07588ea50,0x27b8c92fd38a1486b2e5,0x2aa42c8bb3aa7656129e2f67b91c1d623aa89079925fa9f4e2801,0x5548592367656129e2f67588ea515fabc13eb6f,0xa640b246cecac253c5eceb11d4a26517eaf0,0x42c9d553d1248eaa7,0x14c81648d9d9584a78bd9d623a944ca2fd,0x149099185ac253c780eb11d,0x29902cac253c5f8f005044c7592191c32606d783cd,0x53230b584a78f01d623864d7eaf0,0x1552c2d6117b32063c05af04fadbd59bf77ca39201aa2,0x53230b584a78f01d623864d7e2f0,0x42c8bb2f6790c811c260a89b7801,0xaa953c5fa23c4989a90cb32f7,0xa64616b094f1e03ac470c9afc,0x29213230b584a78f01d6,0x554859402644c791d,0x299185ac253c5ecd3242286bb57eaa3]
def clauses100 : Array Nat := #[0xa64616b094f17b34c609202fd,0x554b0b53c5ecd3242286bf172ab7588ae5b7801,0x1552c2d38a9e2f6698eda422870157e2e55889515cb6f,0x524264616b094f1e0,0x299185ac253c784eb11c,0x53230b584a78f09d6,0x14c8c2d612633e6784ebafd,0x14c8c2d612633e6784ebaf0,0x1106000ba9435a234077050,0x11062ad38ad74c67ccfa000024964baa68286b44680ee,0xa484c8c2d6129e,0xa640b2754ecac253e780f71d65fa474dd2e138a004290ec,0x12f07812aa68,0x14c81645d9d53b2b094f9e03dc7597e91d374b8476001,0x5320592f02ececac253e780f70504947597e91d,0x10b22ed3117b32064d34801,0x56129f892bf4d9964,0x42c978176a7cf019015abc0c9801,0x29213230b584780eb2fd,0x22ececc2d2f614223afc2eab2d1d429362309b191d,0x524264616b08f01d6,0x859584a7d509e089290170afd,0x10b25e05dac253ea84f00120a06e0a1ae156eaed72a55,0x859236b094faa13c06e0ebab757696572801,0xa484c8c2d611e0,0x42cc133ca01903001,0xb0b584a7d509e185e7592191d,0x220d6129f3c290578164,0x2c2d6129f542819708d05faa14b28b3,0x441ac253ea84f0ab6,0x51430b236b094faa1260786179d6,0x2c2d6129f542786179d75faa1459a41]
def clauses101 : Array Nat := #[0x585ac253ea84f0c2f3aebf542850,0x28a185ac253ea84f09b885e048ebafd,0x61699c2389653e022,0x149099185ac2,0x10b27c0bf2a34007cd34ae10023c17d854,0x2164bc0bb3e05f95197b88b125001f34d29f5709221786c576001,0x2164bc0bb3e05f95197b0a0af222c4940075d211f34d29f570b6b6de2f1b0aec,0x532059236b0cbda9e,0x1578988618ec,0x42c978176bd8f02d95787fcd929f23904d1f001,0x859236a8cf52d73fe9094faa12388f8000b71dae157ea69,0x10b246d619e053ea85c2afd,0xa640b246d619e0,0x48d87323800129854,0x29213230b,0x5322c253c790f5064304485c19d588e49400859,0x554ac22662aceaa381e27588e8037ee9f5722a2,0x53229e2f61cdd995c1da6408e995,0x9e42f02ad2aa7c,0x554ac2266190559d588a3c4eb11d3289f5722a2,0x5322c253c4ccfa1e40c85e0558af88b1242c1d623a6517eab6,0x5322c253c780321780b0758ca2fd,0x1552b094f1330c82aceac451e27588eafc58a9f601ab6,0x499864156754009d638a50887bf78068ea07aa2,0x5322c253c78032178002758ca2f0,0x9330c82aceac4d3acbf15123a81f07ca1253,0xaa93ab11d7e23a83e4a434a35,0x2aa56129e266190bc0ab15f11e24c4d0023c4eb2fc5cab111d27d,0xa64584a78f00642f0570009d6,0x53229e3e05ed008af2b000476a404846460191d,0x2a78999f41563b401aa3,0x2a78999f41563b401aa7]
def clauses102 : Array Nat := #[0x1556791008f1480b962dafd,0x13c07d0bc0ed0066555ba55,0x155298cf00ed3babf15c81b,0x14c8b094f1e00c85e0ae001,0xa64832b094f1e0,0x2aa60cac24c67842c91d,0x13ca2ec8e0015fa955728f0,0x13c24712a9ea,0x2aa5611e11764700085524cbf4c80ad5447ad3e05f866829b8a53,0x1552b08f09e51761648e0011d8dbd7e99015aa892aae5,0x2ac4f28bb31e004c80ad544b917d8f0,0x2aa5611e13ca2ec2c91c0023b1b7afd3202b551255,0x2aad319e117647000b6f5fa640a3254,0x45d98f00264151a35,0x158498cf085923864c00a595c8b98782345c294e238bd,0x5318bb002a8e07853,0x14c8b09319e11761648e0010a0bf551190,0x554ac24c67948d859238004612fd322954f5ae5,0xa645842ec2c8010a03b0c8aec,0xaa958498cf091b0b2470008c25fa64572a55,0x1556b09b5b6f5fa6452a0ad,0x158498c009b3184bf572a7c300dce1fac5,0x298c2c8c25970b534052,0xaab58498cf08bb0b2004612fd5ca901658f0,0x5322c24c67848d8592380057eaa2,0xac24c6785500bb0b2470c98016debf551990,0x9e5002155518c180af9d3faa4,0x5322c253c7848d85923864c00afd,0x91c6dea8a168bd,0x4f28015ca14e20a7d,0x2aa5319e117647000b6f5f8a88c80f0,0x14c898cf08bb0b247000850366bf151190]
def clauses103 : Array Nat := #[0x55119585a51cd7255,0xaa95ae98cf0afc36a65d21387,0xa64584b5d319e10b2004282fc54464478052,0x155278400b6f5f8645cca41,0xa64584b5d319e1176164008505f8a88c88f0,0xaa95847842c8011d8dbd7e0bc4f8b2d21052,0x2991612d74c67848d8592380057e2a2,0xa64584a78f091b0b2470c9801,0x1552b08f2afd54490d13164,0xaa95847957eaa233f10d59a7d,0x14c6bf4cd8be5caf0cf39a0,0xaa95568a20cac24c67848d8005faa88ce243284dbc2b8f0,0x554c195847948d859000bf5512436de15c78a7d,0x5322c24c67848d8005faa89219b30aadbc2f850,0x298c8e2fd0ae66c5f2f0104a1572b87,0xa63238bf4ce0574f8144c00ac33710c5f1aa5e020942ae5,0x29920cac253c46c2c8005faa88c836f,0x10b2bd9218ed50a2cd41425,0x5549f32361657ea43046341e68ed10ea1459ae5,0x1450b09510553ceacc6baec,0x532419584a788d859000bf551190,0x555ac25fa644edb6f15a5921fb6b,0x5322c24c646c2c8005faa88c89db6de3402f850,0x554ac25ae98cf091c000bf4c88513002b0cdc3f8869f0d9af050ab95b8a43,0x2b0931afd0a2600cdc3f366b94de2c5,0xaa9584b5d319e10b2470002fd322144c00ac3370fe21a7c366bc142ae5,0x532419584a788d859000bf55136f,0xa64832b094f11b0b20017eaa2,0x153c7857e85700efe51da34,0x1552b094f1e123663d7eaa34865082b964,0xc194c646d51851,0x14c90656129e236164002fd]
def clauses104 : Array Nat := #[0x13c27948d98f5f8a89209b30ae05c5b8ad766b9d5baf0,0xad73ca90cb300710e9f1fca26,0x15527857e24380a01c43aa4,0x2aa56ba635b67857e2e54869042b9642cd01403887,0x2aa56ba633c2bf1218b92cc3591320a,0xaa931ebf02b8b983f1051d235,0x554ad74c6784c7afc54490d229b30ae2e4b216656ebc60fc41,0x14c8b096ba635b67848d98f000bf15124348a904a11b30aadbc0b850,0x532419584a788d98f000bf151190486915209423660b42ab6f,0xa64832b094f11b0b200151190,0xaa9236b95033e1,0x554ac253c46c2c91c000bf1729916de34028087,0xa64584a788d8592380017e2e5322dbc68050,0xa630b2000cda591ca9a0ce41f,0x298c8dae50a22b05e14e4b29a0438eb,0xaa94e2b5d319f33c246c002fc3223b868180596964ba9434d09cddfa0a,0x298c288ac29c96534012,0x15529c56ba633e67848d8005f8b94c88ee1a01448f0ac17839534087,0xa64832b094f11b0b20015136f,0x14e2b5cf9859000b2cba99c28608c6844588e34d68850,0x14c90656129e236164002a2,0x524264584a788d859,0x9f31e2bf4008643e895433ae5414948d990f,0x1552b08f2a261a2a8959ae4,0x41802f,0x513844,0x429051,0x432053,0x42c057,0x435069,0x513892,0x45d8aa]
def clauses105 : Array Nat := #[0x48d8aa,0x48d8ba,0x45e8ac,0x48e8ac,0x45f8ae,0x48f8be,0x4608b0,0x4908c0,0x4618b2,0x4918b2,0x4928c4,0x4938c6,0x4958ca,0x4698ba,0x4698c0,0x45f0bd,0x4680cf,0x4768e2,0x5138e6,0x5138f0,0x5148f2,0x47c8ec,0x4798f0,0x47d0f9,0x47e0f9,0x48a113,0x49091a,0x49a920,0x48f11d,0x499131,0x4a7942,0x513944]
def clauses106 : Array Nat := #[0x513950,0x514946,0x4a1940,0x4ac942,0x4ac94c,0x4ad159,0x4b315f,0x4bd179,0x4c7979,0x4ea979,0x4cd97b,0x4f097b,0x4d317f,0x4f817f,0x4f81a7,0x4d4181,0x4fa1ab,0x4ce990,0x4cf992,0x513992,0x51399e,0x5149a0,0x5169a4,0x4c898e,0x4d3990,0x4ce99a,0x4d399a,0x4d399c,0x4d099e,0x4dc99e,0x4dc9a0,0x4d41a7]
def clauses107 : Array Nat := #[0x4d81a9,0x4d51a7,0x4e21c3,0x4f09d4,0x4f29d8,0x5139d8,0x5139e4,0x5169ea,0x5179ec,0x5189ee,0x4f89d6,0x4f89e0,0x4f91f1,0x4ff1f3,0x4fa1f1,0x5001f5,0x509211,0x50c213,0x51a227,0x531227,0x51b229,0x532229,0x53422d,0x538241,0x539243,0x53a245,0x514a26,0x524a26,0x524a28,0x51f235,0x520237,0x521239]
def clauses108 : Array Nat := #[0x52a253,0x52c253,0x52c255,0x538265,0x532a62,0x54fa63,0x54fa65,0x538a6e,0x55ea71,0x54127b,0x56b27b,0x56b283,0x54227d,0x56c27d,0x542283,0x544285,0x55ea9e,0x55faa0,0x561aa8,0x562aaa,0x5552a9,0x5582a9,0x5582ab,0x5622c3,0x5652c3,0x5652c5,0x56c2d7,0x56f2d7,0x578aec,0x57baec,0x57baf0,0x57caf2]
def clauses109 : Array Nat := #[0x439004,0x447008,0x44a00a,0x45d014,0x47601a,0x48d022,0x4a0026,0x4f802c,0x4f902c,0x4c702e,0x45d052,0x471056,0x476058,0x478058,0x48d064,0x4a0068,0x4a606a,0x4a806a,0x4f8072,0x4f9072,0x4fa072,0x4c7074,0x4cd076,0x4a00ac,0x4a60ae,0x4f80ba,0x4f90ba,0x4fb0ba,0x4c70bc,0x4cd0be,0x4cf0be,0x56b0f0]
def clauses110 : Array Nat := #[0x56c0f0,0x4f811a,0x4f911a,0x4fa11a,0x4fb11a,0x4fc11a,0x4c711c,0x4cd11e,0x4cf11e,0x4f0132,0x56b150,0x56c150,0x4ea178,0x4f017a,0x4f217a,0x54f1f2,0x5541f4,0x5551f4,0x5591f6,0x55b1f8,0x55c1f8,0x56b19e,0x56c19e,0x56b1e4,0x56c1e4,0x54f262,0x554264,0x555264,0x556264,0x557264,0x558266,0x559266]
def clauses111 : Array Nat := #[0x55a266,0x55b268,0x55c268,0x55d26a,0x55e26e,0x561270,0x563270,0x564270,0x565272,0x566272,0x567272,0x568274,0x569274,0x56a276,0x56b226,0x56c226,0x56d226,0x56e226,0x5762d6,0x5772d6,0x5782d8,0x57a2da,0x246c00851,0x247c00851,0x200492851,0x200493851,0x200495851,0x200496851,0x200497851,0x22b400851,0x200513857,0x200489861]
def clauses112 : Array Nat := #[0x29f404a27,0x2b5c5080f,0x2bdc088a5,0x246c0997b,0x246c09981,0x246c09987,0x48e813,0x204ce692b,0x204ce792b,0x205d088d9,0x2aa47e81d,0x2b5c8581f,0x2bdc10913,0x209d13a81,0x20b4c1a11,0x2b5cdc835,0x2bdce1837,0x2b2cf883b,0x2aa4fa83b,0x2b5d0383d,0x2bdd0883f,0x541a29,0x211524ad7,0x2a7d6b84b,0x2b5d7b84d,0x2bf427af7,0x246cbd851,0x246cc0851,0x246cc1851,0x246cc3851,0x246cc4851,0x246cc5851]
def clauses113 : Array Nat := #[0x267c2891f,0x2144d5921,0x2144d9923,0x2144dc925,0x2144929bd,0x2144929bf,0x2144929c1,0x2144e2927,0x2144e3927,0x2144e4927,0x2144e692b,0x2144e892d,0x289c288ad,0x28a456851,0x2145158ad,0x22ecbc853,0x289c5e853,0x214ce18c7,0x2155088d9,0x2a242ba2b,0x215d16a8d,0x215d47a2d,0x2aa47e85b,0x2b5c8585f,0x2bdc89861,0x21ccc1a11,0x21dd419a1,0x2b5cdc87b,0x2bdce187d,0x2b2c429f1,0x2b5d03887,0x2bdd08889]
def clauses114 : Array Nat := #[0x225532aa9,0x2a7d6b89d,0x2b5d7b8a1,0x2bf452af7,0x4bc91b,0x246cf297b,0x246cf597b,0x246cf697b,0x246cf797b,0x27fc8d97f,0x246d03981,0x246d05981,0x246d06981,0x246d07981,0x246cc1a13,0x246cc1a15,0x246d0b983,0x246d0e987,0x246d0f987,0x246d10989,0x51391d,0x51491d,0x51691d,0x51791d,0x2474c7a35,0x263d1b91d,0x2474c7a3b,0x247520991,0x24752c997,0x298c8f99b,0x29a48f99b,0x247d3e99f]
def clauses115 : Array Nat := #[0x247ccfa81,0x247d429a1,0x247d449a3,0x247d469a5,0x247d479a5,0x4d3921,0x2a8c909a9,0x26a552921,0x2aac909ab,0x2ac4909ad,0x2b64dc925,0x2b6cdc925,0x2b74dc925,0x2b7cdd925,0x2b84dd925,0x2495729bd,0x4e1927,0x2bf4959cd,0x22ad0893b,0x29f456a27,0x22b513a7f,0x22b513a81,0x22b529947,0x22c565959,0x2aa45895d,0x2b0c59965,0x2b5c5a96b,0x22ecc1a11,0x2b2c609a7,0x2b5c629b9,0x2bdc639c3,0x2344f3a83]
def clauses116 : Array Nat := #[0x234d659f1,0x2aa4699f5,0x2b5c6ba07,0x236508af7,0x2b0d208e5,0x23b532aa9,0x2b0d388ef,0x5618f9,0x2a7d6b8fb,0x2aa47eaf7,0x2b5c85af7,0x2b5c85af9,0x2bf489af7,0x561959,0x2a7d6b95b,0x2b5d03981,0x260d7ba11,0x2b0cc8a41,0x2b0d3899d,0x5619a7,0x2bdd659a7,0x2a7d6b9a9,0x2b5d7b9b9,0x270d7eaf7,0x276524ad7,0x276d29af7,0x278532aa9,0x2b0d389e3,0x279d7ba83,0x5619f1,0x2b2d7b9f1,0x2bf4f8ad1]
def clauses117 : Array Nat := #[0x2b5d4f9f3,0x2aa4faaf7,0x2b5d7ba07,0x2b5d7ca07,0x28457eaf7,0x29257bad7,0x2aa532af7,0x56babd,0x57bac3,0x2b0d76afb,0x2b2d7eaf7,0x2a7d6baf7,0x2aa57eaf7,0x2b5d7eaf7,0x246c09c0d,0x5aa809,0x5aa819,0x5aa827,0x5aa82f,0x200607857,0x21a607803,0x303c56813,0x5da82c,0x204e08921,0x5ada27,0x204e09925,0x209d13c13,0x204e0a927,0x5ae857,0x5ae869,0x5ae875,0x30648f851]
def clauses118 : Array Nat := #[0x306456851,0x30645e853,0x306467855,0x30648e865,0x306439979,0x5de872,0x214490c1b,0x5df894,0x5b1a27,0x21460f925,0x307c2ba27,0x307c34a27,0x5b2a29,0x214610927,0x214611929,0x215e12a2d,0x5b38ad,0x61391d,0x5e38ba,0x2474c7c29,0x30a48f99b,0x5b5923,0x5e48ec,0x2474c8c2b,0x5b6925,0x5b6a27,0x246e16981,0x247616993,0x247e1699f,0x26a616921,0x30b4d8923,0x22b513c2d]
def clauses119 : Array Nat := #[0x289c5ec2d,0x5b7927,0x5b7a29,0x5e68f0,0x5b78f9,0x246e17983,0x247617995,0x247e179a1,0x30bc909ab,0x26ce17923,0x30bcdc925,0x22b514c2f,0x246e18985,0x30c4909ad,0x30c4919b5,0x30c4dd925,0x22b618a2b,0x22f618a2b,0x5b992b,0x246e19987,0x247e199a5,0x2484d7c33,0x30cc919b7,0x2494dec33,0x249ce2c33,0x30cce5929,0x22de19971,0x231ce1c33,0x30cd088d9,0x30cd418f3,0x30cd658f9,0x2aa47ec33]
def clauses120 : Array Nat := #[0x2b5c85c33,0x5e994c,0x5bba27,0x5bb959,0x5eb950,0x5bd959,0x30e50893b,0x30e529947,0x30e562959,0x2b0e1c965,0x2b5e1c96b,0x30ed7b971,0x5ef9f2,0x5f09f4,0x5c1a29,0x5f099e,0x5c19a7,0x5f19f6,0x5c29a7,0x5f29f8,0x5c39c3,0x30fcc1a11,0x30fccaa53,0x30fd419a1,0x2b2e1f9a7,0x2aa61f9ab,0x2b0e1f9b3,0x2b5e1f9b9,0x5f39fa,0x5c49a7,0x3104e1af7,0x310ce1af9]
def clauses121 : Array Nat := #[0x5f59e4,0x5c7a2b,0x5c79f1,0x5c89f1,0x294cedc45,0x3114f3a83,0x2b2e229f1,0x2aa6229f5,0x2b0e22a01,0x2b5e22a07,0x5c99f1,0x2b36239f1,0x2b44f8c47,0x2bde23a11,0x5ca9f1,0x31257ca11,0x5faa66,0x5fba68,0x5cca53,0x2b0d20c4b,0x5fca6a,0x294e26af7,0x5fead8,0x314532aa9,0x2b0d38c51,0x5ffada,0x2bde29a83,0x5d1acb,0x62bac3,0x5d2ac7,0x5d2acd,0x5d2ad1]
def clauses122 : Array Nat := #[0x2b862cabf,0x2b0d76c59,0x2b2d7bc59,0x2aa62caf7,0x5d3ac9,0x5d3acf,0x5d3ad3,0x5d3ad5,0x316d66afb,0x2bf62dad1,0x2b5e2eaf9,0x4f98f15fa0048e8643e8bc172a0a4a46cc87867,0x13e64c878afd002474320773e8bc172a0a4a4640d990f,0x5611f35b24c878afd0024743207702c7d1782e5414e64ed990,0x2aa555c19584b5d319f35b2784990f11cebf40091d,0x278400ae54f834434bf7,0x298cf99e1236bf5728651a27d1782850d2655d9c1f,0x97a0b03445eaf050a1a4cac33,0x14c898cf99e12361617e801238b94c80d1,0x1552b08f08bb5fa0048e2a25ca640568ce4149a46ba53,0x9f30b0004c80651a07d0ca91f,0x2aa5611f33c246c2c2fd002471512e532034105269,0x155698cf08bb5fa0048e19015a828cab6f,0x5322c24c67ccf091b0b0bf40091c544b94c820a,0x555a633c22ed7e801238b94c80ad82665474b6f,0x5322c24c67cd6c9e12361617e801238a8972990,0x2b088da0a58a6c60f865,0x5388584a450c56b6f,0xa714c67842c0015cab14f13bf,0x5611e1236bf5728d1414b15b0865,0x2b090081658a00c59c33,0xac24c6785052c53c419c01c13]
def clauses123 : Array Nat := #[0xa6458498cf091b4021617e801238b94c88d1,0x554ac23e62ec2c2fd002b946820a33890976ac5,0x468445338b2c32854,0x5318bb0b000553853,0x2b08f98011a1114fa19c596d8461865,0x14c8b094f11b0b0bf40091c5ca6446820a,0x45dafd002b9609a521d2bc05f146,0x299138a9e1761597e8010a0b94c8c2d8270fe08a41,0x22ed7e8015cb04de8853,0xa710b00046821f58a47c91865,0xac24c62ec2c2fd0021408e2e54f83410ea1f85b04e1cac5,0x29916129e3c246c2c2fd002471512e5,0x2aa5612633c246c00aa25c8194a10d1,0xab13e67848d801238a89722835f66406820a,0xab1236004c7aa246abecc806528434105852,0x554ac24c67ccf091b0b0bf40091c544b9141990,0x2ab56b91b0a08d541afb48282609c2d2402f832852,0x5548bb002140d4aec48265490053,0x5322c253c7848d8585fa0048e2a2,0x24705eae11ad125ceafb,0x1552b09319f33c2a805d85800247151990,0x5322c25ae98cf99e1002a8e2e8dd0a46443299a,0x2991612d74c67ccf091b5fa00551c5d1ba148c8865,0x5322c25ae98cf99e15faa8e2e8dd3221900199a,0xa64832b094f11b0b039d7e801,0x15530654f18f3660083391d,0x1552aad14419584a788d9320b0bf400190,0x555a71264bf4c891d,0x5322c24c67857e8001de645510d1,0x1490aa56b91b322b945ea41,0xa644e27cd7ebcd0aa78d20445,0xa644e2a797e8ef0aa78d72a40]
def clauses124 : Array Nat := #[0x29213227153c46d7e8001de644682e5,0x2921322c253c46d7eaa2,0x524264584a788dafd,0x2aa57e24102c2b4e58643ae48dcdc33,0x1552aae0ca633e6784990ed5f8004c82415ca3445691d,0x554aab83298cf99e12361617e001320905728d1,0xaa94c6bf0ce0d00ca2fe22854,0xaa94c67ccf0afc002671510d00ca2f45fc45,0x14c646d728652842fd05b5d,0x1552b5d319f33c246d7e001320a8868052,0x554aab832b5d319f33c246c2c2fc00264120aa2,0xaa9557065612d74c67ccf091b0b0bf000990,0xa715ae98cf993200264468ae53e0b2d2c91d,0xaa94e298cbd1320b000468a89596964a1ae94d0a3401433,0xaa94e2b5d319f33c246c2c0011a2b9544acb4b250d74a6851a47105065,0x53199c4b29a08e064,0x1552b096ba633e67848d8585f8004c88d1,0xa6453c46c2b2fc00264572a41,0x554ac253c7848d8585f8004682a248450d2940541467032852,0x155298c5d8585f80042811c286828ce053,0xa633c246c8e2b741467032259,0x1552b094f2d93c246c2c2fc0023415124228694a02a0a,0x2794788015cab9c2aa7d,0x2b5cf99e13ca3c47d8013223417294332ab9d058650a4b2d2c91f,0x14c646c008d05caadd058650a49648f19c,0x15529c56ba633e6b64f091b1e23ed7e00132234172a4028665573ab7416194292f6,0x1552b096ba633e6b64f091b1da3c57e00132234172a405ce82c32852,0x554a714c62ec2c2fc002140a1a5256e82cd5053,0x15529c54f11b0a0341512e556e82c32259,0x5322c253c7848d8585f8004c8aa2,0x14c90656129e2361617e001,0x15530656129e2364c97e0001de395aa990]
def clauses125 : Array Nat := #[0x5242a953cb648d80079a64572a41,0x554a715ae98cf99e12361617e0003226555b8d1,0x15529c5319f35b27848dafc6aaf3572ab70aa78c8e20a,0x55111c85a964d3022,0x1490aa56129e5b27848d8585f8000c8aa2,0xa484c8b094f11b,0xa633ca46905c0f5fabc0a10010b2dbc16ae5,0x91a33e82c0085305ab91e5ae7,0x1552b096f97a23503ca10010a60b5722a2,0x14c8b0931adf2f47948d40f5fa50800859,0xa644c67848d2fd32000476ae5,0x2ac56b91a31e66d059905448d57d852,0xaa9584b5cbd11a31f03cc8142002f2d722a2,0x5322c25ae98cf99e1234bf4c8001,0x53241958498cbd1e52346a57e9904860002cae5,0x156266d0599c544bec39981,0xa64832b096ba632f4468c7990000165722a2,0x14c9065612d74c65e9501e52346a4c7afd32090c00059,0x29920cac25ae98cf99e12346a57e990,0x14c8b0931adf2f47948d40f5fa00551059,0xa64584a78f291a2383417e9910021582c2e5,0xab15ae98cbd11a416a897d8bf,0x155298c8d1a90021611aaec4826545f180,0x2ac53891a42282d512fb4822f8c0852,0x15ae4c1f8a0b002bed20a060a649056050,0x5322c253c5e8f291a2384c06840f5fa64400aa2,0x14c8b0931adf2f47948d40f5fa004c3859,0xaa958498d5011a81ebf400aa317c61de5980,0x538a6323484505aa317c60520852,0x2aa5612d74c65e88d13081ebf400aa337a32cc0a41,0x5322c253c5e9501e5234470980d081ebf4c8801,0xaa9584b5d3197a234bf5510bf]
def clauses126 : Array Nat := #[0xaa98325e8d4afd5e00013e21d83f04c3b0af732de5b7a41,0x14c9065612632f47948d1a95fa0002cae5,0x5324195ae98c8d0000b28d4b2980,0xab14e24690899b416a8941afb48260456073,0xa64832b096ba632f47948d1a95fa00151059,0x15526a505afd0a6f35e0ae5,0xa64832b096ba632f47948d130352bf4002a2,0x14c9065612d74c65e95011a5fa0003b1870b2dbcc0241,0x14c9065612d74c65e95011a5fa0003b1870b2dadb7980,0x29c53197a23484505800546dbcc0a41,0x14c9065612d74c65e95011a5fa00151859,0x1540468299877965057d980,0x532419584a788d2fd,0x2b5d3191a33667c0099c7eeb95e5980,0x15ae98cbd11a416bf0008e3338509fbaa2,0x2b5d3197a23447105c0f5f8b2c00990,0x25e92caa2300140588ba,0xa64584b5d319e15f8004c8aa28261405d859,0x554c115960042b19117c904a143f,0x155304565a1d002158c886b17cde45da41,0xaa94e298c8d1a95f80060986b17c1405d8582869495b986,0x2991612d74c67848d1a95f800551180,0xaa95847d4982fc002818c48536d22b0044331db0e5b2850,0x5322c25ae98cf091a352bf000aa2,0xa644c65ea08c0f5968740099117c9051fb77,0xa484c8b094f001,0x532419584b5d3197a23447165a59000a8972990,0x2aa538a632f47d4cdafc43a0015119530107c60050,0x2468d4acb4b2002098af0ec2b072986,0xa64832b096ba632f4468d4afc000a88ca980,0x14c9065612d74c65e88d11c352bf0002a2,0x14909916129e]
def clauses127 : Array Nat := #[0x1584a7d50978260bf4f01330c86e125190,0x29920cac253e7657e97b,0x1578a8d1342d8265e17eaf03ca904322551da05833a0a,0x2b094faa13c234570ab6,0x29220cac253ea8d50afd3c2794c811d,0x14de46e09afd5e0a14bd065284adcca8ed0b01505eb01,0x23e9782852f400432942572654a28580a82f60791f,0x14c89bd51a261f46008dc135fabc0bd0011626408e20a,0x2b094faa13c20e570ab6,0x2b094faa15fa784f28012382b505b01,0x14c8b094fafd3ca004c811c32703c738ec,0x56129f5425e95b0d1,0xaa144c7c8ce00132064c32a693f2bec68052,0x56129f5425e80099032619476ab6,0x54fafd50a5e8009930ca50905c0f2d4adcca8bd,0x524264584bf400990,0x23e000acb5729cc2c3bf,0x15843e0c011b8268057e97a2640048e2c5596add5ca0a,0xa6f5788987c42d826bf4bd1320024711f2cb56eae5058d1,0x1584b14681f8,0xa484c8b097e801,0x2ac550a263e4000119b13667e57d8c3,0x60ca9f0005942ca7b,0x558c19584a7d508000466c4d9ab6,0xabc4c4bd84e2fd50a00011a433663415ba0688a6802c852,0xa9f5faa15218d056e594dc4450b2054768b3,0x1832af14fafd50a000c80234866cc682b72ca164768b3,0x2920f92fd5e0a155b9950ae2f841387,0x14910654fafd50a7940014256e948ca8b2,0xa484c8b097e990,0x1490991612fd,0x5322c25ae3e8bc1d926c4c17e2cb396adc009330c911c769d6]
def clauses128 : Array Nat := #[0x14c9065612621f47c8c01d926cbf165a59396adc0097b,0x14910654fafc2f46411f91d,0x45dab70029a607853,0xa48832af14f99c5f8004bd190,0x9f285aadc009e5238b95f28af1a03c57391f,0x91b23903434196,0x14de3e88dc13338b2d2cab70025e89911c286b955c8d1,0x9f0236adc0091c286340fc996,0x4f94134b2adc009e5286b94681f94422bcdc059,0x29bcf942d56e004f2a3e238b946822115ef947891f,0x23e88da5956e004fc94e0ca9f0340d3,0x292137ad71f47ca09acb4b2adc009e547c470a1ae5572aec681f9,0x149099161001,0xa64832b094facb5c20012097b,0x1490b094fafc00064cfc8826da15db7850,0x149099161190,0xc192360008e17b,0x48dc2d83e6712c800238b94f28d1,0x4f925956e7e5b694e1581653e0eb,0x18329bcf925956e000729435caaec2a9f9,0x18329bcf841f2ea000a1abb1a0b441191f,0x2921322c2,0x14c90656195c53c6417617b,0x5618014c6b7cc81e1,0x29920cac3002a797e990,0x532419586a788e17b,0x91b5fa900f2aa05d8678ca942,0x246cf295032a51d71a53,0xac331e795500521e0becdac3f,0x56198f3caa80290f033cb8d7d9b5,0xac30029a4c79e5540b98292ec1ca8fc2c8f0244654a3ae3,0x2ab5618014c6bf4c89e5540341730525d83951f859]
def clauses129 : Array Nat := #[0x2b0c00a9e5fa644f2aa01a014976142,0x556ac3002a797e9913caa80682e60a4bb072859,0xac31a0488cf054,0x5618525d8488ca99e1ad1262da7a,0x155ab0c009f35fa900f2aa01a0149760f11ba488ca99e,0x2ab56180153cbf4c89e5540340292ec5063c46eb6b,0x551a63238d75aa99e,0x5324195860054f2fd,0xa645865e000abc4c6b7d7e190,0x15789a57e191480b048f942,0x5619f93cab84290d633c488ca987,0x56180157898d059f95f8644f28d05c2b0429059,0xac300282cfcafc3ca341708521ba488ca99e,0x561a633f2bf02919b,0xac300282cfcafc322794682e10a4374cf36b,0xa64832b0c00a9e,0xac32f09891f97b,0x558c19586b7cc81e13ca678910d1,0x524264002640cf122,0x306561a9f5426417e923,0x149099000990,0x29920cac353e4711f17b,0x56180153ea848e1432f4bf4cf0d1,0x2b0d4f9e533c4886b1950a4b857d2b6,0x2b0c00a9f47c7957e99e24451c6b1950a416570afa,0x56180153e8f8f2afd33c4882a94732a1482cae1,0x400a9f3fe9011f1e13ca47cd11b10aa14882ae0,0x2b0c009f24de8f8f0afd5e0488d88551ac1482c2b7,0x15860054faa14808f8f09e55fa678d11220aa51cca852,0x15860054faa14804711f17a5fa678d136b,0x15860055e1f28268f8f09e55fabc0cf0d01a66c829122,0x1586a7d5091c5fa47c680d30d6b85c2854]
def clauses130 : Array Nat := #[0x2b0c00a9f5429008e23e2f4bf54499e,0xab123600550a261f504c8e1433c2794a70651dc9a5760d1,0x28a158ac3002a7d50a402388f8bd2fd,0x561a6f85a5e95b8d1,0x15860055e1f223850cf0a5956e340cf36b,0x24712cab71a034c35864,0xac3002b5cf942d826470a19e14b2adc6819e,0x292132001,0xa645860014f17b,0x155ab0cb22263caa808e190,0x116e7842ac051d8bf5762fa,0x14d2b98a123f322bed3d19e,0x2b0d319f93007957314247e64570afb,0xac34d22dcf085580a3b17d2fd,0xa64832b0c0029e,0xc195860013117b,0x1490990c811d,0x292132190,0x15860014faa185a5e88e0d1,0x558c193e000137c1f23850c682fd2e294d6691f,0xab1832b0c0026f82707cce1e5322394a18d05fabb1212fa,0x2ac60cac3000a7d509911a0bf570a69,0x60cac30006708e1431a8bf578268,0x246c002df57850c682bf,0xab1832b0c0029f542644682fd,0x18327c0001e12861555ba69,0x524264,0x40097b3ac1651aa7d324bf4e2ae5,0x158476624aa2552accc92e4,0x14cab080097b3b27582c91d,0x532ac20022f42c91c85ab8469aa9,0x2995610012f62f42c91c5fb0b5348d3]
def clauses131 : Array Nat := #[0x2995610012f62f42c91c3270b4692a9,0x2004bd8bd0b24717eaa8,0xa65584004bd8bd0b2470c9afd,0x5242c20025ecc8059,0x532ac22f63b478864468bf56627d,0xa655845ec768f10c88d17eacc,0x29956117b486914768f10c88e91a2fd,0xa48584004bd990,0x53297b1626452111d,0x14cab080097b480bf42caa9,0x27cc0097e0a47a860ad789290976afd0b26cd540f0,0x2995610012f69017e859,0xa652f6bf47681b,0x2995610012f69008e2fd,0xa65584004bda403b6bf185aa9,0x27cc290c15af1252024232abf15143336651d540f0,0x532ac20025ed201db2606557e30b,0x14ca0057e2a2242164daaa9,0x2995610012fc2ac291783c830624a4032abf146aa20c8484a3859,0x13e04cc57ae50063c4faa7d,0x1490b080097b,0x14ca004bc1e13cabf4d311d,0x14ca004f0b0b,0x2794f3aa85fa63e16aa215a5721fa7d,0x14cab08009e13cabf4c811c3261647811b,0x8012f479d542fd31e50a16b6f0a6a893e8b1,0xa650025e97e99005ab5e16b6f2344915127d,0x5328013c27957e9420b20b5b791a336b94ae2f0,0x14ca004bd2fd2841656c8d66de469728b1,0x14cab5ccd99f24850578031,0x5328015aedbccd99f2490e428af0,0xa650025e97e9420b23c08d27c]
def clauses132 : Array Nat := #[0xa65584004bd2fd32064c2c8f0,0x2994f0afd31e9f01e91b15a8197842d,0x2004c818f17681a17a37,0xa650027857e98f0aa9f01e91b15a8191b2f0,0x299400afd3204714011b40cdce07c2d,0xa650027857e9902381653e2800be0f48dad7,0x40098f0be2f5552f0,0x8013c2bf47605540cbc5093d1,0x1490004f0afd3204702ca7c50017c1e91b,0x5328012f45081a83d23414d782d7,0x5328012f45081683507a46829af0,0x29940097a5fa5081a83d23414d78ad7,0x5242c2002bf4c8059,0x5328013c2eec6baab,0x2004c78655e02f48faaa,0x5328013c263c328ed5e0b5c5e91f,0x2994009e132063c328ed236bc16b852,0x5328013c2640c78650b046d782d7,0xa65002784c818f0ca46d78181,0x5328013c2640c78652841608daf0,0x14ca004f0afd320471788d785f0551b052,0xa650027857e9902381608dad9,0xa480027857e99023846d6c206,0x2a78009e15fa19411af133e1508591f,0x153c0057eaf12162fccd85f,0x1490004f0afd3204702c11b,0x1490004bd19031e194a119b5e0b5cc0852,0x29200097a32063c329420b046978206,0x298cce11a336b6503852,0x400bcb79a81c29ad7,0x5240012f4640c78652841608d2f0,0x5328012f4bf4ce14279a46978a06]
def clauses133 : Array Nat := #[0x2a7800afd338194a119b5e281cc0852,0x20057e8ed5e2144a6a69,0xa485840057e990,0x14ca004bc1e13cabf4c791d,0xa65584004f09e55fa6442caf040c149dd980,0xa65584004f09e55fa6442caf0236818293bb,0x14ca004f085540c19090aab,0x14cab08009e13cabf4c88595e046d03052,0x2995610013c27957e9910b2bc08da06,0x532ac20027857e9910b2bc103852,0x8013ca81c298bf,0x532ac2002784f2afd3221657811b,0x532ac20027857e82d3e266c299815ae50db7aab,0x532ac20027857e82d5e07c4cd853302b5ca1b6f,0x532ac20025e97e9300b2bc08d206,0x14cab080097a5fa6442caf0,0x5318015fa6442c9b35e2a10292d7,0x14c6004f0afd32275c2c9b35e2a1103052,0x14ca004f0afd5e281829980,0x14cab080097a5fa6442ca06,0x57e99159466e2db85,0x57e82d302fbe2eaf7,0x8012a271134851,0x2995610012f4bf4c8859,0xa48002bf42c2f154481cc0851,0x8015fa3b578a7a7827e4c08ab7b26146c8d6,0x400afd40e14df88ab7b2b7cdea0a,0x2bf578a0702a2ad05939,0x20057eaf140e14cc0bf1156f646badf,0x400afd1dabc53d2070a646855bd9,0x5240012f4bf4980585e281c2991a,0xa480025e97e9910b0bc503853]
def clauses134 : Array Nat := #[0x10a4194dc8144d2508de0be,0x54f0015fabc4a8a270a4194cd9b90289a4a12e5,0xa9e0025e97eaf140e1488d142,0x57e8bb302fbe2eaf7,0x54f2be0025e97eaf140e1489911a,0x400afd5e289c559421ae8249dadf,0x14c60057e9915e29e903aca0a02ac8d942,0x2a7800afd18ab7dec9b9416154cec33,0x14ca0057eaf17821496fbd937282ccd8d6,0x20057e91c5e281c8dadf7c6f64338d7,0xa6557c0057e991238bc50385215646ca1af6,0xa9e0027857e9912383b57aa075ac67de085018a46d7ba43,0x298d7e991594e145f99b,0x5318013c2bf4c891c40e67d650521566017badf,0x54f2fd5eab58290c5236bdd3399b,0xa4857c004bd2fd32216178a07,0x14ca004bd2fd79abc503053,0xa652f4bf578a060a4508c091a,0xa655845e97e9915e281829142,0xac2002bf578a0617650cc091a,0xa9e3ae8197b2d8,0x200622a125a10546819c59630db0865,0x13ea4720a8d03e06d035864,0x14ca004f0afd32275c8e0fd5e28182911b88a849682f6,0x532ac20027857e9913ae4707eaf140c148a1981,0xa485840057eaf1,0x10025e9e5ad940e14ca1181,0x10025e9e5ad940e14d13942,0x400bcb5b281e06851,0x400aa05b214d6b18124c2d49c3d9,0x2bf51a9415c87c455acd,0x10023b429aed18cac57da67]
def clauses135 : Array Nat := #[0x14ca005502fd2603b57b2d940e14ca1981,0x20057e9915b214d6b14302e6185aa43,0xa650025e97e9910b0bc103853,0x2994bd2fd5e081c2911a,0x5318015fa6456ca0723650856ad6,0x5242c2002bf503942,0x801540bf5768c54226ec6e855,0x2005502fd322b650391b286b5862a43,0x2a7800afd5b2609768c5484154ce9b9,0x14ca004f0afd1dabc103852304b59210d6,0xa9e002bf503a351aeb9047c03,0x5328015fa81c2911b304bb4a8a357829086baf25c903434124,0x2994292425e4e14cdacc,0xa65002bf503a2746a35d72403,0x4f0ab102c2bc01a67,0xa650027857e9912383b5782070a446ca1ad6,0x2995612fd5e081c2911b5aef64cd9a102e049662fa,0xa658265449012585ebb11b803,0x2bf505af8336674628175d899c63ae5,0x23b57c19d24a99d72433,0x299400aa85fa3b503a0b0a4b5c3415124066c6285524a6ea17afb,0xa65584005542fd3223b5782070a446d6ba430d0f65ebbc1,0x2aa10391b5ae00c571b9,0x5242c2002bf503a43,0x14cabc10391b5ae908cdaed,0x5242c2002bf50399b,0xa485840057ea07,0xa650021616b851,0x29940097a5fa3b5780d702a6056ba13156f65769b9,0xa650025e97e8ed5e035c299815ae2adecaed,0xa65584004bd2fd2603b5782060a660428243,0x14c6bf4768153e2b5ca08ab484b90dcaed]
def clauses136 : Array Nat := #[0x532ac20025e97e9300b0bc103053,0x14ca0056c9812366705f99b,0x5328013c275c8e2f040c148992d6,0xa650025e96c8525ae604cd940,0x2b5cdc0652822b401a37,0x2994f0af00a4b5cdc1810ca504a10be,0x1490004f0af00a4b5cdc1810ca66ca0942,0x8bb5ae605f8bf330abb487918,0xa480025e97e9305e01496b9b8486904c091a,0x5240012f475c8e2f00a4b5cdc3e330246ca119b,0xa480025e8eb91c5e01496b9b87c66048d942,0xafd5e082a24acc7b21942f80f42267463aed,0x14ca004bd2fd5e01496ba417c66048dacc286f64cd865,0x2785782d73ee46d76983,0x15fa4e432003274b94e2bc3,0x29956b981236478a6bb3,0x13c2bf5780ab5aef8c8da0a27312566064006675e1aed,0x14ca004bd2fd5e014855ad7482f8cc091b59850dec99b,0xa485840057ea43,0x29940097a5fab65030525ae9096591a,0xa650025e9780525ae9088d981,0x1490b0800afd,0x8012a270933851,0x14ca004bd2fc5ca81c682d63022b17b859,0x153c005039815ee16055851,0x8015f8f04f88ab286365050d6,0x100214d03bef5ee2acdd939,0x153c005502fc0a6f04f89b915650c6c938412be5e7a0a,0x153c005502fc0a6b9503a4a7827c4c08ac5ee161218ab,0x153c004982075acbdc768aa,0x4fb8ed5f2624631d0,0x5328012f4bf029af140eb592511a]
def clauses137 : Array Nat := #[0xa9e5f8bc50399b304ab0c883d,0x100214cc1143322bdce1243,0x1490004bd2fc0a6bc503ad6,0xa63584004bd2fc0a6471510c05ae60105acb4b23120791a,0x5242c200214d78a07,0x5328012f4bf1729d7302b5d21851,0x532ac20025e97e0535ca8188d243,0xa650025e97e0535ca8188d2f6,0xa65584004bd2fc0a6b950311a,0xa4858400429af1,0x2994f0afc1c70cd77aa3,0x1490b0800853,0x10a41940a2f738499ca10be,0x10025e82920723489d7b942,0xa9e0025e97e05226081c8d227,0x4008bb2348746b0be2b01ad513db,0x29940097a5f81490391a,0xa65002bf0292075acbda1f99b,0x14ca004f0afc40eb596c99a,0xa650027857e05240e46d6b2f6,0x42920723689d7bae53221a1f1942,0x54f207236675f1a0a,0x2a7800afc17681c8d8c55eeb94cea092861546e183,0x153cbf062ae537250c92435,0x2a795f0015f82ed0391b18abdd72aca33a6e4a1855,0x54f2be002a817e05240e46d6b2f75cab288f0be,0x153c0042920723689d7bae53362fca1183,0x2a780085240e46d13af75cab28cd8bf1ae42d08142,0x54f0015f82ad0391b782bdd7299b23c2fcc8983,0xa6557c005502fc0a481c8dad65eeb956519b,0xa9e002784cfaf723e15085865,0xa9e5f82ac8d980782bdd7292532200c90983]
def clauses138 : Array Nat := #[0x5329e115e00c0b2ad,0x532abe0027857e05240e46d6b2ca,0xa6557c004f0afc0a481c8dad6,0x531801550bf0292075ae63e1fa27,0x14c614144a5985ad543437d,0x5328015f81490391b5af0fd1419b,0x29660f91c544194d7149,0xa63002140682cb4b304e0fc0f43a3048fa21544adca1865,0x52cc2d23869951064,0x298d610015f8140682cb4b304e0fc0f43a3048fb83442a8832aaa,0x2995610012f4bf029207,0x299400afc0a46048d8c187ebd8cd865,0x299400afc0a44e4c091c3e0bc57b19b,0x2994009e10a467c8e1f088aa1165a595b66708f865,0x2994009e15f8148cf939302470f82f6,0x14ca004c091b5b66705f99b,0x279d7e2b1892ab16538570e680db991,0x14ca004f0afc0a48196b10a,0x2994009e15f8149032d6,0xa65584bf0292d759666cc091a,0xa65584004f0afc0a48197b19b,0xa650025e97e0525ec46c8e181,0x155014903259182471510d6,0x4f98013c2794292d75969648f9955ca3c47d8655ce644a19f1,0x14ca004f08525aeb2d2c99c23e470c006532250cf820a,0x14cab08009e13cabf0292d7596964cd11c300e0c6b865,0x14cab080097a5f81497b11c,0x298ce586483eecd34002,0x2995610012f4bf0292f6,0x45daf782a6048d015,0x532850176bde0ac2f4e6469aa803,0x1002bf05d98123450c2fae9]
def clauses139 : Array Nat := #[0x45daf7594468a1af8,0xa65002bf0280bb264b5d7baca17c6043411a,0x5328015f8148992065aebdd6519b,0xafc0a4bdc8e20388ee1db89f1,0x9e13cebf1651a070b11e24aac70e6b0db991,0x27cc009e13cebf0292065ef0561791c59480c609a088f12556055,0x14cab08009e15f8149032ca1827c42aa42,0x14cab08009e15f8149032f732ab28f8855,0x2995610013c2bf0292065ee655651f1,0x2b08fac1585e340d306b3e0b4556064,0x14cab08009e15f8149032f75947c168c47,0x532ac23c281a0ac2f34c2bce11f05a2ba506864,0x2995610013c2bf0292065eeb28f8242,0x532ac20027857e05240cbdccaaca,0x4faaaa82b0bc682cb34c7c035864,0x292161001,0x2bf5502df5da42c2f837412145ec981,0x20017eaa05be90c72be35ac491838d6,0x200029afd540b7d21a070aafc4729417c6b5892307,0x57eadf7970550498338af6c09af1,0x15faa816fbcf796a917690b772f542fc15412144a6bd97ae5ac0a91a,0x57e85142710dedaf1,0x100014d7eaa05be90d209a96baf2d522d63724920a8d6,0x4000535faa816fa4348281c9842f0aafc4d4b5d796f8d522d6,0x14c600029afd3c2aa1502df4869050393085e155f89a96baf2df1c47,0x153c00029afd3aaa816fa4348281c9842f0aafc4d4b5d796f8e19ad6,0x2994000535fa5e96fa4347e9050393085efc4cdb5d,0xa9e5fa9cd21a0743266c39bd50222b01191a,0x2a78000535faa816fa7348681e178557e2864cd8735acc1c563e3,0xa9e00014d7eaa05be9cd21a072390bc2abf143266c900bc0e6b59838ac,0x8000a6bf4bd2f65be59d03c2f0aa2f96b0ad,0xc156aa71134813]
def clauses140 : Array Nat := #[0x153cbf4bd2df48681c980731581460a981,0x200103a271590548d942,0x57e851886f6509af1,0x2a78000535fa5e9502f65beb290391c85e155f899b17c48039ad6,0x532aa847e81ccd8735aebc05611a,0x5328005508fd0399b0e6b5d780ac,0x10a6aa0d0a094502ed70aec,0x298c29afd550b7d039a10e6b5d14226176f3c78859,0x14ca00029afd2f4bd96faca47e904b2a072390bdf899b,0x54f0000a6bf57b2ca40e63c2a91f0b22ecdc2d6,0x153c00029afd2f4aa17b2ca4826c50398f3270bc2a99a,0x153c00029afd2f4bd96faca40e472178553362f9c9ad6,0x14ca00029afd2f4bd96faca47e904b29b140e470c9c2f,0x2a797e97a5be9cd21a07260f54cda191581443991a,0xa48000bf521a0723889c5e2103368485611b,0x2920000535fa5e96fa7348681c8e1c25ac840cda1287efc50c8ac,0x54f0000a6bf4bd2f65beb2903a273362f88a0ad,0x149000029afd2f4bd96faca40e470638895ac840cdaf1,0x153c0017e97a5be9cd21a07260709eaa1033684c5611a,0x2920000535fa5e97b2df59481c8e0c7112b590819b,0x5240000a6bf4bd2f65beb290391c18e36478ad6,0x8000a6bf4bd2f65beb290391c18e9206c8f1,0x5240000a6bf4bd2f65beb291fa412ca6c50391c,0xa4800014d7e97a5ecb7d6523f482594d8a07,0xa6500014d7e97a5ec59d032d6,0xa655fa90d3aaf18430543b0ac24c08cc1873,0xa65000bf521af13702b09335d,0x5328005fa5e921a414ea605789b88430543b0ac,0x14ca00029afd2f4bd96fa432ce9053aad933660513af1,0x2994cdaf028204c02379,0xa653c266cc0af02821cc09b79,0x29957e9e1336605781410a21ccdc013]
def clauses141 : Array Nat := #[0xa655fa78521a415ae4c0cd9815e02b028873,0xafd5ae155f8a1300af3cdca10,0xafd550b5c2abf1426015e7bcd272b84099b9,0x8535fa15428bf1426015e7bcd7ae60cc39b8,0x14ca00029afd2f4bd96fa434828196b9300aa66d780ac,0x14ca00029afd2f4bd96fa432ce9053aa06260154cda27,0x2994000535fa5e97b2432ce9053aad9336605142f1,0x2994000535fa5e97b2df48659d20a7540c4c02a99b,0xa65000bf4f0af62ce595032d931e47c2caf1,0x5329e131e47d78051,0x2994000533c290d6b98f34c2ec8daf079f0bcd0181,0x2994000535fa5e97b2df48659d209654ea8188e055,0x200029854,0xa4858414d7eaf62f481d21aca,0xa6500014d7eadf2f481d21a3f482b656b181,0x14ca00029afd5be5e903a4347e90565ad6,0xa6500014d7eadf2f481d21a3f4830bccd872,0xa6358400029afd5beaa103acb5ae684398ad44c2cc5d967,0x298c000535faaa103a735ae685132284fa2ec78b71,0x8000aabf467243596508b3058,0x29956105340ebc16b99b1622cc5db6f,0x2995610000a6bf56f97a40e90d6599b,0x1490b0829afd5ec5e903a43,0x532a07484ac56caf05ac66c2891b,0xa42562bc176af224c53409aaa,0xa6540e90958af05da7c4c09875e4498a6813,0x5328002f481d212b15b2bc216ad6,0x29940006555081d782d73362b0a1a3f,0x2921610655fa5e903a425e0b5ccd851,0x532ac25fa5e903a425e0b5ccd942,0x2921610655fa5e903a425e0b5e1799b,0x2921610535fabd8bd207]
def clauses142 : Array Nat := #[0x57e9e77eeb6456af1,0xa6500014d7eaf62f481921ad6,0x14ca0017e97a40c90d20af13710860a851,0x532ac200014d7eaf62f481921af1,0x14ca00029afd5ecb7cbd20648690578051,0x14ca00029afd5ecb7cbd20648690578181,0x14ca00029afd5ecb7cbd206486905782ca,0x532ac200014d7eaf62f481921967,0x5328555fa78521ad746c82cb30d7,0xa6558400029afd5ec5e903243,0x29957ea06596b960c851,0x27cc29afd40c64578c2f15a2ecc1241,0x2995610000a6bf4bd206322b2d6caf1,0x10aabf56f97a2608192105128660505a41,0x14ca5e8289815ae82d76afb,0x14cab08000555fab7cbd206484b2d780ac,0x14ca78468242596bc056c45,0x5242c20a6bf57b17a,0x14cab082aafd5ec164f20b346d13d21af1,0x10a65ed55be1,0x2b082a8593c8aade78f1414a8959ae4,0x14ca79155a7c,0x25ed21ac3,0x146cb082ca7d470a887898e,0x12f6b082aaab4143c572167,0x57e97b58414d55981,0x2bf459af04fa6ccc020a,0x25ed610555629f5e6aa9,0x4bdac20aaac53eaec,0xafd2f690c2abcd,0xafd2f690c2a8f1,0x4bd8ad5dafde16afb]
def clauses143 : Array Nat := #[0x15fa5ed21853,0x15fa5ed21855,0x97b58447478aab,0x2bf4bda43,0x2bf4bdac2,0x57e97b,0x15fa15429af746a5045d8ad,0x2bf5218004901548e0535ee8d4a091b,0x2bf57b9f930699c2894d,0x57ea430009202a8d00a6bdd1a941,0x15fab0921a650009202a853,0x57ea434ca15459ad746c82c760d7,0x15fa90d328000aa2f459ad746caac8f8ec,0x2bf521a650001545f8bd166b5d78236,0x52405531e2f56ba37,0xafd58490d328004901557b2d7,0x15fab0921a650009202aad7,0xafd4869942a8c317ab582faf0,0x2bf521a9e000154680bf17a2cd6b2f14708a9652f6,0x2bf42a8bf5ac35e2daf7,0x15fa90d328000aa2fc5e8b35ac94978a36,0x2bf5612434ca00124055,0x15fa0006b8c555400885ad7,0x1486d448e38f,0x2bf521a650a4d456b2f0,0xafd48699400054,0xafd57c90d20a6500092429af0,0xafd57c90c0005537263c5e2f15942cc628d73009a622af6,0x57eabe486a780005549214d78850,0x57ea9e4921450911b,0x57eabe486905328004926c429af6,0xafd57c90d20a65000924d8853]
def clauses144 : Array Nat := #[0xafd58490d32800,0x15fa99400a2740e42c29af0,0x2bf5612434ca2b029850,0x57eac248699456053,0xafd58490d328d6,0xafd58490d32853,0x2bf521a65002924292f0,0x15faa7800a27216150292f123684934990,0x15faaf93280140e4713d0525e2b297b191,0x57ea9e0029242a0525e246d09190,0x15fab0921a65,0xa64,0xa70,0xa62,0xa9f,0xa6e,0xabd,0x9f2,0x9fe,0x521afd,0x15841555897b4fa2cd1b2ee,0x15f8b09208000a6bc12417b,0x2bf1208007ee7844120b2382f16bb83,0x57e24100014d55aed7ee7845dad7,0x57e24100014d6caab5dafdcbd0ad,0x2bf1208000a6bc17697a,0x57e2c248200029af0,0x14860002aaf144c7545cae588e8d8eb2f6,0xafc5da79059c4946c914fa8d256e06c78afb,0x14868996baca0363c57d166,0x1486bb42c9e4166b9624a3648ab28faa381a4adc0d8f1,0xa435840002997b]
def clauses145 : Array Nat := #[0x148614d789e75ca63c568bb5961a5e8a371fa3ed6b85b,0x57e0000a62ed6585a,0x148600029af13ceaa8c780215a2e45daf6,0x15f878459a3656e3b122c47,0x148678459af75aeb851c2ca44c3c4762e8,0x5218553c22cd7bad75c26091b2b75948998f8ec,0x539853176bdd6b99d,0x5219e12382cd7b9821d88d95bc47,0x290c2a9e15882cd7bad75c23b11c2ca41a915130f1,0x1486154f0ac41662b57bad75c26087623656eb2922a26,0x521a410a6154f0aaa1662b45daf75aeb8476236,0x290d208000a6bb4f0aaa3b2008598ad176bdcd9ad7,0x5218552f0b586ba44,0x429855176b586bb39,0x57e0000a6785550b3176bdd6b0d759491542236,0xafc0a6784c78bb5eeb59052b6,0xafc0a6154f08b315a2ed6b05f594915340ec,0xa43000784680b32fcbdd6b2ca88e8dc71a06,0x290d208000a6bc4bd050,0x9e55ca145fb8ad,0x8530a2b2c5d981,0x2bc428ad97c2f5dea980,0xa434820002aaf13c279428acb,0x13c21457b8ad,0x5398000a678428af72445945dad7,0x21456b206,0xa43000bdc5e22733681d7ab85,0xa430001457b8ac44e81c8da11,0xa4300014cf08515ee488b28bb,0xa435ee2b20a9260ec60d33873,0x521a4100014cbd0515eeb6cdc41524c1d91b447,0x14825e8288ac3706043b20d]
def clauses146 : Array Nat := #[0xa4348200029aed2f41457bad7,0x290c000552f4b9428af740ef2cc0c21,0x25e90398138499c09c15,0x2000bd2f715808ccda0730270933942,0x290c000552f4b9428af73e27dc1199b40e604e1447,0x1486b0800053,0xa43584000bdaf6,0x1486b080017b,0x22f4f0bf70aa82cc7ae5,0x2bf0000bf17a785fbaab,0x8bd3c2fdde8ad95e28dd72855,0x290c000bf17a2e4f0af6,0xa43008bdd512cb,0x2bf12080017e30c5e8b33c2bdd650550ca6cde6ad7,0x290c000c31667857baca1a038d6b206,0x290d208001822fc618bd0042cc569783c2bdd65055,0x290d61000,0x4f297b,0xafc00292429ad9,0x1486b08a18bb,0x1486b082a850,0x15f8005eaad640e4c0bd0d0158b957b851,0x521ac2,0xa43,0xa39,0x25ec2c8b115a8d9202c2,0x20002997b,0x8532f4bf456af6,0x8530aa5e97e8ad,0x100014d7eaf6,0x26457e851594840cd91b,0x200029afd]
def clauses147 : Array Nat := #[0x200029acb15ab5d032f0,0x8000a62b5e8ad740d0bc8da41,0x200029af60a0b5d0311b,0x4000535ec1416ba06,0x100014c56bd15ae81c8da41,0x10a707cd33c9,0x8000a6bd8282d7,0x200029adb7a289e23942,0x100014d7b050,0x10a65e8682fc596964288ad,0x8000a6bd903241,0x9e131ebf12c8511588191b11b,0x8000a6bd96ba06,0x8000a6bd96ba41,0x8000a6bd96b91b,0x100014d7b2d7,0x200029af6,0x10a6155611915ee2b45dacb,0x429af71769cde4ad7,0x4298552f4bf17b8ad,0x13c2bdc28acb,0x97a5ee14568ad7,0xaed5f266e20af4,0x5768515f2b6d6b11b,0x57c9f7312498a69d0,0x400053,0xaf93c2bd1598d1,0x8005dab296dad6,0x1000bdd652d1,0x20017baca,0x20017b8d0,0x4002f7]
def clauses148 : Array Nat := #[0x10007856b055,0x2000f0ad6,0x8003c215503afc,0x10007842aa07,0x2bd8f085546cf256dc0b1ae6708fafc,0x2b2d6b8555da35d7e9f1,0x2000f0855,0x40017a,0x800,0x25e978afc,0x503af75fa3b46c855,0x25e97b91a,0x4bd2f7,0x4bd2fc,0x97a,0x99b,0x9e1,0xafd,0x9e5,0x9a7,0x9f1,0xa27,0x97f,0x8ba,0x91a,0xa49,0x853,0x9eb,0x9ed,0xac2,0xb37,0xa8c]
def clauses149 : Array Nat := #[0xb39,0xc57,0xaa8,0xc44,0xc46,0xb48,0x8ed,0xa01,0xaa2,0x858,0xbc9,0x9b3,0xae5,0x8f5,0xb6a,0x8c2,0xac0,0xb25,0x923,0xc32,0x9b0,0x1]
def clausesRead (i : Nat) := ((if i < 2400 then (if i < 1184 then (if i < 576 then (if i < 288 then (if i < 128 then (if i < 64 then (if i < 32 then clauses0 else clauses1) else (if i < 96 then clauses2 else clauses3)) else (if i < 192 then (if i < 160 then clauses4 else clauses5) else (if i < 224 then clauses6 else (if i < 256 then clauses7 else clauses8)))) else (if i < 416 then (if i < 352 then (if i < 320 then clauses9 else clauses10) else (if i < 384 then clauses11 else clauses12)) else (if i < 480 then (if i < 448 then clauses13 else clauses14) else (if i < 512 then clauses15 else (if i < 544 then clauses16 else clauses17))))) else (if i < 864 then (if i < 704 then (if i < 640 then (if i < 608 then clauses18 else clauses19) else (if i < 672 then clauses20 else clauses21)) else (if i < 768 then (if i < 736 then clauses22 else clauses23) else (if i < 800 then clauses24 else (if i < 832 then clauses25 else clauses26)))) else (if i < 1024 then (if i < 928 then (if i < 896 then clauses27 else clauses28) else (if i < 960 then clauses29 else (if i < 992 then clauses30 else clauses31))) else (if i < 1088 then (if i < 1056 then clauses32 else clauses33) else (if i < 1120 then clauses34 else (if i < 1152 then clauses35 else clauses36)))))) else (if i < 1792 then (if i < 1472 then (if i < 1312 then (if i < 1248 then (if i < 1216 then clauses37 else clauses38) else (if i < 1280 then clauses39 else clauses40)) else (if i < 1376 then (if i < 1344 then clauses41 else clauses42) else (if i < 1408 then clauses43 else (if i < 1440 then clauses44 else clauses45)))) else (if i < 1632 then (if i < 1536 then (if i < 1504 then clauses46 else clauses47) else (if i < 1568 then clauses48 else (if i < 1600 then clauses49 else clauses50))) else (if i < 1696 then (if i < 1664 then clauses51 else clauses52) else (if i < 1728 then clauses53 else (if i < 1760 then clauses54 else clauses55))))) else (if i < 2080 then (if i < 1920 then (if i < 1856 then (if i < 1824 then clauses56 else clauses57) else (if i < 1888 then clauses58 else clauses59)) else (if i < 1984 then (if i < 1952 then clauses60 else clauses61) else (if i < 2016 then clauses62 else (if i < 2048 then clauses63 else clauses64)))) else (if i < 2240 then (if i < 2144 then (if i < 2112 then clauses65 else clauses66) else (if i < 2176 then clauses67 else (if i < 2208 then clauses68 else clauses69))) else (if i < 2304 then (if i < 2272 then clauses70 else clauses71) else (if i < 2336 then clauses72 else (if i < 2368 then clauses73 else clauses74))))))) else (if i < 3584 then (if i < 2976 then (if i < 2688 then (if i < 2528 then (if i < 2464 then (if i < 2432 then clauses75 else clauses76) else (if i < 2496 then clauses77 else clauses78)) else (if i < 2592 then (if i < 2560 then clauses79 else clauses80) else (if i < 2624 then clauses81 else (if i < 2656 then clauses82 else clauses83)))) else (if i < 2816 then (if i < 2752 then (if i < 2720 then clauses84 else clauses85) else (if i < 2784 then clauses86 else clauses87)) else (if i < 2880 then (if i < 2848 then clauses88 else clauses89) else (if i < 2912 then clauses90 else (if i < 2944 then clauses91 else clauses92))))) else (if i < 3264 then (if i < 3104 then (if i < 3040 then (if i < 3008 then clauses93 else clauses94) else (if i < 3072 then clauses95 else clauses96)) else (if i < 3168 then (if i < 3136 then clauses97 else clauses98) else (if i < 3200 then clauses99 else (if i < 3232 then clauses100 else clauses101)))) else (if i < 3424 then (if i < 3328 then (if i < 3296 then clauses102 else clauses103) else (if i < 3360 then clauses104 else (if i < 3392 then clauses105 else clauses106))) else (if i < 3488 then (if i < 3456 then clauses107 else clauses108) else (if i < 3520 then clauses109 else (if i < 3552 then clauses110 else clauses111)))))) else (if i < 4192 then (if i < 3872 then (if i < 3712 then (if i < 3648 then (if i < 3616 then clauses112 else clauses113) else (if i < 3680 then clauses114 else clauses115)) else (if i < 3776 then (if i < 3744 then clauses116 else clauses117) else (if i < 3808 then clauses118 else (if i < 3840 then clauses119 else clauses120)))) else (if i < 4032 then (if i < 3936 then (if i < 3904 then clauses121 else clauses122) else (if i < 3968 then clauses123 else (if i < 4000 then clauses124 else clauses125))) else (if i < 4096 then (if i < 4064 then clauses126 else clauses127) else (if i < 4128 then clauses128 else (if i < 4160 then clauses129 else clauses130))))) else (if i < 4480 then (if i < 4320 then (if i < 4256 then (if i < 4224 then clauses131 else clauses132) else (if i < 4288 then clauses133 else clauses134)) else (if i < 4384 then (if i < 4352 then clauses135 else clauses136) else (if i < 4416 then clauses137 else (if i < 4448 then clauses138 else clauses139)))) else (if i < 4640 then (if i < 4544 then (if i < 4512 then clauses140 else clauses141) else (if i < 4576 then clauses142 else (if i < 4608 then clauses143 else clauses144))) else (if i < 4704 then (if i < 4672 then clauses145 else clauses146) else (if i < 4736 then clauses147 else (if i < 4768 then clauses148 else clauses149))))))))).getD (i % 32) 0

def reasons0 : Array Nat := #[0x904d822c12,0x9051822c12,0x9055822c12,0x9059822c12,0x905d822c12,0x9061822c12,0x87f9822c12,0x87fd822c12,0x8bd1822c12,0x8d0d822c12,0x8d79822c12,0x8e71822c12,0x8f89822c12,0x9029822c12,0x44002142192fa1822c16,0x4eb229c0679fb47961545672b3115aacd4320fa10c68824339ba510888839f9d14a807c93e717b50e687607c9a7085e20111bb05982ac13611b05d828c11,0x124e8a7019257f47321907d2863441219d826c23,0x2869437a1ac7c659a57a1065826c11,0x50e687544116887d24265e52f1978ec28609b075830c14,0x584e8b0439a2d10ecbca2d596a578c05b5e381c8b9e7983cdb061828c19,0x12d481710ec881439a1c91048771f50e3585218656fab455c0acf2f9ab48790c2a4da106cf303c12f89065832c12609b04583cc24,0x15ea1768b9e1cc,0x291949624995383c01de2ffc28c3b7532a309502a471c62a2d4ac87745da2710e42305f022bd1088815f62f851a4887076ac9442eb282d2ade97a8c285842b7d612ae050d18a0730c2c5caae0c5942cd5ce2e116f04e23021804f3079b50ba8648323cd5ba2df9826c1260b308d82ac11,0x246d5fe2f757c0bcc5f12f38cf65d4219976479615413d90bc402237608b059828c15,0xa4692de91e1f916b0dde46f1e32df96feb745bb908985c2d13b4016c7960720aa1e60f3643037697c46de6d939f9d14a8042f10088dd828c1160b3055848c13,0x48dabfc5eeaf81798be25e71680b3e42f10088dd82cc11,0x57f8be0236af897ba21f5e60f9d79c42f10088dd82cc11,0x45948bb08f8edd4cca65523a94d64cc311c621dd0de8af43921a519c881435b0c15ceade57809588363c12f89389610b092fa0f206de6d9217880446ec136093055828c16608b08d83cc24,0x13931ca4e5a53e49a250523293018429a548ea53240ad9564c39614a0c258628b6447224d0de8af441a1a519c89843589588363c12f88dbcdb242f10088dc10254a60a308d826c1e612305582cc11,0x23c6572adfd5bcb74573addd860c330a091bc774c321f909588366ed37717c584cb0858497d1682b422fa8fb95f2adf57017cc79036f36c89ed1388844441a7085e20111bb051822c16609b055824c24,0x28784390e85102acd163167d5984df573ab387906e92178805824c1360a305d82cc11,0x91b57eabd55efaf2d7d6bd4117ada94aca50]
def reasons1 : Array Nat := #[0x8b291761201db84894cca65534a2d9828c13,0x246559430d94ac150,0x23093ac22b0e7e8843a2221ca7e4a11e097c46dc1be60f3091826c15,0x11cbadfd5cab7456f2de15d2c14,0xa4dd872b6a5ea24657969305ea8c20728a69523b0d913889b442221c9424810408db837cc14609b08d82ac1e,0x2884443a270b4ac385ea291d796a655ea8edc76ac13,0xb0e148e89c61ba2108de88761d92845288bb61e30e872c38c1f30f8d16c877437a1c515e872434a33910286b3009388a9407c1a817c9610b092fa2d056845f557a8994836c2856fab80be63c12f88db837c288609b049828c1e6123055822c23,0x246d5eaafd5796bdf5ea2facb4a5a6,0x478cb7f2daadd1874b7861f0ac48160012cf12741dac3d1f909948364193009528be4c2856fab80be63c81e097c46dc1be60a3079848c1360ab049846c11,0x2869437a1ac7c659c10b9065826c11,0x148fa468b6296f2378f196fcb7f5ba2de086ac3e02f8b448400cf03a13c0ba65cf0e630fc7e4288132906cf3079b20c8f34c02864431a19cbe236e0df3051822c24609b05583cc23,0x572eba06168e40240a665ef91bd7dcbde0910e55798a695e6a91d64aa531f1a2d90ee86f457a1c90d28ce440a1ac83641c60a304d824c11,0x91bd6fcbde5ba2f316eebcd2cf966d828c11,0xb10964cb0858497d07900c962190f1796bff5eb89a98829bf1ea2e047843c51e097c40f836e1a8071437c41b20e2dd56ec4194da21910c68675f02f85880798609b049828c1e6123055846c11,0x1458239916a29c2d692740be0c92bf81d15a4ad3567ab44446454139b0ac208a206222ff57c0be1620287d0c8a2143198310ce1113cc1e6c4b241b20cb05182cc12609b08d844c11,0x246f5bf2ffd7bcb745f02f316eebe15e69750ba25d020d9071828c11,0x1616ae2972eb825c0ae8171e3c21e18f14782bdf5e5b0acbe207c0a42f957a03731a98f607ae3d662290716eab76301b05183cc136123065846c11,0x51088a94438bfc94247b,0xa941136b6a4422f5110ebcb61f291d7aa2675328ed476e8bb14a31216f434f2a22d056845f51b5052d826c15,0x577ebbc2532f0923a90648d23a52cc8f11c02e8c8dab925cbae09744b91,0x1474a3c520c3805e12e8c8dab925de2e5d704bbf5cdae2894c5a848ea4692c8c4a17f92848f637d,0x2843423a1389aeb8d5c52e097243b545d8a50542c4b21f0d7d6cab5f59b2bd03c4c495ba2dfc6fa14d1a79510376b0858497d1682b422faac095beae02f989ec4b23cd4668f08466c3a1d6a2e05864df09284183745f21b5052c6f0c14612305583cc13,0x144da941108b6a443af5187cc13,0x5086847427135d71ab155c12c1d71eb1b1ddb03d810c0a1afad7d5e8c4d0a122ed796294150ad957aa26723da93c26a3ab17f291d5f48be52b854589814d12c8f3478634f1c6044ca88adf57017cd682b422fa9c04e0072316d2334784c3a1d6a2e05864df09284183745f21b5052c6f0c1560a309183cc13,0x57ecb265efa4e97dc7f01db1f251767cd14a0a849acc485ea2de829ac15,0x523496448e8bfc94a47b14a22ec76cc0c603b0348b0b36627896479ac15,0x4fe07c949d1f356f4b2626b2cd97ecc0d5efb01c542bee60611ec7582fe53a22f98a0bcb52424657aab7452524988dab7d3090f0051c46e21e31398743ad45c233429a2591e68f0869e5440dd17c83765f3161937c24a1065842c24be87013801c8c6d414b1bc0b68510c14609b05583cc24,0x28fc42623a50868ed4248ee89b8af057991695bcc3a57490d57fac3e5f0102d7c229437b805cb3c59c24e93fc0c28ce46922bd8a23e0132906c20c4193791be020e3982a206e8be47013811c00e463c81b5052c6f02da60a305982ac1e6093091826c11,0x2c0b6042d8181cbcd1dd2f31678bde12c8f35828c15,0xa46923e9562d8ae297a8b825e5ae497aac22,0x45a80ca003927852855c5bc176d7d6bdf45dafd476a46d62a177c3a8b775ba2dfc8405d3132817c0e879b3cc3089822c14,0x4e7e76d3a029409b85e75ea2125796a47421af554ae85f1d58df478cc551d6a2e02963780399e6d82ac1e]
def reasons2 : Array Nat := #[0x57a8bcb26e21257aa74042190d8e7e8602ee1da518a2d32bf9bdc93a8c646722bd8ac7983791be03983cd2e793188325e10389e6c836438101b051822c15,0x116a032800e49e,0x515e8c545d95fc5286f762c177076c4375f72f7d7ec55c2ea2de16eeb742ed2df48ca46e62b906c4067983791be03983cd2e7931883279b60a3089822c15,0x588c26a62c8b0cdf66f315e9bd098c41c3cd906436e1be1e18f086d4125083052c6f0c1360ab079848c11,0x27f049d2464f92b264929f357ec3bf26b31357a8b7a,0xa139086b8d423ad949aec0d1afacd95e8c5b151a93c8f60c75238c141b6c37461232479a4df1e8077d5beae05842c24be8b415a117d56f01ba2f92e283765f360ab091826c19,0x93fd87c8ce469106d82cc11,0x530c9894c9129d3c8b484eead013e6b4c5fb116913ca50626a984606a4723da9945222c41c621e10ee89b4392211102887076b0f95d2ade57791407a815a03f17c8be84df2a22d056845f51d1099d796bd52272fad7bebee227b04d824c15,0x230523da30852238c43c21dd0e4881533167148ebe1528914d7c0b6d3782ffc83641c609b049828c11,0x2c0b6042d8181cbcd22a2f31678bde12c8f35828c15,0x50ee38d439230910230524e91ed826c12,0x116a032800e49d,0x4eda73f5281d00bce4dc5ea2125796843523af550baa571d58df475ac5545c0b0c5722da4e128ac0e60110360550f341dd513289cbc20713cd9becde66f4609b055828c18,0x1528291ca8aa651488e310f08772f3a1c97a887f5e597597aa4502270e898c64260399e6d826c1d,0x288644213e9146ae25bc2b7d6e82c357badf5384c22,0xa7d4ba89dd5fb157d3e6bdf1488b117dc8782278e898ca872169a1fcbb45d623291b88b4c642bf8a7d1922c737d9bccde89c521331883ba5e10389318f3679860c305183ac13,0x8e1ce28a5f37fa91ce22a503b49db4e7e74026e179d7a8bcb424af55086436430177118a57f14e0b691cca2b10181cc398a26513a318bc207120db051822c15,0x126e1d0109273f4219da50c02d346295fc53e97548d247cb62bd45e597597aa450227319c84c438101a318bc207120db051822c1d,0x257f1698a718ca8e6,0x26f83790b74dee60c2c3296549e5d4523afd94aebdf1beafb844844f63497588ca46e22d31a187c8c646922bd8cc4202e989940be0740e61becde66f4517289944e42645822d0b5605b03931883ba5e1038906c98c79b3cc304d82ac1660c3051822c1d,0xa91d4b2a583060b705bac13,0x103897843963701b73051824c15,0x15ff91bd882b7e46aa36d6e88b05ef2de116abcc61f16b579a40b03016e0c8809c4e1a7188382653cc89648323d42fb077079a08c1ae01f43745f21e1b0a15beae02f98f207825f16361e6c836be05f0b100f30c1360a305983cc24608b04982ec15,0x1407252100491941124989aa2a814b2ddc182c615ba1c054ccb7e38011bce48bde170af314d2bcd461291d64a38c5298f8d16c877437a2bd0e486946722050d6c435932ced7fe26a0a4b10588e9b44dfa6bd8dabfd5f02f8588041c3cc01f87823c520c8f50bec1dc1e69511610b092fa0f207865f16361e6c836c11611b051826c12612305d82ac1e,0x118424c14d2919523a4dd4acb6a5d32d05684b985cc86f5828c24,0x15faaf7c8dabeb5eaad517963ef5ea31bc92a3094560f987c686f44221a510e86b25092748f64195a0ad09826c11,0x2a655238e3189a8775e5a1c97aa26743e8ed476e57e45d8a7c528c701cb232516c07e1ea17d83b83cd2a22d056845f557a8995850adf57017cc7825f10e49825826c1e612305182ec15,0x9080b3cc3e467234915ec7161d0fc84ca41b0dd17c9850adf57017cc7825f131201f5822c16609b079848c14,0x2869437a1ac7c659c5a91065826c11,0xaffd8e441c5f02f858e6b415a117d47825f160f3091826c11,0x280e4a42009232822493135452c2a838089a98c20c138030dd4ca8c23920e305c287745b21c915e88146903b4b4aa66534ade16eea475ba29596fcb282378f008cac745ef2f3179ab2510c31ccc1460911731b985041c3cc01f87823c520c937ca881ba2f92b7d5c05f35842c24be8b415a117d47903c32f8b1b0f3641b611b04d824c1660a3045848c1e,0x15ba2df96f03d662eb1488162962cf127519c26520d90642bc1d10a7b055822c14]
def reasons3 : Array Nat := #[0xb01d8b82cc6062f7d704bcb5ba05144ecbe55c7af416fc1290e205847b03d71eb313915ec763cc01f87822591ea137ca881ba2f90f0cbe21240818e302267013811c00e462da0a797d83b83cd6361e6c8363c860cb049822c1360bb055848c1e,0xafb97be3b662da2ec54229514a11ec5fc8a9442221d6f4c3e3cc01f87825f12a22c216125f45a0ad08beac6c3cdb04d83cc24,0x2a746280eb1232c0c491b01c77ac0d59b31e1796bd545c233548eb74236911d15ea655beb0e851cc76237116851079803f0964a881ba2f92c216125f457aab7d5c02651e08f0c7845f11bc040c58638c0899c04e047003918b6859613f3250b242601140a797d83b83cd26fa92149461220897cc7901071cc31b0f3641b60a3045824c1360f305d82ac24,0xade96e8c485bfb0e86fa37e45f0bf88f61ba1bc305183cc24,0x8f598a6b95,0x9f24f9a7f026b2de96f093a5ba24656fc9262378f018f61420a222ec54229614a31e919a8af467310d64cb3613509fd8f279803f0f0483225c20e15103745f25842c25682b422faae0d7081bc2fa0f0c7845f10819c04e0072316d053cbec1dc1e6b1b0f3641b1e43049822c1360bb055848c1e,0xa2ec2862941dcb1e96fc8af5ba23396f459c5a92f857c0b365ff89fd8ee6f063e040c6f8c751e1853cf3007e1e097c483225c20e17d83b83cd2f91511610b092fa2d056845f51e431b0f3641b60a3045826c1260bb05583cc24,0x25ab02e03e81b486b43b21d10d2873437a209828c13,0x23884a7a5a523491d2d42c55532b07540ac6d5361611828c0c8f68c222a8a44718c0f43c21dd8108af43930296ca8ce440ad7c3c459a3cc01f84b24192fb077079a5f32a22d056845f56361e6c836c13609304582ec15,0x259c4672f8515ebe062faffd8bcc7f20e1e600fc4192a22d056845f56361e6c8362231d11139822c13,0xa64930c9e44c4a27894e8845a4221d6805a55a5aba54c2a4f4eeab7948e9f457829985f245b229a1e18c08720b0a204606c6124e91ecf3007e20c97d83b85f22a22d056845f559b0f35610b092fa31b0f36c1360ab04982ec11,0x1499246561e9265838f01626bde283af30e6ebec5e69cc8b360ed1d71ce510213617521c917087814b0a459028c44689e608325f22a231b0f36bf660a3049826c11,0x140393650060174151c04dee9363801bc923272337c2c7124cc6b5838f008b6b135ef169d798bec5e68a58b3e59b24e818519c8d2457b2088ac26b1131145652b3b62f2cd97ecc0d64031f97bec075f730302f644f1f48e88446ad10e131f5610b095678578a885f42f905702aead20e88f203961ca20e1e6084c25920c8f50bec1dc1e6b1b0f3641b60a305982ac13609304582ec1d,0x2c5a16d053cbec1dc1e6b1b0f3641b608b04d82ec15,0x291a4b7a47c7e45b15ff91bc78cb7e5bfadd16f043561f0b4419e4f0432218d1aa867300b21078641c2f8b1b0b9e4202e989940be0740e60f357c0be12e8af79798bcd2e810651608b42d5816c0e479b3cc106d828c13611b04582ac24,0x4e804dc39faf50ee4bcb175a1257aa8b942190d807e8602ee15613789bd4e1a6bd15ec6a21c31a17fe41c1018f50bec1dc2e798980fac6c02f81d0398be05f097458c41dd2f081c498cc2745822d10e687607d96ac0b60723cd906cf30c1460c3045826c17,0x15fb2f7cc5abee52790dd48e5dc52ba6f137a9b34d791698d42031ea17d83b85cf31301f58d85e1038b09d1608b4439a1d81f65ab02d81c8f3641b3cc321982ac1460c3045826c17,0x25d84a1a1fd23287249321e052c291,0x4e8073f26c9dad00e2d8401976107487f440a1c90f02c54fa27753ea55f163a71535e9bd2ac3221828c12,0x276939f9c44e806ff26c9c5118c8071c2a2bd0065a3468a0b991257f22b1bdc44c3a237928acdf037a635b118ba8bdb135321c8de3c022db21984ec85439a2c10eca2e37da2d01f6a266312f78de65ab51387757986f402d978579a4c603901c4ba0c831e690644b241c3cc01f58d879b20d9099828c18609b055822c1d,0xaff17c046d5f12f756a6bcc1f3af396ca934248a46438092f61a0e4c2c2c6f1829d611243090908e2d12688943ba1bd106872434a26110286b12290984ac41b0ad876ce7e7452a02d056846ef21806251388844441a7060e1660eb0734db242f10088dc2bc1d1609b04982ac1660a304582ec1d,0x23c6572adfd5bcb74573addd828c11,0xb22c8f63c81cb22d915e8ce37790c040223760b3045826c12,0xad9579ca4f5e6291d7baa651da8edd1762946468e310ee8af4392339102c306460fc87dc18c0c4a27078225620da21111069c0b3075839a6d921785783a2b415a11bbc86020111bb055826c1260b3045828c1e,0x510689044c0bf893c47b,0x2b655e7293d798a475eea99476a3b72179bbc86020111bb05582cc11,0x51703ad457b2311a4c8f3ac9cfce8a540217880446e3c860b3049828c11,0x1474a3f11da84c1dca10d5e6b7e4242b796e84d8573addc818c3000b103c0ba5a4467234915e8bb37b8a51922c903809c00de472337c0e305b41131be32387c06ef3cc01f84ac4303768734a8815e0e8ad056845f557cab7d5c05f313d853c2b61db36c8f0c586125450221111069c217880446ec8a03e8f14be24df1e431b0f3641b60a304582cc13609309182ac17,0x291949324b852c18d3e891ed65030523629994c8a47529a1bd138c13,0x2c0d594301d27ac0c48c8ed8fa692645d8a8452c2946478df19267c83f09354e02700391a2485c038b44ba2250ee8af441a1c90d28ce44c22050d6c305bbadd164cb7e235afd88de3c0147324878614f0e09e600fc3c11e297c44e2256376af7d7d24324422220d383d30ad876c48a4262a205983ac1cd36c90bc40223764505783a2b0858497d0790c6c3cd906d826c12608b05582cc1460eb05d848c1e,0x2872440a1dd86038c573a9955bca47577a93c8a0b6537790c07a815b0ed9b6579cbcc5ee913885e20111bb049826c1560b304582ec14,0x532a9864f2a62460e9dd25391ed3e629116222250f0883439090d13088112030c19182371e4304d824c16]
def reasons4 : Array Nat := #[0xa79532a9dd4c327d131288917c929d1068b8121a26026c24061830d54b2ade523ab994b015218022f915e8d21839d648f673f3a295002aa37d57d07087a815b0ed9b6485e20156fab80be6c2664b11284e23a1566ab3159c2371229098a884df1e401f8be2c1360b3091824c1d60a305582ec11,0x9bdcde47ee37c24d85b8b1c52c2c1d48eb1052c9684b3e88148ca1c924c87814b0a4592e4561112ce981a3c022db2557c6bce5f0301d798bfa6062f7489e44e2250e855a2acd6133251682b085a12c242ccacf0af2b30a885f52fa07595a41d10aaab387901cd3cc31b0f3627112b106cdda7c93e717b47a615b0ed9b6485e20111bb22848a4266093055826c1660eb05d828c11,0x116a834000e759,0xa19185e86346aa19d826c23,0x4baab775f12dd17c0b7d5fd0edc76c42f10088dd822c16,0x49b08483a4a10ce7c4224301d398608c5465226115e88345da238f302d34009f24f9c5ed217880446e2443cd850048a426608b05983ac14,0x2bfc5f011b57c4bdd2eaaf30844bce219976479615413d90bc402237608b059828c15,0x13f284cc5283ad64e295cfdaa4737ba93c8706f22f11bbc2866f82378ee46fa2da161adf99341251e1853cbe2430376856c3b66d93e49f38bda07121997644f65bb03581d0f326fb3799bd19325e30399d8879615439f9d14a8042f10088dcf30b7f5ba2ddcba8c9d3cdb055828c1160b304d82ec24,0x9fb593829c64da398f927ce2f690ccbb227b64c978c0e67623cd8f2c2a873f3a2950085e79837790c040223760b3045828c15,0x27ed43f8a7d0e497543c1140744c9f1488a507a815b0ed9b650027c93e717b448842664c978c0e67621e58550e7e7452a010bcdde43010088dd23491e2d632740b60723cd9e6182cc1160a305583ac17,0x9141384a654d78b0c7189b93f29f18fc6ca00998eb54aea4752790e0bc46ef2181f24f9c7b63db81ecbda0712dd81ac0e83cb0aa1e6485e20111b8df584c7985bfadd16ee5d464e9e6d826c1560a304582cc17,0xa91d4b8a5844e8b705bac13,0x29f44ee8b153f27c73f33220fda6f73791be19444561110918bb4c0d603b03089e3a251228ac6f4b7e2378f008b6ca161332796e8b772ea32759322c737da2c0de616645a2898de85e32d5857944e762039816cbc23cb03901c42a8c983fe1fc8f6ca254501f24f6e73f5112210f9c07b3a2a88d1106ed2f69500db269c21788044ac237645091084c2033cc1e640fa3c52f8b1b0f3641b608b04d828c1560b305d83ac24,0x51f48e91eba4197f0bc25f02ef17c4bbf121129923a91a4ba0c4061ac19,0x523a91a25325ac484c055f130117c0c065fc0e3d1e88e947d924d948b6922cabe82a230417f92848f61600f1ad7d832c14,0x51d28ef47f8ef8f74c06151301018cc0557d2bd87563a61d0a2e10f029114ab2956be87e1c5a1dd828c13,0x291a4b5a4746084a523d8a450f03a157b0905804bce600af31806bda6531ed4f8a4d43809c00e462df1c5a1e50ee8af43910f919c8811bcacd960459a11d08e58503cd20c81f8dac54413d9ba481a5f25842c24be8b415a117d55e8bc75e32f287821605828568d74af81e12e056eab760dd97c44e6adf57017cd830c12609b055822c14612307982ec16,0x238b44921dd10687244c2205826c12,0xa4652609441cb2f0cdde45b52c0c2060044c534a2f95dcbbc5238df95bcbbd52cb2315ce49f24f32a116c8af4690c10eb247b1e4055446ec14609b05982ac12,0x26f73791624df08f916da3a54708ef22cac6c8aa3be5eeac1d7f8bcc58aaf8089abce2d42f884c659f0789680894b0456fab804f6c14,0x515e8d045c2ec475aba96462ea99546ef5e3af19794af81399fc8f927ce2f6909452a88143921e0522ca939f9d14a80c260b02c155beae01e98568d7440e37501f8a883a1566ab3159c2371e12e056eab760dd97ccbe26e920697c8790c14609305d82cc13612306182ac1d,0xaa0550ea8c2c40eb97c692714e04d97c08be46222e17f48af1efa3415e6bb11bf0f1d5bcba96462b9d7549192cfa4997ec3c0655a8c947259e44022050e487814b0a459523a13f92b34f9273f5661f38e8aace61317b4a8025611bb29d7bebe41e105807aab81582add47a642556fadd8dd2ae00dd903881a15e2a217ccbe41d10aa8f204ca41b2f881f8dd46d60ad1ae982ac146093059830c1d60bb091826c11,0x116d9be0cbc6f214b9bdc082c14,0x29d94e51f993aa29116221e10e487f3f6b2b48b2bfc5eeaf81798be25e71754ba82c85d51becb74ba91d09bcc48ebb15123264de83991bca004ec48a16131f24e7e4334420f08f9c74521297654448885b997b4a806e913da88cbc65aa5b790bc3c007302d97856e020120d1064796072038974cb9e1546562f1c678bc636b2f2994607d2f8b1b0f367993cc0994836c1360a307582ec1560b3045830c24,0x291d48d16a12a2c0d58aaa7d80eb07540b031644aa1227913945631d6142cd94c289e442221c942ae956f291d5e6a690b60c9d16c8af46712744b241b20c8f355beae0609b05182ac11,0x2beb2832f7ce04bf538011b4e3ebd51940f99796622302af516f4c13,0x1401205502e75f15c9c1ce427fb3801f24e7e7023e51d040485ad285142116a8b44e1a71d1609af46aa6d04b241b20cb051826c11,0x23c65bf98956e8c3a5bc06e9828c24,0x53702ac4d7b2c1374b7457d2dfc7e04005ea988979643f5ea2bd44cac14,0x160790148001ac4dc2e3c558b8238fae34e00c08303a6bce04c0a1f18cb13864ff5afabd0c5263f6599a699643f213510704b241b20c8f3478231718c8f0d826c16609307982ac11,0x9c7ce002ac3810cb11b0501315a2c17c21ac45a2f8080669e5ffadf87e4b746462ddcd30cb4378106c8384191e68e603a25f203e020814235c1a82b7d5c05f35a0ad08bea3c81b70c5c78631d0a7856c396c13608b05182ac12,0x4e0070238f9414558bd430cabd08023e31942fb8c0e6235ef91217ecc13]
def reasons5 : Array Nat := #[0x53dc9dd3fca79c5642ad38f9f246507ca31112c96f4bd4,0x24014dc3030558c0738fb034658b36314b2dd35e7004e19c08c8cb26281b2d9796bd55ba03dc8dab7d31d32c991828e2370fc881028812c906c79a39804102855beae018b8c6478431d0a7856c1163090268d700f835065ab2bc64c1a00cb2c216125f41e0a89945815519085702bc1d12f997c879036e0e5b05182ac12609b07982cc11,0xa7b93ba7f94f48ac855c71f19418896f44095ba2e596fec14,0x48129e95ef27757989ee5e69fe564ac14,0x581cc08202302d6fcb605ba2e2d6f4cba5c12e4080c1ad0d626e05642ae1561c7c6509bb1e332e53847c94d79c00f949c638112c8c8e50507b89647823c31e10f1166c3cd60a305982ac1e,0xa73455840438fb038e00c084e51c08658c0b4eb1400c54b603202f357986975ef11bd6fcb745bc32ed64cb9413509fd970cb56588c747843c30a789944b241b20c8f344b841c1cc056c67807c04102846b835037f9c645dc1ba5a0ad08beab835c206f062e3196578c983401965842c24be83c151328b02aa3210ae05783a25f32f90f206dc1cb60a305982ac12609b079848c11,0x13af9cfcf7e7413da9428f808b515d22c0c168db22d8cb8e0ebff3fb9fec8a07c95782bbcf9472156f12c8e00ae948f9c097c064748d114c048be15ea260cd3a50832098fc27213807d03693489a543b21d13428734d1220883825920d906479a33c2f90db80f835037f9c645dcc14609b04982ac11,0x4e0071f3810cb09fe62920c8f3582ac11,0x4e0071f3810cb0a0262b20c8f3582ac11,0x55deade2282ba57fe69a,0x232c38f98b4e00a4f381291ca06a576460e600f83500e5b055826c12,0x48b6ae65ef2b79798ae75e69410a00c14,0x48b6a585ef291d798a4f5e698b8c5432a38f9c00e04cc2135914567645a660afd9980be05f0b2fd7a8cbe0a90c7c63c2aa65eaf7d796bee5ea913c89c3e9111ab4597831918bb2bc83641c20c8f347305f22f985783a2acf5690f502b607c04102846b8350190857144ca2c1e0ac216125f41e40db83963260d006582aa13c60a305582cc1260c304d83cc11,0x11e1b10d5a2bff1350fa47e488246aa1cd16087665922d01f6c3e2d5902c0b859e46922057c08af4392f8516c877639b0a055a2ac1551c14002cc33250211682adf1e08c0d684ae037f81f0f58acf3d51e9ca885f52f997c8e3236e1a80cf05dc15c5690f2039641c132906c832c1360c305182cc1260f309182ac11,0x15bf100c7861ac613a3610e6b7445821d96f0bde45a03ec558c3e5e616ac0024205e6817093a0cf33c19ccce80c9432218cf5654a43398044ca1ce0a606d9826c1460c3045846c15,0x4a6c0355281c1148e70052b9c746fa3165bfa4fd6e89195bc02a52880e60681b4d842c14,0x11beadfd4aeb74523addd49c1d40aa3051822c15,0xae5d746b9f1c0258d1e22fe23e294148ea691ca11b58a8b575af2d056884954432211146b785bbadd16fe37860a3089822c1e,0x54a047c5238bf94ae8be1beb3211d290257e2b7d5c453648d1d0d23e73f2591d640c0cc6369899409c0c945b331d826c14,0x271c3800d60e08ac12972fad7bebf51d029b9490ab7524aae08fc48017f22911528841b4a21c87ec16,0xa47c96691a5f5b3217be8e95faa408840afc56fab88926886442228c86a4a1030332875646d5eaaf2d7a8cc966389946f004e064a2d9170c11611304d83cc14,0x271c1ab9c0157e70455b94a1570be12402f805fcbff45f0eb46fcc12,0x48fca4917f2920cb0a6c,0x2b555a0ae7568cb9724d2e8d23838048d23c52c8c4a027032493a8e94832cc439c46d5c92e09716b2b,0xa9d54903575249c708fcc12,0x1666332d1702f708a106c8381ce457a33893ac11,0x5536455540aff952444e111a5394563835af289816cb415138c1408eb4458191f0bf4adf5282b897c053648d2f84e8691f11e1cfc9644a33ac818198c07e523a95c30638c43ba1c910249d609b04982ac14,0x1524a9208fca740238eac16c8b85160bdd44c9c2515913915e8ce4d7a70c13003f0c18e310ee872440b051826c12,0xb34598e1ce,0x2a275131b6d4563ad1d122e10f0c15,0x139f9dcce8635739d94d890473252829700927335238c694ca94953c1099824c1d,0x548ea5953322ac60a047]
def reasons6 : Array Nat := #[0x2abf55b8d5d57071c2403358e007042942f857c06ce5ff89a88a0cd5524292415a91944203801520f84a2221c1a038c43ba1c910249d3698739824c13,0x154925395023835af2a6c16cb41182811d68847c2fd294149ca4753291548a0bfe5ffaf80a6c91a5f09d0d23e23c39f92c8946759030335c8a62234e10bdd9a8cd35ea2f2d7aacd266810702a807e4d7a70c13003f2382308718877439220515e8ce24e9bc0836c136093045828c15,0x259448e2c35234b084b233398942331be8df917c43e17f33346f004e0649274dca6c825088e999e7003821499828c1e,0x249a48e2d19234b414b4ad6952abec,0x23884a7a5a523491c2ca2c35610b2b66d2a6551ca815efaa6d7dc455227888d81ea2b669336544c303516063c17665f182811d99e7006041c118144a13671498d9023a11cb360d8c27b12c906c39c07e23801381928c21c621dd0e4881457a33893a419609b049822c14,0x2b745bfade86fa8a945f0de1828c1e,0x9c70e003583822abca5ac16,0x138e1c006ae704555149d79abcc5ef11bd6fcb745bc3375504a8323f8bf99b8884443839839c4651bd3049828c21,0x247c5280bf948e96361b91204d4b2e5842c2c92849344322111464e55bc2ddd6e8b7e237af7979891a5e6a47c4764b225112840c0cde17b84506f441b20e0de115e8ce027032493a4656113045828c1e,0x144f29853c8a474eea95d3e6c13,0x1364b02d79ac085e630397bc45422da9994b0c14,0x48b6bde4fa2f313babcd4f226413249864c4126d68eb415aca2794b8a61523b3857ecbeb5ef8be57dc8782278e88446a2b5130c0d45818f05da2ac600305023906c39c04e064a308718877457a3390f2872440927510888760a304d824c11,0x138e8c50e00b7e38211bc0666da298289d44c8cd515b085828c15,0x9c70e003573822aa8a4ebcd5e62f788b69f417ca1e0744ce35ba27756f09f966eaa0950647f671039813841b0e700fd0e4881457a33893a4656093051842c11,0xac21616b2e24a2fd910cbdf4422fb913a44f52ca97119aa471c18c514cc0b60220c1408e04e064a3087188774392205826c12,0x23572412ab54b89f5523a7754b0bf64fa04617be2f95f721e089e3a2515a899504a2854191f08fece5538a9208b646f524af7929abcc299246979a74348f88ece7e4b22511d6494206067221e59be46520d81f813003f23822bd19c38c43ba1c910249d6093051826c11,0x4932b0d48e2c21234cce4b20bf999aa2b1d62899170a2c17b997d384047227b33d818464380301c8b628e38230348b02822509498d906c711d33999b69af027270d15e0c904c233807e49d2381b1883227b12c906c0fc378609b079828c11,0x1369ade17a8b745e5adf97aa3b91da850cde0c14,0x246d5faaf557bebcb5f5af515826d3,0x4bce7cc5711f255be7fe58020606b2c14,0x115d9d84ffc73f3e49d0cf985362f3a94148ea5f67520710348024050d953e634a4eeadfd3cab74563ade086ace921c13197fe6f45f01bcc110be121029f4df60bc55fa9dc16c19355ba9205863861c1aae14927a63d29524a8e29445db3a01520ed07303404ca1ce03f3051826c1160b3049844c21,0x54eea481c1a924f4a54714a22ed9d04202cab0f84cac12609b045842c14,0xad79682b8a5a22e08bf4b8f5282558776a4748d2ff986e91f0ea163d7c0bc42d8ade56ee8865f0aef17a8b7444208f177cbcb5bf228cc6ebd51dcb3a076a14345d8a445280021018738de041b609b089822c14,0x59d481c40120286caa571beadfd6e8b7752d297d828c11,0x46ca80a4f9a00869481a5bfa774ec2b744f28aed6f07e33ff1fbce7e7c93a19f30a6c5e7528291d9dcac70c9b051826c21,0x57d6bdf267afd4f9846d3e4af54fdebcb1ee90d57a8cef21c13197fe6f45f01bcd7c242053e9bed57e4ed53baadd4902c31c1aae14927a63d29524a8e545676b3b19d62a916783f4f505ab14d0a8454c8c2466a34c83820313287382ea37a1bc845071811337b9bc8df02da662b31083241b610b045828c136093089846c18,0x4772b7e476add11d2b77484213d0a2c11,0x11c39c514be6ff5239c454a07693b69cfce804dc424a10d9e28c65802c0d5beae22f39bc118ac14,0x4b20beb5712f7d5bebf558011b486cc14,0xa97d48e3875282c00f4a54556f8a515c4cf22f3af51796bd5679a3288705e35ff9f317c07c92102f84fe259e2ce231519c8af67815fcdee6f237c0b686f441c10189944b23cd662b31083241b60a304d822c15,0x476ea703628e899a8878,0x156fabf95c43b72f3affcf98be03e4af84fe259c43fa2050e4cf5524292529a91a48f96c57a8bcb5ea8ed517629114a106c838426609304d83ac11]
def reasons7 : Array Nat := #[0x276140d1c250046ff4051c386ca34d4f9a7e93ba9e553d9ffcec819a3e49cfd9de7cc3a181c4bc65322f0a8a144ea261618a854569c2480088c4884262ba00e935e9b62a6064d4fa34a53a060d58ec14609b05582cc1d,0x8d393fe7b84ee9ed53ca7c13f19ff8f927cc2f3a94148ea6553c1099826c1d,0x13e49fc4f989022f1a3a5450cf75130d254569c222833e158ea77132a6bd36c54c0c9a9f5828c13,0x4f987c92f19fc14502a151303a119aa2b1b211397aabcb21faf519f2a7421c060d7fe35a5f033a416ebe121015d157ea7755ba92070c38355c2924f4c7a52a4951ca8a03a67b0aa41fa57f2d58a7c54c8c9468a34c838203102099484c2590e7331483241b0e105399e814c0db33107a85f60ee0f35828c1160b3049844c1360c305d82ac1d,0xa94148e5455328a4471887843ba1c90feafe2280e89456a26513ac0d5beae22f3af51796bd5679a31409804f46531a0bc6bff4581f317c08b53e490817c25ad3f89678b38060467234915ecfa0a733d083820313290984b214c0db0f50bec1dc1e6b31598841920db04d82ac14608b05982ec1d,0x934961a846584210d65684e5c58d7c832c11,0x2bec5ad2cad682b085a32c34bfe657524a9214d8cfc5c6ae1d70470b5c79bfc776bdf38bb03d7dc02a1da8ed85d814312c87380fc5cf36708e5810c0a3641654474419609b089822c21,0x153aa920706a493d2951d824c13,0xac2161ab3732ba89d492a2652428ad4e037a67e8a8519a3a21db8ed50f08bb1488a519fc8af43909fd19c88137296699f625c20e01f86f0cc56621064836c156093079822c13,0x4c00a835a3aa09682aa75aca4e96f07f04519f251087cc44313389f4a502fcac2ce16b082ea2cb96f4b7748ca91d6e8925532adf477e46e232b04d844c11,0xb02181cc0b1dd13416fc1d95ba2e1d6f0c14,0xaddd6e8b2e5bf2c208deb0b5ef1341798bec5e6afd9822c14,0x2b8e5c10ee1a022812cb1b24476d020ec133839cc21,0x4d92c0b5e6b021798c0e5ef0ee8780b7e4932dd1232b7849b876039cc14,0x4780bde4932f31232bcd49d2a98fe0c14,0x2c0e6040ee9816b7e364add1716b7a682ae097203bc0a32ac954ec14,0xadf96e83ba5bc2ff56b2be05a0af8d68e1ed3002a0d504d060f50795a087ef3e49f300aad03385b119a00bf65f59bfd7be7175f700a876c2ec0a1a2ec52c29114a8a508361ce2328a8519ac14609b085844c11,0x12671f314a07c95239fbd4b4b785bbadd16fc46f5ef1bd17986f35e6aabcdf6aaa5410b0c70c3835419e98f4a5482a2b41c0322cf3d40a685428c2466896483641912e9075988465610b045828c1360b3049844c23,0x55beae2580163c86e8ca5f7178d7be7cc5fb1f258867f1462a33915ed082bf9bdcde402737c0e305b411308a0de46f637a10189646f0cc5662106483646567fb05183cc11,0x15712b7cd4ab03514289d828c15,0x2b08585acc09a0943385a46591092622b0f014aabde523af314b2bec5e695d0b3e59b37f8a5d0f487f4409c5d17c8721748df50f02241d128ad45ca26685178c4b2419468909852c8b8148afd97bebee1db22ec528c14609308983ac11,0xaa0955aa834a09801232b474932d04780b6136d28b144ea265158e890f08724409fc4f927cc685afd97bebee1db22ec52c29114a106c832c1360a3055824c11,0x22a33dd2500f6a9193e0a504ffc7f1,0x137d9bcc58e6f42af93393eaa504eea91d3e8a5804b02d0a8ac13,0x26f337d9bd19124c622b1f0d4aaaff581a91d5bea5057101f5826c14,0x53ba9f54fa157c58a2c7,0x2d0f1c29ed545c7ba5130a8da144ce687178ca8a3c01a4a9c48de6f43799beda2045b5ef2f3179aaaa5412a0ca909c54d7a6d8a981931c1a9f5490a492a3b051826c12,0x13b09f08e7e7b53849d0cf746ff2990a8ce1ca284a00d3144c91953ca8b9282d0d3ff1fc4f927cc688b44155abf65efafb889e3624e10d254e245b237a7157bc9af5e626d979a1a52a62aa94fa1935412920706a835249ea0f4c7a52a4151ca8a03a68615fc53e8c946890984b23d42fb077079acc5662106483646567fb425828c18609b049846c22608b05d82ac1d,0x4e8073f26c9da500e7114019bfd05c7144a18e15660aff43fa4650e492643c0a58522c14,0x4b46d111c29ea0f4c7a501d344c8aca55523a93cb0c8c6581ac215beb0b5711644b1e57f37b9bc8df0c6b2cfafb17ecbdf5f7113c744362515a8b944c8ca6850f008b646f2f1af78f98bcc3e4af34fe259b46722bda24d0923290984b23cd662b31083241b67fb08d844c1360ab051822c1d,0x8ed98188bb603a2bc528c0d46733f8d8e59a68a33fd9ce37c66289648364196621e5d95cc11,0x29f34ee8cd53d87203ae8ab13709af4de9c00fee73f3811f24e820253e51438964c22]
def reasons8 : Array Nat := #[0x2bf55ef91b57d6bd53402f2c86abd4,0x405ec1f,0x4072c1f,0x4074c13,0x4076c13,0x40b4c20,0x40d4c20,0x40f2c20,0x40f8c13,0x40fac13,0x40fcc13,0x40fec13,0x4100c13,0x4104c13,0x4106c13,0x4108c13,0x410ac13,0x410cc13,0x410ec13,0x4110c13,0x4112c13,0x4114c13,0x414ac15,0x414cc15,0x415cc21,0x4186c21,0x41c8c11,0x41cac21,0x41ccc21,0x41cec21,0x41d8c12,0x41eac16]
def reasons9 : Array Nat := #[0x41f2c17,0x41f6c18,0x4202c14,0x4216c15,0x4218c15,0x4222c22,0x4246c22,0x4256c22,0x4258c22,0x425ac22,0x425cc22,0x425ec1e,0x4260c1e,0x426ec12,0x4276c17,0x427ac19,0x4294c23,0x4296c15,0x4298c15,0x42a6c15,0x42a8c15,0x42b4c15,0x42b6c15,0x42b8c15,0x42bac15,0x42bec15,0x42eac23,0x42ecc23,0x42eec23,0x42f0c23,0x42f2c23,0x42f4c23]
def reasons10 : Array Nat := #[0x42f8c1e,0x42fac1e,0x431cc12,0x431ec12,0x4320c12,0x433cc16,0x433ec16,0x4340c16,0x4346c17,0x4348c17,0x434ac18,0x4368c14,0x436cc11,0x4370c24,0x4372c24,0x4374c24,0x4376c24,0x4378c24,0x437ac24,0x437cc1e,0x4396c12,0x43b6c17,0x43b8c17,0x43bac18,0x43bcc18,0x43f6c14,0x43f8c14,0x4400c11,0x4402c11,0x4404c11,0x4406c11,0x440ac11]
def reasons11 : Array Nat := #[0x440cc1d,0x440ec1d,0x4410c1d,0x4412c16,0x4414c16,0x4416c16,0x4420c17,0x4422c18,0x4424c19,0x4462c14,0x4464c14,0x4466c14,0x446ac12,0x446cc16,0x446ec16,0x4470c16,0x4488c16,0x448ac16,0x4496c16,0x4498c16,0x449ac16,0x449cc16,0x449ec16,0x44a0c14,0x44a2c14,0x44a4c17,0x44a6c17,0x44a8c18,0x44aac18,0x44c8c14,0x44cac14,0x44ccc14]
def reasons12 : Array Nat := #[0x44e4c14,0x44e6c14,0x44e8c14,0x44f4c14,0x44f6c14,0x450cc14,0x450ec14,0x4510c14,0x4512c14,0x4570c15,0x457ec1e,0x4582c12,0x459cc15,0x45aec12,0x45b2c15,0x45c8c1e,0x45dcc15,0x45dec15,0x45e0c1e,0x45fac15,0x4624c1e,0x462ec12,0x4632c16,0x4638c15,0x465ec1e,0x466cc12,0x4672c16,0x4678c15,0x467ac15,0x467cc15,0x467ec1e,0x4682c12]
def reasons13 : Array Nat := #[0x4690c1e,0x4696c12,0x46a0c15,0x46a2c15,0x46a4c15,0x46acc1e,0x46aec12,0x46b0c16,0x46ccc16,0x46cec16,0x46dcc15,0x46dec15,0x46e0c15,0x46e2c15,0x46e4c15,0x46f0c1e,0x4706c12,0x470cc16,0x4730c12,0x475ec16,0x4760c16,0x4782c1e,0x4790c12,0x4796c16,0x479ac15,0x479cc15,0x479ec15,0x47a0c15,0x47a2c15,0x47a4c15,0x47e8c16,0x47eac16]
def reasons14 : Array Nat := #[0x481ac16,0x481cc16,0x4832c11,0x4836c11,0x4838c11,0x483ac11,0x483cc11,0x483ec11,0x4840c11,0x4842c11,0x4844c11,0x4846c11,0x4848c11,0x484ac1d,0x484cc1d,0x484ec1d,0x4850c1d,0x4852c1d,0x4854c1d,0x4856c1d,0x4858c1d,0x485ac1d,0x485cc1d,0x485ec16,0x4860c16,0x4862c16,0x4864c16,0x48b8c16,0x48bac16,0x48bcc16,0x48bec16,0x48e0c13]
def reasons15 : Array Nat := #[0x48e2c13,0x48e4c13,0x48e6c13,0x48e8c13,0x48eac13,0x48ecc13,0x48f0c22,0x4938c21,0x496ac14,0x49a6c20,0x49b2c14,0x49bac14,0x49bec13,0x49c0c13,0x49c2c13,0x9389846c13,0x49c6c13,0x49c8c13,0x49fac14,0x4a10c14,0x4a14c14,0x4a1ec14,0x4a24c22,0x4a36c14,0x4a42c14,0x4a46c14,0x4a5ec19,0x4a60c14,0x4a64c14,0x4a6ec14,0x94e9828c1f,0x4a76c14]
def reasons16 : Array Nat := #[0x4a80c14,0x4a82c14,0x4a86c14,0x4a88c13,0x4a8ac13,0x4a8cc13,0x4a8ec13,0x4a90c13,0x4a92c13,0x4a96c13,0x4a9ac13,0x4a9cc13,0x4a9ec13,0x4aa0c13,0x4aa2c13,0x4aa4c13,0x4aa6c13,0x4aa8c13,0x4aaac13,0x4aacc13,0x4aaec13,0x4ab8c22,0x4abac22,0x4abcc22,0x4ac6c24,0x4ae2c23,0x4af6c14,0x4b24c14,0x4b2ec21,0x4b30c21,0x4b32c21,0x4b56c14]
def reasons17 : Array Nat := #[0x4b5ac14,0x4b64c14,0x4b86c14,0x4b96c14,0x4b98c14,0x4b9ac14,0x4bc0c19,0x4bc6c14,0x4bd0c14,0x4bd4c14,0x4bdac14,0x4bdcc14,0x4be0c14,0x97c5848c13,0x4be4c13,0x4be6c13,0x4be8c13,0x4beac13,0x4becc13,0x4beec13,0x4bf0c13,0x4bf2c13,0x4bf4c13,0x4bf6c13,0x4bf8c13,0x4bfac13,0x4bfcc13,0x4bfec13,0x4c00c13,0x9805826c23,0x9809826c23,0x980d826c23]
def reasons18 : Array Nat := #[0x9811826c23,0x4c0ac13,0x4c0cc13,0x4c0ec13,0x4c10c13,0x4c16c13,0x4c18c13,0x4c1ac13,0x4c1cc13,0x4c1ec13,0x4c20c13,0x4c22c13,0x4c24c13,0x4c26c13,0x9851838c13,0x4c2ac13,0x4c2cc13,0x4c2ec13,0x4c30c13,0x4c34c13,0x4c36c13,0x4c38c13,0x4c3ac13,0x4c3cc13,0x4c3ec13,0x9881828c13,0x4c42c13,0x4c66c14,0x4c6ac22,0x4c6cc22,0x4c6ec22,0x4c7cc14]
def reasons19 : Array Nat := #[0x4c92c19,0x4c94c14,0x4c98c14,0x4c9ac14,0x4ca8c14,0x4cd0c19,0x4cd6c14,0x4cdec14,0x4d04c14,0x4d08c19,0x4d0ac14,0x4d0ec14,0x4d1ac14,0x4d22c14,0x4d2ac14,0x4d32c14,0x9a6d828c18,0x4d38c14,0x4d3ac14,0x4d3ec14,0x4d40c14,0x4d46c14,0x9aa9828c18,0x4d56c14,0x4d58c14,0x4d64c14,0x4d6ac14,0x4d70c14,0x9ae9828c18,0x4d76c19,0x4d78c14,0x4d7ac14]
def reasons20 : Array Nat := #[0x4d80c14,0x4d84c14,0x4d88c14,0x4d94c14,0x4da2c14,0x4da8c14,0x9b59828c18,0x4daec19,0x4db0c1a,0x4db2c14,0x4db4c14,0x4dbac14,0x4dbcc14,0x4dc4c14,0x4dc6c14,0x4dccc14,0x9ba5828c17,0x9ba9828c18,0x4dd6c18,0x4dd8c19,0x4ddac14,0x4de0c14,0x4de2c14,0x4df6c13,0x4e18c20,0x4e24c21,0x4e2ec22,0x4e34c23,0x4e3ac21,0x4e40c22,0x4e44c22,0x4e56c15]
def reasons21 : Array Nat := #[0x4e60c13,0x4ea8c1f,0x4ec8c13,0x4ee0c22,0x4f0ac13,0x4f3ec21,0x4f44c22,0x4f48c23,0x4f4ac13,0x4f4cc22,0x4f50c23,0x4f52c24,0x4f56c23,0x4f58c24,0x4f66c15,0x4f68c13,0x4f8ac12,0x4fbcc20,0x4fc6c13,0x4fdec21,0x4ff0c22,0x503ec20,0x5046c13,0x507ac13,0x509ac21,0x50cac22,0xa19d826c23,0x50dcc15,0x50dec13,0x50e0c13,0x50eec13,0x5102c12]
def reasons22 : Array Nat := #[0x5104c13,0x5112c13,0x512ac21,0x5136c13,0x5138c13,0x513ac13,0x513cc13,0x513ec13,0x5146c22,0x5150c23,0x516cc13,0x5196c21,0x51a4c16,0x51a6c18,0x51a8c13,0x51aac13,0x51acc13,0x51aec13,0x51b0c13,0x51b2c13,0x51bac22,0x5216c13,0x5218c13,0x521ac13,0x521cc13,0x5220c22,0x5226c23,0x5242c13,0x529ac13,0x529cc13,0x529ec13,0x52a0c13]
def reasons23 : Array Nat := #[0x52a2c13,0x52a4c13,0x52a6c13,0x52bec14,0x52dcc14,0x52eec14,0x5302c14,0x5304c19,0x5306c14,0x530ac14,0x534ac12,0x5352c22,0x535cc17,0x538cc16,0x53b6c19,0x5404c14,0x540ec14,0x5418c18,0x541ac14,0x541cc14,0x542cc14,0x5446c15,0x544ec15,0x5452c23,0x545ec16,0x5460c18,0x5466c15,0x5480c19,0x549ec15,0x54d2c14,0x54d6c14,0x54e8c14]
def reasons24 : Array Nat := #[0x54f6c14,0x54f8c19,0x54fac14,0x54fec14,0x5500c14,0x550ec15,0x5528c1b,0x556cc14,0x5590c14,0x55a6c16,0x55aac24,0x55b6c19,0x55d6c1a,0x55f4c14,0x5600c14,0x5602c19,0x5606c14,0x560ac14,0x560cc14,0x562ec1b,0x5668c19,0x566ac1a,0x567ec14,0x5692c1c,0x56d6c14,0x56e0c11,0x56eec11,0x56fec14,0x5702c14,0x570cc11,0x572cc14,0x575cc16]
def reasons25 : Array Nat := #[0x575ec14,0x5762c14,0x5770c16,0x5776c14,0x5790c19,0xaf29828c18,0x579ec18,0x57a0c19,0x57a2c1a,0x57b2c17,0x57b4c18,0x57b8c19,0x57bcc14,0x57c8c18,0x57cac19,0x57ccc1a,0x57cec1b,0x57f0c19,0x57f2c1a,0x581cc14,0x29af4da26f47e47f768b1f24f944b2,0x4e142b937fbaf8e2a7963b79e84654f4b39f9d04a1cd6e,0x26fd37e0cd4dfc9584b78ab07e4ee977322c116a91a07f247de984025be8fa5a46f32,0xa68ccfa9a12282689392f4d1e33cc96e8b783461b4da2ebff5f026c1bbebe1740a6c419c4f033c19cccea0c873d2191b6c095431b975d86d23768b951a78d956f28739a92d63,0x24b23e5247cf9291a765a5c16f0f31,0x250e3a0a47ce7e91a3b1a5cd03a81c401205075aa57523a940e167f34001a3019c1ce,0x1401202d028efd1d68f312ca973,0x50308023ff2051b8e2e952f9c51d62a4737fa941ea07f33e49f2896491f48d3d446faf325ba3d3c56443837d2ffcde6be017f1a30deabe1740811819c4f033a8320148dda6edb5d5a966d30e70c742282da,0x5746b971c02e7d2cc96317f11f14a0a4778a0e508dac545abad79234b4148fad10a1c49502a00886142d208abc91cecd816e32b7d5c41d4,0x518c8af247a2f8f3c2fe3cb0118f40d25,0xa47d23450e4b39d0460273f23e1db54a0a4752d371dea837d7a9a4dd232942690b6b1aa231d16d0bdc228df66983c9d5beae2,0x1528291c8f8a5717f333117c8b8]
def reasons26 : Array Nat := #[0x2bff5f010e17c2a5f330a91c602f131c39210d0cf25460231918a8af7ab064db8ef541bebcc96e8f316f0bd55aa0f2756fab89bb4ddb6bab485aa231d17b8451becf52,0x1563aadd25cab848c9d5c90093f17f333117c8b8,0x501880277fa0512343ad48e295cb28a473cf0ac94b879638f1fd0f40dc74558c04e586e0460232915ef5818b0df5e64b7478cade0e4c7003ad2921dbe7283821cfd4927c944200d806a74328f1f3110c5360fc979cd18f577a9009c5ee2da08a0c75aa2dda6edb485a380ef6d637d8da61ce,0x54caa471c62940fec7f3,0x4f7c7b519a9eed1708d1,0x24b23e5247cf9291a40025fcf867bb,0x52e091a6f0a47cd0c5b17899f2948e7c9532bd6871838b3deb621bca0c8,0x4e6473439b0ced2ea95c,0x233b4ff9cd13ba7324f61cf0eba774,0x15328c1148ed2852cbd792e091a48f9438e8273f7afb9745543207ae9ed5eb832933e9141456a2e5ffa8997c0f0d3462f85d0204606713c0cea0c80523769bb6de56a58738c4cd20,0x2a92540bbd1536dc722aa59d7fcde15f02d956bc91a1828c057c2b4148f91f03ceb442d8a94092a054523a4d126e933461299523238c457a525daa8c618d21c891e05e43f8c2c198afe6f2bc9d5beae2,0x4f403853cb2bfcf3c30b,0x557eab76deaae008c480,0xa2bd18c8c22478e31ec47bd,0x49e68c6388a2bcdfeee13840c9c554f64182bd8db6064117d2999e289c55239ed535ea503de26f5c9a4a9315879d7c2d385f01a797fe4507b0914c89c223515a8b944cf276852b7c3e2ae26f2b73c4b8ddb69034841dedac6ecbab1bb4df6,0x2ac755ba4b95707572401e74f2c91975ea4fc66a3ad,0x11591c21d7a6ff3cb1c3cf3a767396230115e8b87b336c114c2f717d270938a9af4db3b751566db18b28c5458f0d78b2898308a2b6edb765e32dda,0x558eab74972ae0eae480,0x523491c4bf9268f7679e3da9e58f7a7a0,0x139b9cc92fe73448d0ced2389ff27f2774e229f937f9d78e102aa7b48e314caa4752e3b71b8e8ab180bda1b608a648c8be9292a78505a9214926573b5b6b063475b07a36b5b0ede5,0xa99948e30552ca30915638c180bb55ec6a2e4392f8515ea264402f8118cf0d6b71b397fe6db1351141ed4453111bd9ce4ca484ef1ca0e7ea494f0221006c74332b98d01a88860fd14d83f268c7b2bd81eb26d314237944b8ddb0e73765a40d211ea3925adadcf68e3ab1bb4df6,0x4f927ca76592cc564beb37d2f7d23e6f35fab45d2346f56efa5c09e06786ca8739bc2261236af55796bd4,0xae7d72e9635d1a46870091f47892cd1d2beb47baf7d6ae48f58cafd4f94b41186377cf922fe5a23c955f8b073f991f1c9aadf5900f755c4d216e337844c231d,0x57d6bdf27dafd4deaddf3799990df4dc71591e81d7a7963cf124d10c8844548bf8602d51,0x59d24356efbb7d4ee884524221956edbe6dea924926ab802311f80844807b73db5ed82f708a0c75b2a1ce690b7d9b8c43f236af55796bd4,0xb9b5372a9d73eaa04fa0a973e426d96d27df4d7ad05b429c25a300385ee4bb7291dc5148a496d7a921d7af173cb0c08f3ad9b,0x45ee9c245c26bd15e3ab4db2301e2cf19524292490847e,0x27d63e439b4fbea9d6d0ada5d5eb4137fad18e1ae057292a0514ca4954bb6c1490322034bc5dee03027b8a2addba88439fa218e86e8270987b9450e4b5902c1dcbab185163c3544c184515bdbc89c46d21b2f5579643f1fc2f51ed6ddc6bab765b9ed9b12cb769a42df6,0x51e28e91c023ed746b69,0x2f541beacdd72446d7b9ae5d704b9d5c5ad55656b415842d1961a49a24c924cf3c7963d0371ccbe43e1808bf999a31d6a8b718ce61e348e24692f8ccf3801c089fedac,0x1182aa6d184a811c62a39daa8af5ad21c9194bec4402cf5656f2b5a0ac217be4555a32c357dcc0f24d1264926580227913844679e5159e5944ce5f3d028b1b8edda0e708e8ce61e3,0x121f2da5ee044e23690d910873f59ea218e86b415843a09c261ee5a32c35450e5232ba899492a2e5243998602a750c9997deeaddc6bab794d8cd9b690b7d9c961e3]
def reasons27 : Array Nat := #[0x8c91daaa9b4392a05100a95795acad610b0d27f13c4e2245537fb03ce1044e111b6c145663f7332899a4832151636f5ab4673,0x9f58f90e6d3efaa7487cb69236b68567aeaf5a0ac20dfe1ee5a32c3550270d5143815ca465754b98fd44ca4919136c145ca4873301a4640a750c99a9deee2aa7bb3dd199e91c6041c01234c0a381392d2f869327f878dee4f4e6ee3795b9e25c6ed9b19b362596ed3484c4cd206623765b58dad,0x4f927ca3fbb8dd37a8b5740a2c135e86a774a6e10d22ac769bb0c4b2dcf,0x11c3a5a1e4a91a56fa47d5c45b13462f517964385eaaffd9e67ca5f022181a27c96efaf8510804d3ff1990cc28ab2e39bddb8e6f238a1be05b4f791580aec00000339a8bcce6401d69402e006073a0593545b2add91520a94542d1c6d4bac8dfe705,0x48a069e33eb4e134687643226850e68634d13b5dcb6ed1,0x13e516c4f92bd448fa00179691a15f2f552fe67d2271141456bff5132f81e1a0085f0ba049e06750643769bb6de5,0x17412219a1488451322a9456220,0x57c0be15ff96088a08c657f3c9dbb4ddb,0x297f48d11412386e02ca23283f268c5712b7defcdcf12e376d15e8d1,0xbc654908c05249faccae7c90fc9f303e2e3e68528c452ea267bea8adefe2596ed0971bb6d21457a34453a0cc,0x2e1d5248a454908a478ba21017a8860233a0852ea28471b92d160ae251322c95bea2b7193c9489c3de21b39397aa1da5e590e087ebd413fbe001a229d7be37944b225c1520a95b4ceb137f9c15ef4f7818ab471a2a6266903311bb279765735d5bb6dda,0x15a32d05ca4b6954487b9502a2854528985cea2b46f91388da8b059ba2c9610e3258687a087c59446318e1238580148a469c9629d67f25f03c66737c0bde9b4c8af758a344dfe2a4382bde1bb6d756f2b73cd8cd9b12cb768c4cd206621e5d95cdd96d60c55a38d15,0x4dfa6fc1991bf91be8e65c822c055c40645a3be5deceff,0x145a22c1c148e60121bf8e046fc3801bf5d682ae4f4a7753ea7fb68e8cc53849af4de9fdcf927ca259247d234f835c12e1cd027a15f61e597be67a75f0c91e8a26a1a006207da3c32372df96fab745bc3b0dca8d496b193c0cfe1ce74083208de4097a1af3179a674,0xbd3d6e82b237d2df822831d1bd3e108def436911bcd7982fe37aaf3408c67f27819d0148d4b0e71899a40dac,0x579a6605e6371de867a02379e59ec479e,0x1224258d65c91a584247d6164b279892500a8b744433cc910837d66e22f915e8c6247be19e4e4656e33b450c6864,0x93e910c6f54421bcd1566fa6e38ac8f40ebd,0x246f5bf3a896e88ca5bd22bd152cdc442221892679e3cb3e215c4adf7c38c045fcd51232b7186f431d08a3b450c6864,0x1249a2194a0884523bb7d4b4b78798add16fc46f7a1af3179aaaa66eaa09b7aa8302311f08fe0427c48bdc22837a768a18d0c8f852328739a42df6,0x50c6ed14323dd0ce6f8a1f49b19b36d21,0x115d1c29d7c6ff3cb1c54f4276f3fb9cfcf927413e5382c9648b548fa2c12348e877f26913468766db26850e6e5d72e2689daed3c,0x125a2628f949863e4a658ff69ea4faa7753e82b43df1ed4f769801e523a11602b645a2569dfe08e,0x139f9d8ce8270b7059bfd16a714458371d1d07fe3e21f0cf827b53df0ad0230a58523a940fe68003e49f2896491f48d3e34df4d4b3133481adc6f337a93c18d6a2e5133c35d020c8,0x54b2a4772ea96064031f,0x26ff38a1c2db8e4c93ff1f10f827b53df0ad13e89dd4fa9fed0002b53e4a714f949af25927001c46320f2be38df4f8f635be30878d7633d2fb17ecbdf5f7113c74445b237918d456a2e7a1a898de6bcc786b5b9d046f5232af35d020ce27819ccce80c86f28738c4cd20,0x13ce9e58e58ebd4600cc515e9c2466a6bc6289b6538bc65490a4976ea2adca288439307e510c46f39407c5d04ea17093429462a2c786a8994562596ed37644b8ddb,0x14f1a77531ee5d21e27d130ca596bb116d314b2e63012d1682bec584014d6881e658581bdc9ae4c528291d9c2161182a3087182f976abd6d0e48af440231860048f7c3be18602de512cb765c92d6d6e7b7d97ecd6e6da3c9d5beae2,0x916d4b0f4308c2f305f2bcd43c2aa90e4a4754121e9b7aa5054181188f847f,0x2b0b7262c214a0b2e523be3d4b031f,0xa2bd18cee12790c9ce22f1437fa91ce10a616d8399cc80bcd5e63d0c8b6f941908aa9a48f92180be4d45cf105133c9da14adf0f8ab89bcadd96e7b485beced1431a1908cabf6,0x926d310b474c32d0533eb59]
def reasons28 : Array Nat := #[0x27be3da8ad0f7871e3ad1c00e7e7043a180cdc26e11465220115e87245f21e460011852c291d4b8f9677f3b7123488448e22189324932479e78f2c7a0768a18d0c81f9,0x29dd4faa7d0ff62b415a9f24df4ebd3e51bccf2c4b237a9e781c44fa249a2191086654558464602dc7,0x53e82b44ee9c213ee33875ea71555c7964d79bfd50479d4db1c3d5068ab3fa9d9dca68843e49cfd68e8863e61d0d682e8271f384c8acb6768508988a2a2653c28b9f301936e3be5c8b646f0e70c0dac2f195242925ca21f9,0x2305670a30948e8af52e2319f2c48f3cf0fccf2c5b47cb9e807184546e39ef5e946603dab0206027bc605a8b895069411da89979af0d69c2f31d42e897a1be65bca1ce077888c74437d1123b450c68645fb2f7d7dc44f,0x53ea9dd45327d05f42f922da715eb6f434d7a2bd7989b64602f35dba484556aaa91081935412219b7aa8324981188fe042,0x26466d80be9f1e7084e2a8b8dfe9af5131c45380d0a27d3a0910c88476ea98548ea5812cb764c64d201550c7dda28634320c85ac2f195242925ca21f9,0x12792318e228af37fbb84e103276d83c50c80a4717d298538ae674d7af3537abcc750bd0c8b6f9c1908aa9f34f9b6b0bc65490a4972898b43f21e57caafd97d6bdf5f7089089e3a2111be448cade512e376da40d2168e36b1b5adf6768a18d0c8f906e7b7644b2dda,0xac35610e5159ba925e1aa4851329c145644f60611b580e28e237303450427f3493e75f16dd96e78971bb6d9b12cb769988dac,0xab7d5f0ae2237963de868865e60311108bcd232bb091565c82e39bddb8e6f238a1be05b4f791580aec0020057600bcdd82d2205c00c05e20b16a8b765b52eb2,0x5e32a484602924fd6e513e487e4f981f171f34294622975133df5456259,0x27ca3e4b8dcfee8b54d222c1342ee64d131ac8b6a2e37c3d0d44c2b03792f31e1ad6e0009bdd79ae8101f19e8afe6740640238c4cd20,0x138a0e158d6aff22d91bde86bcc0eaaf34b0c581517231944cf276852b7c3e2ae2,0x548ea6152c3b745b82de,0x22983f5a2ac326dc738a3e8d1807c978c3c648b646f3e62921d44e3e4422925194886728963c3f2fa2768a18c19829d4323e857ecbdf1792fb844844f7d011944b2dd96e7bac8dfe705457a344548de5,0x1524b945490b515382d0089eb4a606231980e46e2c030344fe29d34919cdf48f9f457a344dfe2a11521c15f3cf826d63471a2a6266903775bca2596ed3765b9e25c6edb310f2ecae,0x8eb527e8b818b0bdde6491938dadd1288db85bc1d65358f0239fa698e869a729b1460da6eb3,0x5582ab721aaae1e044804d3223d34e519,0x53aedb84e51c6d39c2f72912c7dda002b28ba189a5488f43312188fca4c524a9214eeddf5faaf7d7d6fa7236a20d7aa8965e590fd7a8d956e3b720212b0779537055c4adf793b70db56eb3,0x2a084ef36e13be71b6fd0bddda0862433333df50fa638c011d15e6ff05b2338e0c72e6e384255c4adf7939c98e50e126ed1b6db86ddb,0x5eb08af1790c59180f3217bbc656e80480203460602a4804cade0eb4773455a925358f0239fa210cae9a63a1a21911e9a729b1a30d621f9369b76c39cdc7084b52d5c4adf793b5442281046a4b58dd6670038200cdc24dc36ed03bd106899,0x99497d63745efba097ea8866efa210cc88a91808bf9b54d51,0x2bdf5faafadbbea1c505285d3bc34650c277db606f96fe37e8e102f71593b41d7ae8f4311e58dfe88f4331e8cde671800d8048decfa80020019f5646d5eaaf2c87ebd46cab66db8e1095712b7de4edc3,0x15042779b709df38db7e85eeed04312199ee8fac7d5220d132dac7d4b52cd8cd9b0e73718e00704019b849b86dda08a0411a92d63,0x280240d2029e3236552427cd4929dd26127e46947a33f33b00f2c29475e22ec542f323b0a2bc162b7415da339a5edb85bc33a0ffc7f1455a6b1e0473f3e4a21134c7433e6221934e5362f39a30d621f93699b95b8e1095712b7de4edda36db70dbb6d51,0x16efafd4b94bdf15dafac97e5c1,0x28bb4578a5119cec03f8b6dcf929aa3e62699c7c9a71ba3ebcf4679675e0a84162ec17d58ed48dabd55e590fd7a8d956e384255c4adf793b70dbb4d51,0x2db776026a852843e45dada476a46d59bad056109a65a32c3534e375261930897e7a33cb3af0542a49058a2bd490d2f15da3394ea65f2e39669f60fae6e384255c4adf793b70dbb4d51,0x2bcb5eaaf519e668c443377d10865f33222ac1702a47d88a79f5a37a6a8b5d5b2a6c66cd87386d8e816e30411a92d636e38425a96ae256fbc9db86dda,0x148ca5119aa7595241cfd49274328f14d8d626d3586af51610bcb59baf548a044e4e126bd364e0e1ad1c6016e6ff05b3ea4940706397361dbca1e86e384255c4adf7939c98e50e126ed1b6db86ddb,0x9141ecef6a01ea921b60a494d62778e7e88432ba6993c0743443223d34e63444507e8a6c68c35887e4d506d314237955c4adf7939c98e50e126ed1b6db86ddb441a265b58dd9,0x4ca4beb1ba2f7dd04bf5443377d108664455828db8e109,0x13ce9e59ee2ebd01eb6bdb609aa4d6269911e9a769d220d132dac]
def reasons29 : Array Nat := #[0xb6c0e106446ef8ac85f4bf54e127157be6ff4d7baf57d670f4d91e58ca44e773d9e75b54d1a,0x2abb246aadd236ac648d2c7d2a86310d727013729af4e10bdc5ecd9b,0x26f9379a228deca1c28cafad7bebf56efa82942e9de6dc28613be71b6fe37e9f70ed043134a90cc48623f3edc2d0167747bed9f6a18422711b57aabcb21faf51f6888344cb6b1f66d956f2b765b362591c434e83d0b0779537055c4adf793b70dbb4eb3,0x12272cdd384b084d7ac3536451e7071c60dfefa938307a1b86dda,0x24eb387ad18dfeb413842da456443e4e126a889c46d6d7acddd7ab083cb26bdb60b0d3cea6c9358657667b9ed34c88f4d38dd43d0dc3,0x5b6070831f8ac85f49c24e29bfd35eebd387a6c8f2c4e773d9e75b54d1a,0x14ef2829b709df6ef9c6dbf4b647dc11b566eb415843b4168cb0d43105cc2e4d2a4331234af8486667bef1b2ade56e207a160ef2a6e0ab895bef276e1997d492a4853ab71c212e8f,0x1277b68c2e4657586ac2166e44e7debeed23691a441a5f1132dac7dd2925490a7532f869df72dd96cd8965bb4dc31c434e9b8e109,0x15ea2f2cd18bd544311b5108fb5455b655b8e1095712b7de4edc3,0x500481a4051d85e32365384a9213e66ff524a774e1c5c44fc8b0c6947a33f33b00f2c29475e22ec5423b7466a7096faf32,0x4f827b553c1ee149034e524a7fcb889dd3d1a7e4f2c7e63ce0a450f04501d13f0115e8724d7add119ced64e1b6e16f07fe3f8a6b1e0473f3e4a698e867cc4d394d8bce6b10fc9b4dbcadc7084ab895bef276ed1b6db86ddb,0x51768af14a2339d807f16db9f253547cc4d338f934e374,0xb6e0b7270e6ef9bfc5862b55fa9c253849c55efb8e935ebeb0cd80353645c17d792fdc72da5,0x519a8af150a339d787b23cb1eb4f46ec57e1bb410c48662b53f0876a44e23690d97aabcb21faf51f82d756cab7943d0dc7084ab895bef276e18a61f7edda,0x178ca3014907eb5249f24b887cc3ee179cd621f9,0xaaed56ee081612b193be55a0d727793809b950526bdb709c271200f8126291436377d63e8686799639da48ca2b505a1d1e9a722711b534cbd54d52f2c87ebd47e29f21b4c7e2457bac5b448d137f8a840162a4382b471f882987dfb5d5b2ade56cd8db160ef2a6e0ab895bef2714f3a05b86dda,0x4e126ff2619c3968c2c35a0bb016d229421f22edf843b5236acdd610b0d2e21e8cf2cebc150a70919adda6e18dd5b709af4e1a6b134c9a7,0x4f465c43cb2c34f38b08148acdd0f044e1d13f1db709ac4d3269dbb4dc3,0x2db838716dc5862b54e12714dfe9af38480353644bf71c9e8cf2cebc150a335b4a5c776821890cc56a14c197db8e109,0x2a086dc2778f389df3cb39c4f461722e22c35610b372273f24522ed04312198ad4fc8457a1c919ced62cd37943d0ae256fbc9db86dda2e38a60cbea4952429d5b8e109,0x56d2b4121f2d1935456f4d3223d34e375,0x2abb55bb820584ac64ef956835c9de4e026e54109af6dc2709c4803e0498a450d8b1f4341639da48ca2b53a3df9644e236aac5504a862be2301b4c91b457bac52348834689bfd2f88991508a90e0adac68e3f294925775240a614ea65f0d3bf1853cfbe7d93795b9e6c66cd896439cdd90820415a92d631c434e9b8e1096a5ac1de54dc10643a055c4adf7939c00e08033709370dbb4cc4,0xaa0c8fea82180aabd156b784423c0910c9a6741223d34e374,0xa84941e3465081be5bf62f77681bcd0c46f64331460ca2e8f7e6a20d12cb7a232b71db90109,0x150436e13bc71b4ef8bdda58ed024621882e4866524b33d49030153a997df9cb745bf04506f4d516e384256a2b407973705b56eb3,0x53ba9f44fe0be511aed0441a18911e866,0x59c8759,0x9cb0f3a8c03cb22bdd7a8cd1988c514e2f19,0x22b23843af4dfe7963879e749d447e524a921fa49c2,0x13840ad0dfeebd3879e58ece79d181be6d3e8f1878ca7754909e2524ab895bef27237916dd42dc3,0x29dd4fe27d0fb62b715a1f20e10ebd3e91bfcf2c4993879e7415a4ea23f3f517ecbdf5f7089089e3a27e9bf45fa02fc4d79c6d1569c36dc36c110873f4d63c0d10c7434d33a09c269a71ba3795b8e1093931ca08b6b515a03cb9b82eb37e791bdd4270038200cdc24ae256fbc9db86dda0823525ac6d4b,0x530e48e4c305d133ab475fb27d5682bdf436ad857dc2fa227a7150429af4ee8b013809f450325505f22f717b37955c4adf79391bc8b6ea1]
def reasons30 : Array Nat := #[0x5424a0f1a32840df2dfb7eb2009018eff4ef36b12349df3833abce54ed048db4b0dfe725379a1890d048c0b91c61d6c6f64333b49b5416a0b39460ca2e8f7ea9195a961056a4b58c3eeb515a03cb9b82ae256fbc9db86dda,0x50c48667683f4c5ee9af38da70db70db04d5a6b1bb4eb3,0x271b17bb6e1408a084ef3b413be8626962198918ccf7de269d34cfd8110113c2e4c0c524b01d490c0d23629d4cbe6c77ebbf3dbca2596ec8411a92d631c434e83d0dc7084b52d5c4adf7939c98e5070038200cdc24cc4237ba85b86dda5a8bf30f2ecae5a03cb9b82fa5,0x55064ec5412d1dfa0aaf5a0bb016f0b6104e8249e043b61a72699f849a72e01e8cf2cb7a75e2dd05482a15bf04701700b11678de9ab0d5169d3721a5e8ab4422218b1eae256fbc9c53ce816e1b769b8e109,0xaa0d504570556ad1d7ecb415efa5056c2bee3f88eb05488b8468a2bd180f1678ca9214929192b72499fa02961488a4c8b63c07508a61156884443163c8caae256fbc9c53ce81,0x13e11d84f6a7093dd1bfc54670e04b0b153e8f184eea9213c4a49,0xa7753f89f43f38b1459270e37f9c24984fdc1b12708692b7e5ba2de8f469aa3cb36dcf38ec07eda6bcfd67fe4e1b6e0f9273f4d63c0cf987434d338f9c269a71ba37948de45b750ad45680f2e6e08a61156884443163c8caae256fbc9c53ce816e1b769b8e109,0xa841c56a0f0ba285568ebf65a0af7d282b615f7246489edb84a02334f387f11518a845222a43e4baf1da08d13e59e590c48af2621e8db4086646505a82d05c0328ba3dfba1837ed0e31dbc884443163c8cade56b011bc8b6ea10fbad45680f2e6e0ab895bef2714f3a05b86dda,0x9308e127a337f9e58e1c79c161b6e1408a084ef277dc54291768218844086622795b82e4c0c524b01d49029860691b14ea65f2e39b1dfbcfd95a8bf31680dc77970e202121046e0b4e9f4ad496a5b58d988dd912cb768f2ecae,0x27003811c7ca082ac5f13b797c01aa5fe10008dabdd5e62f38d30c8c1f90fb831232876dab3463a3e86c4379510888874437b8ddedef6b9ab3159c898441bb6064cd85,0x4d30ae75e72b79798aef5ee914089ca2b7f02261106ed857c8c995bea266aeab814581583d50429c8cd4b6a50959bb4d9b6a7b709d88db31ea3531abee95450347db74ea04422221d10dee377b7bdae6d85,0x148f2468a1296f0121bf8e046fc3801bf5d683354f9a7753d875d1563b783544021e32df5e64b746e9ade03c81d8,0x15fe2f808dabe25ee99ed798de15e737b9ae6d85,0x53e49dd19a27add6872f1563b787fe7005be1c08e4cb740121c9de625093431b39fc691e48d25c886a3ef3463f888663293b40338cfc8ae06403247e48640c5218ddb6ec3768b61db3673f3a2b85dd88db3377b7bd142d1f6dd3a8110888874437b9ae6d851f43621bca3e9,0x9be85646f37a89bd523476848f0c2ca127750121c10e04dce,0x148f12b12347d57a89f20f3c7d93cb0ac8f4071e,0x495891e3eaa468f90f513ec8ac8df46f337a9da118af251c3bf98e00fe517f1d6008c75946522fd19cee3457a2e02663ad785295d3bc37d4f0bcc94be64b5ba291dba8dd35bc2b7d4a01f10f207615c4dee6f790e1aeadce18e8bdc228df6,0x15fe2f808dabe25ee94ad798de15e737b9ae6d85,0xa2bd1708ca1d6924d4ae30b1bea5c9e6491a523add123cf137989424a626ce7f410d4a6ce13219808c06a52c01a00cceea704381361dbcad9b39f9d15c2edee377b7bdae6d85,0x48dabfc5eeaf81798be25e72b015849414950ea5232a7349f2add4903aa55c292416adbd66312008fc71c1d68bf9170890445a2bd1068ce44c03b84acdda6cdb6e8ddedef17b8451becdc275037b9ae6d85,0x24337f199f9b36dee6b9b615b9adce,0xaff17c04335f1199ccccdc86e39e80f2c79e248225110689017f0c05b36dee,0xaf817f8be2219ab014f4ab75242ae1492dbe6de92008fc0467f63fac8dabdd24f2f31ba6de15e7366db74a255113c31d40dee6b9b615b0ede5,0x54badc821abf98d18493099a32875af2952bab7d48eae17899d64d0cee344a22bd1068be4483a21d4073f3a2b85dbdc6ef6f7b5cdb0a26f,0x13931ca0e585314953c4d232a4749fa95c75a8b8457a30d584f1b55ba921570a493ab92008fc2fe7f70c586faf325ba3cc4d9cfed7f539e812a3157599c01fd2fe717b845063a37c7f2361dbca25a6ed8959bb4e886a7ba55b7473f3a2b85c8706ef6f7b5d5b9adce7f08f15d88db33cbb2b85f8df66e13a81a8ae8e6f735cdb0afdf,0x523c91a2562600f787bb,0x13991cd0e7033b284a7fd23c9dd48d27b1ebc75d1553d74f6aff03ac9da019e87f43934a5daa38c1948f294caafe523ab7d4a03dd5713795b9adce,0xa7f93ba33a4f59cd0e5e7323931ce0e4e5091552478f7a38b48d1ed54c8972523bfc08984357899d64d183291e51a1819e0ce4570321b9adce,0xa1c9daa87f1c62bf94caadf523ab85e26de5,0x15612add254ab839612006028916e41cc54b29195238b81292a6578d8c68718a48399bb55db0a493991c990e48837289cf4e5088044a07aca626867f9bfc9fe26ce5f12f397c0bcc5fd2f748a645022791384422205123dedfdeddb138b621d56d376a7b5b1b8473f3a2b85c7a8d4c6afba5544aa22786361dbca6ef6f7b735142dce7f08f15d88db33cbb2b9a3edba7502211110e886f735cdb0afdf,0x4dfe714382b720b48a3d219aff1464be0788af88b0a587771a25115e8834612249b36dee37b9bc8df0dc2,0x2a7a5243721492ebf70e8a511768af7719691b36dc275037b9ae6d85]
def reasons31 : Array Nat := #[0x5580ab76e3aae1d7ee1f14a22397c48835f022617f8c30219bfd85480b97fa850076a46d5eeaf31ba6de15e73621b84a255113c31d40dee6b9b615b0ede5,0x139f1d24e9c4d8388a120dfe84338a33c470ef25465231515e8c26540a50534d1a,0x284826c210ce92cf139f3c94e988c5461a2bd176eab720b7b9ae6d85,0xbb0459eff87fcbca54beadf523ab85e2668644a220d11ceab7208501e36a48524bbcd23491e2d60a9dd10dc275037b9ae6d85,0xab855be5e27929f750387c84011f4d0140ea1b28d654aea5f,0x53e63654ee83a53c87d375b9f20e4c7dd3941788a62f13523bfecec46f4379ab09d5c7ea55b8d28586dc855c0a85d80ebf70f8a681282946943709d4073f3a2b85cf927ce7209bbdbdef0048d2478b582a774437b9ae6d85,0x23874b41c51dfa0b837f8a945487057fd233915e8bb7fe0edc6fab7d79924696e891e79896b0d9cff73f69bdcde438c37c06042261141bd0b686f8fe41f4b655b1025a6ed8959bb4dc23e49f39c82a255113c31b0ede521c1bbdbded756e6b739fc23c576236cdd407976570a9dfe8e886f735cdb0afdf,0x53c89dd56127fd56e34e55c3b18f70e1f148a1e0f6a7ae4391f10f5e8802f11a19fe67ed14fa5d523491e2d62f39798bdd22811387422205123ff454eff46e73f84dded886f2b7bdd10d6c6e11f24f9ce415113c307a8d4c6afba5478aec46d9ba81bdcd736c2bf7cf2ecae,0x1606aca180e9f160627748029e94dc1f6455c2ac1591f20e3e7d54d79c009569c338103c8a26503798add0052b7e1940b8824c3c3,0x4e0071f3810caca0662d52cbc4d48ea5818f8aa9dae3e8566bffd13088376c0c99610acc6aeac2559c1583d50429c8ed4b6a53621bcadee6b9b709d88db3439a1d9a6e8a068fb6e9108888,0xa7bd3bab904f4ae0855cf342031bf4cf81ab37e2f8ddbc6fe5f00c9115abfa19886207863f15bf2df1e64b7479899e8ed08640c522950c6edb761b48dda28844443a20e7e74570bbb11b66ea02379025d56dee5fb2f7d7d2df16b9b615b9adce,0x555aa826deaa0ce3847f,0x279e2481e591287a0441b71d12066517f0c0600470038214a83aa67a798add16fc37a18e8df20023e86dd3a808deeab6f72fd97bebe96f8b5cdb0adcd,0x9c205546ff3d01c44f2c4f53cf0c39b62f96323a971db8f13,0x137d0ad063e118,0x29dd4fca7d0fb42b415a9f20df47d519012addb80d852e3c4d48ea588029ef8f6a6f37f81bd4eb23ca45399fced00cf457032011cd374422221b9adce,0x600aebd3799e58dea79e27a924110087243c0be4230df6,0x8c1d32acdd4f2a7e53ba9f417ca1e1db0986439220d31088044a02709365863ac8139ad8df65412a0dca6dc2,0x4936988185a618da099f226a972008edc,0x53ba9f94fa1f685682b53e41be8faa6f32559bd41b04f5,0x29f44ee8be53f288b446220d12900a19a1ef8f6aff05578c8070adc8804b6b6010a4752c401de36a8217d29215069ad524b94d34ce510f6a6a03d61ea316b4ddad8884444347db74a255113c31becdc2,0x9c70e0030038222f8eea8af43d21fd1948723ac21e1ec42f918f8461e52a5856fa91d5c2f13805c0197c6be2606af8180e37d5fd303044844f1d08881daea24801a285b9d0006fb353db8473f3a2b85d0e687669ba895444f0c6c38f15d88db33cbb2b9144d1f6dd3a811088887440f4da98d5f74ab621bca46f22d9025d56dee5fb3ff97bebe96f8b5cdb0afdf,0xadd16fcf311e1b0c15a2ca8382ab3c5346ff5691e9ce32d4b6c437944acdda6d436e9d88db375037b9ae6d85,0x149eaaa4fa6a823e42a0cfbae5326487b4e16be36069bfd7c0c07758afe98189191740ed924c88b45d8a585222946e13a80780eab6f707a97ecbdf5f4b7c5ae6d85,0xaab5504dc7541bafdc3d00e457a338b3e2a1152225d13488344a1618ba81d57989bdd6e86f25bf1be06f42da1be4005b9b00d1f48fa0f2ecae6c3b709d4046f5fb2f7d7d2df12358a39ffceab6f735cdb0afdf138b621bcb00c,0x11550000f54e03,0x4df06f26511bdccfe7ed,0x26f43799325d5c7dd1639f211187d44fca5113ba9194fa250012cdc2,0x14eea7e53e888c1628b1dd5c6f337a1324f887b53dd0a8e024aaf6e43afc5222a454121e1134a834d6a1c9106e534d322011281ed4d416183d462d6b63709a3edba,0xac29610588598250d10087f3f924650e470549321e0dfe2961489c51d7e29d,0x4ec47c337a1ed4de67ba7570a8c58a0b443c21e50e487f57f8e160282dc08c11594b022656fa91dfe6ae1789c04c53b0116e740417c6c0d5f0301d7f4c0c2278e846c222076ba89201f00c5fb0f008b646f7ff28950e6a223e49cfd1088765efb709e18d6c3e71d15110d375f4ba81c82e177443aadbe2dee6b9b615fbed886c3b794f2ecae,0x2c066020fb180a6723388f085a4407799bc91ce04f15ba8fc055a693065ab7d6eccb165f36b063aae06b39bfc3a2ca73d50429c8c7196a5b661b4edc15e3af19e78ec46d9347db72e9d6ecb73c7d0d90]
def reasons32 : Array Nat := #[0x15b7adc96e6ccd1bcb719da286343219ccd8cdb974eaf1d78cf3c,0xaf397986987a0b6b202ccac6e6c05dcf02fc6fb3705d3ae8d11cb76578ebc679e366c4b2dda,0xb2f9b582aa0e8b29cf5410a6a5b70578ebc679e347db72e9d,0x15842c356626a651e2925464a485e9a8e1e2cbcb1d5bcf42623a3,0x568cb417292d614929d95242729e2c9d5,0xa4191d26d247a10f8608a6c78d2f1d78cf3c,0x118223d148a8e95192419478b585a0ad19ca4a495244071b82e9d,0x523a91a25325e8484c055f130117c0c067a40e3e03a45980d82ec08e09c01fb7d9b82e9d,0x1598ac217a6b0d5e59265e7a91c22924697e295b5ef8ec46d0bea80f0be114b01a17fa1e5daa88443902ed10eed6023928493a04e17e37d9b82e9d74688e4474bc75e33cf1aaee91,0x45ff01a43cbb711088726e3a21910065f24993c4f3a79e3889e58dfeebd7588cc05cadc174eb7643c6dcf5e3af19e78e91,0x49341ec48e2f89234be04b5bd2060a38f80e91660362f817f8e2d0f087976aa1c889844b04e02eddad01f02380fc94249d02737d9b82e9d6c808e83c4dcf372b76578ebc679e355db23020,0x23233d00674f2ce9b3cf0c2dab8dc8,0x51e88e91c7a3ede90b6922c8c11470a4551928f0866d54,0x91497e2f3d5efaf2d7d4bd35ac267a0469865f026317c4b4125c07b168c05924d124e0441e30f12f1d78cf3c,0xa7313949914eaa6197e84594c62da4970bd34222d057bebcb421ad19468f4479ea151ca4a326f3b799492a3f749292060430153a997c642dc7733397c32902417c0bfd0f087976ab7d8474dd9725878db9ebc75e33cf1b82e9d7488c0dd27020,0x138436c055463f3d03491b90dbe,0x298c25c2619088998421a8d10a8a32524a8fd49030253a997c642dc7733397c3290265e9af2cdfe79679e9c44f3cde627896001a6e9b44021fd0e502548e24692f80ef6d6b6b2042436189bd0599eeb35e61c0179c7043671498d906733633739b9b01976bba46030ddc6baba4db7287343b3a1c47223a6ecb66c4b2dda725878db9ebc75e33cf1b82e9d,0x23c2799abd96ea46c56fadd8d24ae06b3b6b1c8ccac6e6c05c7d0dc174eaf1d78cf3c,0x4482e635fb29297bea487a229bc7483a1,0x2f41811af81798b315f12d0579cb080f62d183d6b0d7293945b82e9d,0x52d691a1822471e344995240f8549302a17f8e2d0f2ed543902eddac493023928493a04e11d2f1d78cf3c,0x23e18151264927022,0x2bf65ef87ade88e516f3a925d24a48180a9d4cbedc174eaf1d78cf3c,0x117fc0b10f2ed5,0x604c6ff3cb1c44f3c4f12c022010e502e72fb71e05a91c48d25f1b5902b6679c00e0846c2321498d8e6733633739b9b01976bc0a051d0276cd87883c623a12cb73dbb2d906ed3aa1b72bc75e33cf10e6876743bb11b64e9d,0x17998f096eaacd5bb2b31aceace723352db82e9d,0xbb0c646379522adcd464b6f51e3cc0cfc678,0xa2411062fe44a120c920d560eaadd9e62b755ba3ccd6fc3791bd0df1da28638112192062d956ed3661b36ea06e6b73a0603e8753b7b9ae6d85817bb11b64e9d3cbb2ba02adbe,0x1203aff17babe05e639c17c4bce15699ecd9c6fd5d51bf17526fe79c22b47923301e10ff8ed08ae799ae010c8b75452a18d6ecec3691bb45cacede089b66dbc88844443a20e7e74570bb735b9d0301f43a9dbdcd736c2bb11b64e9d,0x247e5248c0549066453bbcc16deb731bcbb6c324d5281940ce0070301f43655b72ec46d93a744acdda4422221d10a255113c31d40de4753b7b9ae6d85817c054f2ecae,0x24595fe2f757c0bcc5f12f38a085035d52ea5e703183b61c08e0071f1969129e48f2858205455bedac18f0aa95c0cac3d50429c8cd4b6e0bb11b642566ed366dbc873f3a2b85d1448844443a21a3edb974e8f4dd4edee6b9b615a98e93,0x4df42b318f045d470e7022c901d7f8bdd5f02f317c4bce33d9b38f7cbaa3daaea4f766f35193ce1d0c6f53aca8f08663c93b4033ccfc8ae6e0ba75b36de4753a211110e8839f9d15c2edee6b9b615b9adce]
def reasons33 : Array Nat := #[0x178b29208b2a495eec0a9798dd35e737b9ae6d85,0xa4652609441841b4d54244c540a5ade3891a06ca4791284ad2d6220c0b88926540c108b2f1a783a9213bca4b4f099a4c9627081b8bf1becdc174eba35d4038b7538c0dd26396770a2bddc675939f9d15c2edee377b7bdae6d85,0x288344a2248920304789a91548ea3278a28f07286d2754c0e1d4038b7539d61dc28af7719d64e7e74570bb7b9ae6d85,0xaa05534a902292d757f6bf45f02cb57c4b4158428e43d8b46586b9789344995d52b852383045d4ab7d46491a3352ec1608a444c2075c8943dc6f8366dbc8ea76a7ba55bdcbdf5f4b7c5ae6d85,0x293748cada926044c1842991e28b41523ad0de26491248225110689a1cb0c6023af38784aea53bcbaa4f09b38c962fc6fb3705d3ae8d,0x23044492915106a3244a28e4d9a49072f40ddba6de181dc0e44bf03a0600c1dd40de41e9b531d266ef6f7b575b9038b7539d60e7e74570bb7b9ae6d85,0x122caff17babe05e62f8979c52b3672ea9752f381e49128eeaf1653f1c114907005249c708fd03c08b0be204438b43c3b55b72df66e0ba75b36de439f9d15c2edcd6e736fa06c3a1753b7b9ae6d85,0x14a22464da69302260c214c8f143aca91e076f136e98e5892075808f4088716de4,0x24595eeaff1798be05e72f88d0c4f6570ab7de503103b51c44dfea383840c785547a03cb1e787a6ea76a63a4ce7e74570bb7b9ae6d85,0x1498246472c937770ada915e3ff4650c215faf2978a2d055bea475a1ab85e264912481d6207ea32521bb7a07c71c3801c108943370ce1dd4d9ee9b43fa2010e503d81b229dcc4d246e436f9d3ad9b4422221d1073f3a2b85d44aa227863a81bc83a1753b7b9b9adce377b7bdae6d85,0x1255035cfaaf113e428c8fb4a3880d84588b22b315a9ef97f86fa3daaf80de67bb5f11bd486843324f19eced067e0640325b36dee,0x57c0bfc5f11164894ac078b29f956ea4855c292490047e180a24422c88317c22510f04904390c2d0ff0415eeaf3179c6ce0eaaea9752f387433a6c6401191c23b70332192820363c8706ef6dcb7d9b82e9d6f7b66d1088887441cfce8ae17512a889e18ea06f20e85d4edee6b9b615b9adce,0xaea5e70baa1e499e915cdcd,0x13801c70e083042953c694b2a484493b51492883434b94512886a0f59619e26a4752c04605f30221c5a1e1daadf66e0ba75b7cdc8,0x24f57899c4548e6ff52c1c2063e2aa,0x517c37d457bcc91943005ba3ca54b0f3156fa91c3aaae17899240eb079e3cb1e8208a71c3801c1066e77574da1fd100872822229da48dc86df3a75bc8ea7,0x18011c006027033329481754ba979c0e11db8192823410d7ec45b821373606a3a15123b5dd23034512a888e7e8845efbc30e8a8886f22fa5d40e177443a9dbe2dee6b98959b0b02f6bab655bb47976573aa1b72e9d439a1d9d0f015,0x9c14dfeca738cb69db82e9d,0x11dc3cf57e2bcb5efaf4d7d4b315ac2c21682b0d5a33944986a4915ca920b8aa6c5b8adc96deb731bcb6c9b82e9d5e3af19e78dc6,0x15842c3565a59448124711d291a477bbe877cbf4,0x15252921cc8a6f12130157c4c045f03019e903a651ba8c9478dc8,0x546e3a65193d21468be05b4af896821ec5a33949492a4853ab71dcbf04b3693705d3a23911d2f1d78cf3c,0x2bcc7a0af3a0946ce,0x5492a48728a9bc3d646c5fb413609859a382af4cdfebdf5e5bac5e88f3d1728e90746e918248e850f08724403b44b0086314ea190d906c73399b19b9cdcd82439cdcf2e4b1488a54528d9b0f1078c47423967f0965b9edd96c83769bb8dc174eaf1d78cf3c,0x47d0ed78184041b8287343b3a1dd88db274eba9dbdcd73,0xc0cc558000800bb0dc0c2566ed413c7d0ea76f735cdb0b04e823c054f2ecae,0xad19ca4b41524ad75490b89539ae097e83635c72cb56627d31dc2c20f90bfb5869f757c04d22642f8908cbf615f09090862417fb174c3a61d271abb3dc68b7179838cd6ec2a4798adbc542b757433a6d6e82495b9ba11e66d775bf35e06f237a1be4141b2adda6cc3705d3adf06cdba81bdcbdf5f4b7c5ae6dcd6e7413db0b04e823c054f2ecae,0x15fe2f808b2be25ee99ed798de15e732b48670433f699f9b64dc174eb66dbc8ea73e49f39c82dee6b9b615b9adce,0x9bfce0a7143f90b6d208a38597a8c9610f115869614b2887f44024710e48e948d21e11deefa1488a55d7e29d,0x13b11f0cde87b53799ee9d5c2a216202cc22cf165242925c3a29143ca1e10e487f74d8e120a645522c8ef9b82e9d76ba1cd0ece87,0x5580ab76e3aae1d7ee1f148a1e10e48802c3af897c0bfc82a0885e80bdd5e62f38d9c1d56e0ba74e7e74570b9f24f9ce41512b791b9adce8278d84742a245113c31d40ea76f735cdb0a29d,0x515e8b84640eb5e50a5756fa91d5c2f1334322010e4878148bafc70837d79c3cc9752b745d53cc5bc2e9d]
def reasons34 : Array Nat := #[0x1524a921c3aa7e1488e2d0f0ed543921fcd9ede4,0x182b4154ddedef512b791dae87343b3a1cfdc29d1e9b531d267c93e739048950571d0ba9db36dc174ea891444f0c75037b9ae6d85,0x2aad541371d506ebf70f0a450f087244016183aadc1,0x15f02fe97c623480a0b7070245652c295548ef132c3a2010e4878148bafc708f387992ea56e8baa798b78a0b2bf61e0116e0b029d8290e85448ed7828b73609ea255111f257bef0c3e737917d2ea0720ba9d108df16f72221ae60fc12b361609ce36153411d0e687674eba1dd510153cbb2b9b2adda,0x1637b0e48f6db97243705ad6d4b,0x2bf55ef91b57d6bd55aa2f2c7debd4,0x8e5a0b66e8237a99948ea56594417060a8c2770bb6d15e884771a21c942bab1f32ea55eaea679bb6547ca3e41f1bb4d850d8623db6e55beae07232c21612e475a0ad09c90ad0567bc81c8adcc7223705ad6d4b434a1ac718ed54393b5893ad84,0xa3a51f09066e92f0978046d5dcaef1766bbf5da929894a91d48d25d19b88af7719285756ba911ebcddb9ed86,0x13bfa514eec9193bda4d57885426e99109782aec5de2b7977cae92519285dc68af463b7420bcdd85682b3de40dcc72210f9152dc65812b7d5c0e466cdb75dc8adc16b5b52db9ed86,0x1236bdcd772b975d9ae6d76a4a6252a475234964625360892637d1bf2d7d66c1e345f33709428af5d5a319752f2779bb59d610b09723ad05684e4821f22a5b8cb0256fab81c8cd9b6ebb915b82dcf6c30c35ad6d4b,0x277f4a29dd923277b4942f10a843822212e915d8b975de2b79734bbe574928c942ee3457a2f86fa21b6e83599bb0ad0567bc81c8adcc7223705ad6d4b,0xc17e0c08844439285756ba911fbcddb29061,0xa4211d277f4789dd86fe77b5c9bce9c3046f5bf2dd1704bb35bc2e1d7684a12513b8d15ec7a59b11612c891a48e92948230621be41750e28694359275b08dcf6c34169a3ee466e60f15accdd75842c25c8e2fe23db6e4786ad11f4ab3de40e457223705ad6d4b,0x562a64858384e9632f044e826bd3949b84e686b05584051fd9c7d81e7006041c0981432a27fad7cc5243f34d3611b9ed866e4b491b7ad1f6dcb919682b427241101cd2445756b75c434e855682b3de40e456e63911b82d6b6a58c85ab4d4a,0x9c00e3e7021560ca8f18ee946d1dd916077b45a86b0a846a220191095e0aec56f2ba60c83d76e4b531ab4d4a68fb6e5bb0ad0567bc81b98e446e83a15d5add7722b705ad6d4b,0x2698798ae356e8b825bf2e3c4ef0655d2ae61732d697243705ad6d4b,0x9a51716c0b5c13021720f4a203101035a1ac7748ab0e3e7001951c091b478c4581dd916a77b74538608deb7e5beadd16f4692606c199cb0e5a6038c758187aa1f21105ba07977429e61b5adac8318f10786ad11f4b6120b4dc968fb6e5baead0567bc81c8adcc7223705ad6d4b,0x4f6a7bf3e01d7c5747073909fece00e5c73b9f24e0473f22d9150f940253a09a89d14e8b71bb82d16a44245819091c0139079bc050ea9a1439a689daed846c3b60da48dbd6a536c8dfe7196d3b75dbb0ad0567bc81c8adcc7223705ad6d4b,0x154caa05deaa9b1c40c152d28c248d22bd23aee35b292949421e25daaead8bc4555d9aea4dd06e75dcbcddb28dcf6c30c0c8f6db96ad3529682b427243705ad6d4b1119138718ed54393b5893ad84,0x148ea46894aef558aaa6560ea8158daa6c8aac0f60430296beb65530bc4d48ea660b0bb7460a389461230515e884771a21c8a6ead,0xa514efe9193bb24b4ef6391182af10a84f490b091417c0af0577af85778ade11e2ef95d24a3250c1aa0d238c76aa1c9dac49d6c2373db0c3d46a6391860647b6dcb569a94dd85a0ad09c9044e229bab5baee456e0b5ada96223,0x13bd9508eec4423c61409bb0ad0567bc81c8adcc7223705ad6d4b,0x135122d48848b0316236865471f3801c0a0d82aa3d53740f2ee853cc36b20d6dc968fb6e5bb0ad0567bc81c8adcc7223705ad6d4b,0xa2bd904ee313592848a2bab59daca57beba962f2fb9e6ed946c1b6107a8d4c6ad35284463a259b303580ec0c227b75dc8adcf6c32c21612e476e0b5ada96798,0x2c0b5b0302152af4a5409151538a6622b291c44aa616703b75dea3051830e251848c1457a211dc6887,0x29084749dfd1e87761830e38ef616279d3d09c30b1c22d91595ccbcc112ab7960ebcd5d9b2c95d2b1311daed09424a2837c1b824e2f917c0e310f0ed548d21c923aed62529274f30d846a637ddb8ed1f7220c0c8f6db96ad3529682b42724088c7444117232cd981ac07606113dbaee456e7b619610b09723b705ad6d4b,0x176ea2114c288752392854ccbab237aea5d4cf37,0x48acb1c112ac1d964b13250928a0df0710b10c9464838c76aa4690e491d76b129493ad846e7b619bae223,0x232a4df1c7d35e7007821c08c8e505,0x271f3800ca8e048da3c622c0eec8b53bdba29c3045b5732b795d30736e83a15b5adac8390cd42a406818f8aa86427aa3cbc1c166cc0d208c1b46fa103834301d818224227888c384ad10a7419d682b08567b499684b09790375c606e48723b919c8ae4423db47c7a8dc16dcb491a98dc96b5b6f5ab4d4b6a5373db0d05a,0x53949da4e6a1645587073ae9e8508679637fa11080a9c075f3ac8970f3e4d7b6d5b5298c5e5a6dd39073f190a6c130cbd61fc9108870741761a6c4d429a0351382cf2ee7a45a9e6086c08f74122c093ae7f067239ccec0c93132191a408636f7b7b8208ed172ab951b081cf,0x205200483280e24c724e9e6cf30d84]
def reasons35 : Array Nat := #[0x11cf29b51483b321f9b54da6d8c,0x9c00e387046de9e3945a7765131ded4505423700eb598c43583ba92149247e17f22e9170cdc17e0bdd9b2eda6fb3485b081cf12bba69b0cdc66a18451a66dc0442221d15eee3,0x247e43329250c4a4876841dc5ee8ba23d0ec8da6dce,0xa711b709af3ce26e4f2ce0f3d180ac97e9a74d326a9b6edfd17e41e487e6d30ec073db8cd4308a41d5b9cd470020c0d18238969d3a69b9ad58,0x2fa63802b88e06adf28fabec766d84,0x4e362f73803b40e088623c72198eec0a93bd8dd0a846e083da2e812edcd6e71275b0871837f9c19b8e109,0xa6bd3729c1707910806251f,0x12212825198db86d59c6dd66700381c1f5b6edfd,0x9c00e367046dc1e393887764d79ded37254235fc1f85f907c4ef277dde49194a210d5b9ad43699b6fdb800d06e722bddc6dc769502f1b90109,0x53bc9df83f37e85eeed043121999b26d583d36320fed2a05e3721b8e10983c22bd108ee3443b6fdb081cf12bba69b0c11483ab561b9cdcd6a39c60dfe706,0xabed5be44257128a8a6ca2621aa8a1dbeeda,0x545047c5130bf94548e2,0x1571124d5be88657da210885081,0x117f24a0e383826deae9145ab975132e69450edf76d0bddbec114,0x545aa266dea8a0e3847c17f24a0704ba45cbae796acb415a2125510c8848421c012327044a29e38efe7763bd9508dab08384122c116ae1371bb66839edc6027032493ad846908bddbec114,0x51608b547112b8884df4,0x25423bdabc4eecade3bf2ba1270941,0x28b045aa388960b9e5d0ae5d748382494246610eb6d8432d595f62fe5a0ab7c8f8b445710f6492a4932492219108edf6f742145eedf6690b71822804e0649275b0905a,0x271b6dc1c013887034d7c1f5372df817bb6ddda086243311f06e8e13707b71db90109,0xa69d34c5147812b75bdd0896fa2b51e44dc1,0x535e9c44dcb6e1bf071b17b9c01da07044311e390cc77623e1dec6e8542709b83db34dcd,0x29f64eeb785b709e65fb91e5bf2bdf17bafa1dbe516442149534e88601926989240387812b75bdcdca845c2286020b656a371de441096e0c220e8674239f81809464a13acc20009c7180649bfc93a7066c23619aa237c08a41d5ab0dce6e6b51e0e905a,0x4926ae23cf2b7ccecafb,0x17879fd144c7c95151f28885086,0xac3561049959ea47119479e220246a11a67632d25f611c7963d03a6915e8cf,0x54507f37411f2510c7ca442421944c8ab33128b5b8f08f17f0c05b08d51,0x139f9d0ceaee13461a8a1e36a2652428b5492dbd23e11f808d090457a33db58d21,0xc2195f67ca56f8bf8f92ae223e1fcdc96d21,0x17658ac8f926fa3e51bcc95c6f506e93dc7b30924432211dbedee848b7d05eedf6,0x8e09250ba448cae5d270b9e5b6ad59682b443bf1254f3c7963d0371d1c82fe180b54463a8e7,0x151328b5450dbd23e011a1290823bb22c119477b45a9b80a846a2457a33db58d21849845063adc6,0x2ba45cb8e0973c928841246516094b45a92c184abdf5fbad59bc27ca5a0aba05fc7c95a22b788f87f3726abc47b305a6e30c75a42d9a]
def reasons36 : Array Nat := #[0xb7852e0bf748d2f7d240be828892c004c7ca3a09e78f9273f3cb1fd0edc7a0,0x52cede148d2fdd240bdf25b2fa00ca4b0,0xaf7d7eebe86f093e54b46f55239bcd4a26fa25d0ac9d967c93e54261b8f0971809a3c0820dd06e124a12c8864423b7dbdedd684ac24c5ee0676fb361a0b4d516e30c745b4114,0xa6e535e75c4e08ac9b5eebd3cb1e8cec073f15c9d04ffae0b3e4884d16a7ca22122c1cfb08633123901502fe180b6aa0b4d51,0x13a11cfdc1e7564dca2f135ef0a4e22779b609df01eb7e9bf02f776821890cc47c84d0dd15ba8af467b6b20b4dc7084ab51e44dc1,0xb7b9d04f0244326991089a74559938602daa,0xbc6d4908c35249d5c8fc73f4479d0dd1ee13,0x150027791149df37cb7e85eeed0379a188dec86628a15a534e9a678137ba13b09c84db7d1aa288344cb61115e8cf6d64169b8e109,0x308b016807c5a030147222c116a8c33511afd5e237456eb71c212ad47912b79e46dc1,0x53ecdb04ee9d793cc73f3c09d04eec0263bc144524091a159259dd96de13e4afdcf94bdf84c19c17d00c20559940fa03016d5372cf90ec86f79b802c8165,0x9de4eec5253be27992489dd48ca7d9284df950f285d430dfc,0x137c9bcc68e6f650d945984a6b15ef89857eede1850a85db60a1801eb7f05eeed043121988f90a04d3a699e04def370427c4b66cb84f371c213099457a33db5908c08a0c75b8d0756ac3545b0d05a6a3b735b9d074,0xb994225075,0x93f9238b0d48d2c21deab2b54caa55502a9b22ab03d810c0a3640fe1dba6d31c48c154b88c14613b7115e884523a32910c6ce532c23447c4501119108880438515a8a9e1ca265140f65d34d573889bfce0c0c91c63b55b8e0b6181b56d0f60474393b5893ad84,0x238a5faa3cc8aabdf474a8dd7de9085192d6c948a3e1fb3ba1dcef3e4582f2d16af251fcaf5895cb4156fc2340a8b4457102a5c9ae4b852073c09c0c96fa3485b8e0b6181b56d0f60474393b5893ad84,0xa2bd194ee12498c9d5c41a856fb9a15f6e9a,0x495c06045abb8d1608af77423307f24428530c84f40796852b71dab6dab05b21ec08804702703250f287276b1275b08df4,0x4e0070438e14a5b7a442516a8a944ca2823e429daaed21,0x2a9977aaa05234a9b48e0e2460a4fe460a30961a8af22aac21dc66df59e9d6444644039f9b39456a2a3a188f944ce131fb3c3dbaaee776e0c0db8ed5b05b21ec08ee9a6ab9c44dfe7061c63b550e4ed644222189248b045912583e4df4027032493ad84,0x80d5c267046ea9c0090471c,0x2ddf5faa9dc8aa4454ea2f7d1fc9ca5f7a3a53b853417bb6ad21409f3a1bb7dbfc4ae39fb7b80c075984ebb8d106f3e457827911abcb45d04f97ac3b353b36f6154a4852491fa152884443124a1502fc6a2026007edf6690b61809c0c924eb611b3cdf4,0x11119155384c0f4d7bcac8809b95842331810d2a586b6ad81448628f3acca32a4c5249c015c4a483822b7d4ec52957dba69c1e02b,0x5bf003c4dcb6ad35e8cc419a7048850ac707b509006807700804c056004,0x45ec0916fc27493729ca4d7a7513824542213c995f6adf6cfab89c1c51c249a2f51948af856b50a114e0f23e00b0056add1ba1c60dfe70656a3c8808e0b66e3842492cb23583bca9b8204e0649275b08dcd,0x251e524ac35490b0853b2cf488444046636ad15eeb37719c00eb270439f80d4e86e136f73c0934c9a728a42b9b8e109855b7d1d34106851b55db9cdcd6a39c60dfe706,0x57c223c5f0128de92ee31c8a2bd25a8c2182a9988a6a3748ca8c948e94551f2978efeee73bb22c0ef68b52a11a89d5ad9a76aa1c9dacd8e6e382d808e49d,0x4d9ca5954ca91d502a6654d8c6c0923054a524ad25a9191c8c21c8a6f495b6b0017c0b416ef2f85688ad756c08f092aad42518d755badbf8580c0dab60b643d811c09c0c976aa1c9dac49d,0x13801c10e3878e6de9dd945a77b51315094503da,0x949405cd624d9273d35e9ca4e12750446453695bc98efaadf3bb2b88ef66b12a109fe116ead578ab755bcad4791bc89b72d2123e00b00570b28588539a8e71837f9c18718ed54393b5893ad8436ac2bc39edcd,0x2c006ef114d474a37,0x4f1e7953c82bc9c32c10,0x53ec9dd6dc27988f2df9]
def reasons37 : Array Nat := #[0x29ca4eb27501302f701fc2d94ee44547f23a51f651722991a616ade15fbaf7d810be8604ab78a2cf23447b6e48faa3551942d1490a4d6b8149408e53901902d97c003701c371d7c27433a13b7ddb8f3b6d5a20c47873f4422f15bfced92519d6510cbc96f7b759b96dc02491b821670af0271c601926ff24e9c19b08d86138b621b06dcd,0x9be4de634737b286ca2cc25358af7c4c2bf76f0c28542edb050c00f5bf8dac,0x13c91e3d27279035a38648c0a6a48ca921284a4d6f094956ca7795a09dd968a9d13bf12601207d2,0x516248b4582ae91b8ab74e8ab1c3ecb20,0x128880812408b148d22c12a88dc,0x21b52462935236a4848d29a92ec9d185dc2e83640064e734a890a165,0xa509bc29195b2a4c5682acb5a2aadc2e0aba3c8922cf1ed2b3c8273dc32e9723042f21720914e9272cf90ec86e2ac1de54dc16b81acc2c89a74d33c09bde6e0,0x5284de148cad95262b41565ad1556e17055d122d1ea7914749e3d2067906ef3864db8e97229a7513950bd17b8bda170ed043121988f81644d3b715b88dac12d9b2db12d8e36a873db9a9a678137bde76bc55e49b81b0d05a,0x1695a73cefa9ca3bb2750ef445329cba91ae0a3517ba8c9ac4edf85a2b29108be055ba2197c2ab82493d8c90047d02137d9a430be6de8119b08106851b55db9cdcd6a3b7bde76bc55e49b81b0d05a,0x14fb2775b609e538412f0564ebd37f9e58e1e79d,0xa7d9b609dd3af2794e7e4bc3a08ac8a1cecb48f9f252347ca4b3c26218066e0611f40f90ec8,0x53ba9f64f336c0f027081591bfdd967183e49e34f947760329de096c51149024692c0b20860b72db5cdc7084939960ef2a6e083082ca7d03e43b20ce00ab0b237857eebdf5f4194134e9a678137bcdc0daa,0x52248ea57923b1820e8c,0x8ac10647814019dd900877825b144524091a4b1274539e9cb4e527514d445359211a61870c25242935ac4c083383024156b0756f19402c8f2a791a69db82dae4d33c09bdef3b5e2af24dc0daa,0x27823bb0ac8ef0ecb2889f252407ca3ec24689626314bb1f21d900df,0x2eec47529491d8690746118218aa47088295546a3a86b83d24d1e0de5f00371468be144328c847888451bb9d5dbe3a517bb7bcdc0e4a,0x553ea815b52a35682ded5a2bd1c930bdf4592fa1160e6c7753bdd39c96d,0x92e020405949024712350c7180a2ad1087d24433611b0c7d0,0x8aa905e7824019dd900877825b14453a4a3549035c123468f4bb0371468e4a,0x176e371d1090c84434324fb06310fb28d148c9ca519275146e453234b669bac7c876437bde76bc55e49b81b0ce4a,0x9c20dfe2aa3889fd0f287c93e91f29b607923c9a44527294c17d371d23211a52d25094b6de1523afdd4a4deb5efadb9e7ebe85a0af2d22e1f55a2af49bbce5037099b0db8a3551a2919e22a3277728dc30ee4a7521e3cf20e1977623a91d8e8c,0x15f0af80cc30b4,0x9c205546ff3fa36c0e227c94eba45cf94dde25830009f20dd5f022197c288411e3b71cc0dc786627286029d151d98c1464c0951a3020dc2c106f423a91d8e8c,0xa91d4b6a526f5adb9e7eb415e5ad157a4e5033628d548ca32180a8e922cea477623a91d8e8c,0x8aa8e107a037f9e58e2279e3ca124910cdb04422445db8d246e3b6f619c9176ef0f6c4bd0cd3c7a3a8f208ec70cba321950c67254310c4c2f63e8346a17ef3b3e42f15d90bc96f7b759b346e06c2095dd34d86083428daaedce6a38a31b12d8e36a873db9b05a,0x29cf6b12729594d2b4ea2adcefb08b016aae4eec01f2441ded1864537931508d7eead56fabc55baae356f2b50d66f2379122f5b72d2123e42c800cdcd,0x15b6ad046eeb443c393a4e1e6ff3840ac9d7a7966d81e751c08e43bb22c0ef68b52a11a895e2ade6e3bc8c212dc16d50be9a7cd1a,0x145aa2c0d44ee5578a9455bca475722954750f495f02db57c2b410f3ad11c9b0d151428994563a26e7b61829cd47,0x2802408a03d39e4b26b1247cce091a055a5893649cb4d7a7293849d4111914de4cadf5711ac56486a213fbab55e2add583ab795a8f2a791bc89b82dae,0x1229ab5de76ad45e2ab75792d9a,0xa46525a9381c89df8f7af62,0x278a4401c450e46ff76a9c206482aa]
def reasons38 : Array Nat := #[0x4f887b50284355ec50d66d8238060ad245333c9860245352da8dd48ea32528a8d4f00ee54739dd916077b45a9508d450d46c30741ae0deb,0x55b0ad46ef2b75800ead86bbd257c0b6d5f0ad055be1e75a22b89c9ae4b869b73db0cdaa,0x5e930d55f02db4f6abe15a09f103ceb440281255ec50d6182b6c14ccf26470114da48780473a91d5be2236de9dd9160a5057128ad45ca2d3bda2d4d18a262a11a884feead5140f687b30d886943411950cf6e7b6184e2d886c1874029d0a36abb739b9ad4707822bd19edac85bc28a0e905a,0x54009de445277cdf2dfa17bbb410c46f34331bd88f8514,0xa21110cedf27b8bdc032df63a9269e1b400639f3ae134cf02,0x54009de445277cdf2dfa,0x12322b25546ab75412aed50c48d246246d23495e4e8a73d3b8df2,0x53c09de31a280d61abd45842f2de56f3e,0x556eabb56492351ea91b474a46920697e,0x148da46891a97d0b9afbd68cbdf5a0afd56c8ddf86f91561bc4454e9a7513950dd3179f3c5ed0dc6959bcc9126f60b73711b8216735894502c86ae35207c83e2df221eb618f90ec86f742751068996c222bd19ed42,0x5502a8955093f939e91c695a46891295e0d8277148c9ca519275146edf2,0x275739f8d6ce86ac429a2fbd7bebf56efa9dc88a4556bfc385e7cbcb5eb29d956ea4855c2924f9e48023f0065bec88f3a9269e1c10db4d31f20e7cf027643ae1bdcdbd84e811800c25774d361820d0a36abb739b9ad47441a265b088af467b6b1b3cdf4,0x4caea49586a921610a7659e91088809c16d7baf4f2c79d455a6bd1089b244339edd041ef6f73c0934cdc74d38425b08e9a6e69939b54df4,0x2e6a5231f594646fa51b8ac874cecb79f1f257967ca379af5095c6f534603749ee88644208e8f90edf739bb21bdc1f1,0xa9d9490442524884c9768a415936bdd7a7963ce81a5156db06e3a299db88844433a0a1c8f0f51328ac5f42f71d134f9b08df468d438e1c50b785143660e905a,0x48c89945b6261968298c5a312e0934059,0x1421a1110b44b83a3a630df4986379a668dea0dc27b9f4a1cc91c48d2738fac96c735277146aa464e528c93a8a3772707c9be473e75c1f21d90dee,0x151aa8c96d8a3b22ab7a5e7cbcb5e9264d30cb414c62d1897049a02ca47123496c,0xafc16d0b2c5a0ac2168cb0d24d13f923891a4beaf597a4bdf5e5bd15e7cdea6f4a8ed464a468740c05156dc776e2210fa474d4433611b0cdf46f93754e7ceb83e81f21d90dee,0x24b84222631086986430a65d7a8bd2,0x15f7af7ccc4bf5180b77d476a3a51928d4d1c4556f4bcf97970ea6d0803db8e6fa08d9f59b0c0dc,0x57de6625ef8c057eaa3b22ab7a5bbea3a,0xb801b4223a8752f51b08d86,0x4e106ff6d81c44c88678,0x4e106ff6d81c44c846765f7af7d7eaddf8770aa8fe8d246e3b6f61d845579f2f2e1daa3252339aa1d67fa3e49f28de64ae37a9a301ba4f7344c3a488ad7f8739f40f90ec821e9125bdcdd56e537c9b10d8312bba69b0cd9e0f8b9383e4df4,0x4dfe70d757a565b424384103b3100480877da73d3b444277c3c5d4ec91a5242471492aa227f3945502b0d546ac21bdab3d13c91b46028ab6c2221110ce82,0x28204013685020eaf7381bfd54070d540a381e3adb01909d78eb8eb9,0x1546b7b5502f475502f7ddf6bf248d29dd238a4827f29303f266e,0x2ded7a3aa357bea815f92a7d2fcef7,0x5bdaa8d7a3aa057bea9d5f6ada56ccb415a3126923891a879c3c9010802410368401f0f16ef89a08806df0f73a8ce7e7437098c05156d844422219d0400a,0x2a49728a92161aa7158409e167b0f0236c3d1160eb9736a2c937249600539f4fa47d0234b6784e2d886c187c83e2df439f9d0dc26f0476ea905464a3712bb619b8e9b576e3c3d44ca2b111a21110ce82,0xa081b42440757acf50046ff5842040e1ab0d25db815ca2a4952439c1e361af]
def reasons39 : Array Nat := #[0x1728a92561aa4858429d967a442220084cfbeda17579bfce1aeb94dcc3d914c0106d83688fb47e23e443d5b8eedc7823c3d35ea264e527094567fa4ea088c442d84138b621b06e9a39f9d0dc267c93e638f910888674143be1cb0e38714365b590b7851b55db9cd4785137360e905a,0x153b29217aca495e5b945e7cb0d22aac20dbeb3d,0x30f4736a2c13728b273eb824fa47d03a6bc10f9073e4d79f80eaa2204e08d105ea44e22009d48cd0f875e9e58f3aedd455864db08e9a234b6784e2d886c187c5be8d420f7a21110ce82877c3961c70e286cb6b216f0a36abb739a8f0a26e6c1d20b50f7,0x22aa3d01c20f2c6ff3cf1c449344fe48e2d1961a91a5a0ac212fab6659e91088824405152899b60f0f4533b71a48dc76dec3e51080cd4433a0a1df0e5871c389b08e9a851b55db9cdcd6a3b6b1b5b0b785141d20b50d9,0x4e8473f7079d593728bc4d7bc293889de6d8277c07adfa6fc22bd19edac,0xa025004efc41027488849554bea469b4291b75793bcdfe7585431c60e7ea820159d09566e0f,0x14aaa749234f1548fa920a1ca9f526007890c8c387e2a055420064e7b4ac91216e591ac1de54db945e91f115e8cf,0xbbf123480948d9d609de73f0d9a008e84b20410383df70da1461b4a9d5e48637fa930e30a487073c5564244023343f53949d4111ba69b9a8ca00322f515e8cf583bca95baad479136e45ec2f776821890cc47c,0xa46923697c27790fd50d0de54111555666be,0x2fb8227119a1fe8c369512182d068c5712b7de4c45387f0bda1f6db756ebb4160ead44313ca9e448666dc91f1450a26516b6f408c0066c23a69b9ad9e46522bd19edac,0x4f944ae3e4a2d4fe68b01902391cbad84,0x455475d3f99cfcf927413e5143095c8b54583b9db8f1011fb2d6d7debdf1948c057eaad951d9155bd2f3e5e5af59464afb5232d055bee6a5a22b8821ce4d725b77db82ad756c3c895a83d91cd2b7439edf4,0x27093b01ff8e7e7c93a09f29c164ae45aa2c11c879d3d19e58dfeebd758b6bdb4cd84,0x4e8273f7059d7116a9b945826bd1bc9c1,0x13879bfc9ce70857136c15be64257d910a2082b275e9e58f3adaa17b8be9a7cd1a,0x27c93e51fe495c2b245ac4104268b02212390cc510517bc169be8d1a,0x5810c0f6052d40ca498d590261820098c,0x274139f9438eb8b2015785a10ae855421a11097110748fa4693a4b214b0b9ed3969b94d9272935e9d44e1441a206b235a02c1db8ef2e7950425b82dae82d3735be8daa,0x5040da14013abd0246ff7391c4d46a75d3b6b938e7eb233a0ac1dc16b0e45a8ccd160068155a37a20d10372eb611be82f6083351c21e44257dab7d5c4e4b6e6c1685eed1a,0xb93946ab237392c1d024b0e3ae8ccc554ecb3f99cfcf927413e5382c95cd7a45a90e1160802730bb9d032dc76db4425be82f668d0419a8e10f51f3c955beae2725873db9b05a,0x539e85677daa8908691a540a12523ea8d26e16c5bdab2013cac1d6d8b22,0xa46923eefb2d8aa81640a81583aa35624ded7a3af7d7e4afc6ef89a22168084012081b42156797803c602a3541a2391dca803458201d16ae0171b8030f947c925c9fcdd34b415a23934884afb56fab89c96dcd,0x89b9bc66a158cac4516ab074582c8ddcae4e,0x250e3a0a47ce7e91a3aebbe1024810,0x5c1674145a9cfd16076d4701c4ce1ae04,0x5502aa2546c439bdab2013cac1d6d8b2273928d621af11,0x1745afc916abdf4583d1ddd0ded190aa35e3aafc540b77d54026888839c10208024103685d5e6ff887b6c00d2320155c431cbad845213a6821eb415a23934884afb56fab89c96dcd,0x17272c8d46ab077392c490243293aeb7b4554f473f9af7ce7e7c95f91d04f94e8b70592b916a8b04012bf1dce81951cb71db6d1114e52752214a3e593bc95610adf585ab8821ee4c725c421450a2651928ad46e2230e7b7d1cfb1023130bd9a34d840a7029db5510086c841a146d576e73735a8e8ca87d22bd19edac85bc28a0e905a,0x29b24d7b9ed382b21220303c8aaf2b584302161ac0a32b99482ceae2881ab7d60edc77933ca86e81096e0ba69b9adaa,0x2ee71fb371d6b71014582fbc6028b55ef8558d42bf557f9155bd2f3e1342f2dbbebd657e2bed682adf5a22b89c9ae4b0e7ba69b9adf42299115afed9e,0x122ab03de56c08584302961a30d27d93f89e871137f9c205544936d81e815c491c3211e595be91a6924234cecafb4beb71db7a44222028b5454a2651444522264538894408c4c2f668d44011950fa6fa367a1b28af467b6b216e1068518539aaf0a26c2351db9c1d074d37360e905a,0x53ae9ca6dc273c8f2df9]
def reasons40 : Array Nat := #[0x14eea7d53e009817b80fe22cb2e22437788acb0849daf61e7eb0c48caf2ca3ae1049baf49bea02e28c1454e3049237f813893a7066c23619b9adca6d5b7f9bdc164,0x15e5af617a4dde28aa75cdec9ca379a749b606f923b80f5d20164,0x48acf2c4f82c213bab0c4f6125c1207d2,0x2af2487aad51d4a824762a15bfe48a025a2c51608dc,0xaadd578f1f24723d530e48a4c306c5330bd25e9af2de7e4564f827753d9119,0x29864cca61cfa448e3bf2af0eecab73bcbc7dc208f52452a15504aa488da3a5206dde12f115cd609d188d02453a49ce4e527505ef11856f3c8da544850b2ba402c8dac,0x9dd8ef877947738411d3116481b7797b0bcb5e92845e16a0f50837ed1142f66e5220ddb2dee,0xa40dbbc8e95b1a3d5682f1f5a3aadc2e8abc,0x2bf35efb7797e099c4cda61930e48e88f111c91428a0b506c4d5eb0b5e92c21796f2c79f91584504546bfc47223adac88b91bdda0f3b4312f150ccbc923e0594d5a9a76e237044aee9a0833b0da3679783b351db3846512d9b2db9ad8605242a9b9c7c87642699e04dee,0x129aafc17a4bdf5e5afcd7b0dde22a28e946ea3251ab8508def3b5e2af24a66037,0x9dd8efa77a695b85139ea354e528c93a8a37,0x5bbcbf35562f7c88ebf01452b157a4bcb79f91584504546bfc485e3c46f79daf15792ab41ad9d5ce7e74389004505eeedf555a21156ea824432ae150649224011fc8fa0426fb348623e22b6f73619d86d1b3cbc1d9b9b05a6ce36f6154dce,0x11d121e119a8724578be50f8314461a7d1e30a7178da7754909e252491f9fa02fc38db6e1358f034d33f3d34eeb3,0x8e890f08cd17c8c513e8b7e4eeadd13fab7945d3b885f887245784710f88c35583c61e36a825242a0d49247f728b7d9a431237599c00eae70439f87f48b646f01a9d0c3e21f27513a3dc26d9a891349c9081950c9b6f6154d846e74455d86d1b3cbc1d84b66cb6e6c1d1b0d05a,0x13c71c10eec7003bd9c6dc30db8237a7115f09af56fa6e55c4e0f28c00ace306ff38343edbf0dcd,0x178f2a0939ea84695921cefad2a3bb26e4ef6e9670c11bd5f0adf57118c93809ca4d7a7513842f717b4494446106761b46cf2f0766e68da9a8eadd56a3c89b82ed043121988f8374,0x248e4c3aaf130cab74ccab0d1948c3134a2bdbc08cf4bf36b123470648d9bfc9187180d99218a301685712b7de4c46f2343a69b9a37456eab51e44dc1,0x1467b6b115e7064619bfc90e7180b59469616b08605bcb18104567a508a08a8e9e74b449e24cadd56a3c886e8dc1,0x11d121e14562f91bd27d16fc45b237b8613ba77b4fa9dd8a5478e4391c11dac70004c1274e38d2402291216e8dbd6db08756f6a2d51528994503d923e37d9a4312889211944b66cb6c2361a22aec368db6f1d8279783b37360e905a,0x1606301c87ac0d4bc1b1db08d86,0x9461fa04658951c605f86ff38d9c19b704416d63c214129794bea7792349df48db4b09181725a8ad01e5cdb923f2925490a766deb6ace38eb33802b88e08adf294abec8b646e233b67a252e9a6e6c1d20b5115,0x27763bc1e05c189cf47627291d49d7488b6c0e102b275e9bfcf2c70f3ce8be9a7cd1a,0x53949d74e7b6c0f0270837f8ac8e30ecb3c69f24eec7ca3bc0195c18dff47623a922d12c6d7371c2124e606e82a8fa07c876439f8156dde59cac216186556fa993db541644d3a699e04dc4,0x147638311d47784891dd95e47813368abd39c832418a00d0084b74c5a61931c9cf4f627893949dd4ea27c225ae7e11411bc8acf3b328bcfd78a4625e5af25b1abd26fa82acc9c64f0b2859134e7d04d31f21e04ec86d536b95bcf235a8ad01e5cdc1,0x13ed8adcf907083e91bfc93270f05693a93f89e2,0x2f185240c0d4927672751c3cdfe70815a27d13bb12f35bb03580ec0c220a705b5eebd3cb36c0f3a9ac781a2ad35e9a64421cfd36445b237a69d10c74373dba89d1ee8270987bdbdd12e5a8ad01b8ef2e1c40425b82d3a6c33a69a7a62668fb6a9b9ad84,0x249b4c42d1d30cb414c92d9d7ecbef5efa791e8a9dd6f527d14f22f9180bb7d156edd4421f4910c688233a9d9b08d1a1fb9f21d90dee22daf2578af3b6c30c0de3046f,0x45547083d01bfdb60796388990a11a67623393dcd108864423b71a48dc76deb755ca8dee,0x5bd4a3b5193d14602a355ef998969cbf6233ad003d61fd5a8b945492a48898c4c9c9c1e90f92f2578af3b237b6183a0df3,0x28ec70623a8ef0eef3bb1f58f044ba08828d4fb0a6774198c8d160dc528221948e88452abb7c56433217bb469a3edaa3e43b21468e4a,0x2bcb5e93cfc3e8deb727a96d46aa476b829403e0e4a,0x5dde9e5533a77548e9f04caa96c8ac9866f63cfd316f464752f2c96eb3e5efa3b17a4df55842fa1a721f458607d40ae0e3727b940158e4e]
def reasons41 : Array Nat := #[0x245679fa7c17969dd5e92795326995,0xa72939c9d433691508d4f2f5a0ad1c9369884c344dddd48b04593a0d46b13624ca8d1c941f989aa8c9476de8,0x14761440ef08ea2321dd9ddee6e3c1299cfac2ab523a0bd4b68036f62011e8c4b75efb7d57d01f40fab93c220e504c5a8d530ce83345a6641b87d289c1f60c6513589a28d148ca3275ea8ecf2c2fe1809e75a5ed1f6d53929be47d03e43b21bdcde8,0xc4d00d031d417a00d008dff47623a946491651d37797b0bcb5e907d1c9ee54,0x22b237d3b2cde67c937a9f289f04af5e92f2d7b031d6ef28dd474a3251ac4e874ae54,0x8aacf0482f3bb200cef08043ec3831bfe63247629411d4a4748b2955bbc4565ec3cfd796bd20fa393c220e4a,0x9a297e0bd25efaf2d7e6bd822a377946ea3a51928d627811489dba0d16a8b244322c11088e4455998e272e5d6c23619a3edaa72a1f21d90dee,0x148bb7791d4bd84762f2dbfebd203292bcf3c7ca3cb1f24f407f4,0x27787061dd91d87824751f61dda632531a94148ea5522b2f61e7ebcb5e939ac220163,0x4e106ff6d81c44c86677,0x4e106ff6d81c44c8a6796ef2fcd7bebf08a0111c51468a27c2f49796f3f22b08a08a8a3751b28c946b13f1908aa863b13e74183741b84924432211db811b692371db7ad5a89e895dd34d1f6d53929be4dca6ea9f21d90dc672a37b88ca25b365b67a266d86,0xafbd6cebdf5a0bd1568edea7299ae5506301541198154d1325e6af25798bc57a13cee2826cb6cf44cdb8ce5421eb7b9b08d86,0x29864c42648936bf65a3af7d682f455b337a84d2a794f237806029dd53ba2ad3e8dc73e93b745f2edc3e405f9dbed5476435c9a3446822da21110ce82181bc608deea2,0xb6c114c70817d8ad13f69f4,0x9f20fa47d724da6e53109af4c327113249f54f22776288aad5412a0d7ece535efad1de8ab416f53af56cc6ff53c9e5886e3213878c04f3af173b3bb751561950c9b611a3446322d9cfce86e134422219d04f1b181bc608deea2,0x13faa9853c8a474eea9613e8118,0x4eb40ef3de3b58f6a8723df21e05682f98a32649dfc98648d262123849b24c9e78f2c71e3d03b450c6864,0x54c2a4776ea96064231f,0x54563a21bd451d6fc4485ba08756f6a2a6e33b450c6864,0x2a615239fd54ae38922d25a8d9714948d247093279e3cb1e822906c75a3b035682c075b33030882a2a5133c3ddb8dc78a2b5ea28637d10e0c0d4dcf185242925ca2b0d6e32c21da2b3d4319c008da8644421f24e0873f22d91bc8d028f0672218f980353a1ba89d46e8271f384e2851306c209c5b10d836e73a69b9ad1a,0x14c326293244b44f22fb17ec9dd5efa7d1e8a2b46f53af54f27961809e75dd08e445822d495e7ca3e492e4fe61e6726373c8b627e5e4af15e7646f6c31049c96197,0x4eba32a39f98b4e82bf6285af7d16af45789a2c1bd4a4777429e54b03211900c7c55714b0cbb975b08d1f6d50c0da9ca4852639bc21a412725b7048b6bc95e2bcec8ded86,0x143c8de8600b7e43929616e8880523ade491ea5e6aabd89dce8e745822d495e7ca3e49fd1b9ed86,0x4e7e75d3a08ca4a16aff45ab7a9160f457742f7c352bf61fe3e506422aa8a6b71dab314c13f2f2578af3b22d91bdb0c62668fb6a9b08d4e2092cc88ceafb56fab89c961cf5842c2dc98dc1,0x4f944af3e4a2d4fe68b01902391cbad84,0xad7151ebf0540af7d538bf322b11514aaa37,0x15c9ae086feb8c478c2085fd15018323d071ced543921fddce8e7474a2c12148b50e7b6a9b8cb415a23935658ad96e3a91d4b314f180a8edbd0f425e62f343ccdcf5193c45672bd25e5af61b0cb2e1364539ca8dee1cd3755bbcad85842c2dc98dc17912b515ba3d9,0xafc0a1abdf3a0afcce7e4543aea8dc55431d89f015095f1516e3c53c65230156ca8ed464bd26f43c45796f4259caf6229cbcc5962f356101e6585b931bbcdc156c3c895a8e541ec8e686baadd6f73755b9ed86313347db54d84,0x5f78b4d227b03180e65f6069194ca2ae256fad01e4cf2e6e0b60db08daa,0x17932b7e29cae2087b92e2a6a2851334f145ae5d0c8b6122a446f,0x2f2656fc5395c410f7258565b9a46f,0x1530a91ddbaa581c48c01182cdc457a211194886]
def reasons42 : Array Nat := #[0x5f2eae20642b7dd00f26,0x13859d8d0007c43e49cfcf6a7ca3a09ef9c6ee0b802a2d4de68b037aa39c9e0f62247a2010e46ff43c9c506002dc52c291d5bea50571373db0c108313347db54d84,0x13e21ed49927be3859bfc5691464001c50df47c96358660de67ca33d1bd4964f9727d03883cb1588ab8e8945637a5bf11216e828010eadec88708d3cb1e81b34d59084371cc4cd1f6d50df44366c7606b01d8184415153719d34d840680355b9ed86,0x9a594c428d6d626dc8880604d7c5009649c027d0388c64a50523a96064231f15545641a1156363b03580ec0c220a8a944ca288aab719b9ce9a8a911bc8b63036ad3491b7a1086e3c55229462668fb6a9b9ad84,0x53ea9dd3fda7a4e0e2ae,0x14d7a7093803313aebad22b667a3d0afd8f2c6ff5efbaf9d64f453800d005e23ed3e49c08e7eb7e3e50094e82b7471bb82d6f03e945a99fdf188b0232ba0019e8e733983210c8863761bb45ca915a204916c8ded836e7b619b9c79783b1899a3edaa6c2454a294dcd,0x5610f2d5858dd89d0787,0x539ee7e4e502ad3b09b217d26bd1c09c46d81c20f02dae,0x14eea7c13c44564c73cb130cb084c52c2c9686535a8ad01e5cdc1,0x29ca4e5a750cac4545a7ad01e5cdc1,0x14ea27284509d222b204de58f2d4012c2101eb0b8af994d816c087a545805642b08af1bfce1f15d6e09dd8ef6e1845822d5d14de8,0xac21e5ab0b51ab931dcb1615193af54767965140c04f3aa2647228b5a34daa45822d5d14de8,0x28f117f0dfd4aab2a22b070de58d6a,0x154c2a0565aa9c6ef115a2a0a55,0x5726b821bfae311e308217f459060c8f41c73b550e48808b1a3cd1d28fc3bf123db54dc651928f9d38f2d523a979664d9e,0x8c195388c25408e3152aed576ea1c8712ed6460a33d15e8844652218928b0b364ac21816f2c6041159e9422822a3611d35152,0x18b2acb1682b085a22c2c92a49446522bd17c2fe51bc599b9ed863bb1dedc30ed1431a1911ce3d6470b5bc3a03036ad28c947cee76e3c588c4cd1f6d536111608b57454549d381cf,0x158593f1610c0b7963020e224567a51bfc45045438428dc55431d3d01e58f3c3118b3bb450c6864473b6c11c0d246dea8c947cee76e3c588c4cd1f6d536111608b57454549d381cf,0x154e0c95502ee954b06b1dd10d6190bb450c6864,0x2a8154b2a71182306457a3d119438e24abb556888e94392d051f88808b29df891e79e3cb1e822d2f2d596373db0c1cf3bb1dedc30ed1431a1911ce3d6470b5bc3a03036ad3b9db8edb04703491b7b162313347db54d8445822d5d15152,0xa3289f88af8a03b862d23271550741da2863432239db608e0,0x2a8154e2a5460cedd4610e247188c176aa2bd10887246522191004942479e78f2c7a08b5ac2d61116a364b02d8104567a508a08a8dcf6c33a68eec77b70c239c606d5a69236f4344ee76e3c588c4cd1f6d536111608b57454549d381cf,0x31655962d05610b44585925492879e4651e5915e7a045f0c745fca378b645a1464a3e7738c0db8ed5a8b10f59b9ed86313347db08e9c0e79dd8ef6e18470b5bc3a0daa768a18d0c88e745822d5d15152,0x2a475312999dd10d6190bb450c6864,0x15330c1548e8c25310e31182ed5457a1c919488024a123cf3c7963d045b9b608e0692371db7aa2d51328a1c981e65e6af31b823037a13a79d2916d1bebb450c6864473a2c0eec8b53bd9b2dd14e1874cb67a2b91528a544ae22a1bf0e83731b9ad4783a373db0d05a,0x550ca82262aa8d08a46442194910a69cf6fa389ca4aa4d52436814d45bf,0x4de86f32693ab908ca893a5210d502561429aa79be846429c94e14a2a3570eb87134f170523a9a139c9dc4e5275012629176fa2111f68866f924291d29004d33c08e8c73e75c37b8ef277a,0x2ab755d2b1dc521b24e7a7393949d40498a4564086c425a1a1086ed26b12128ad252526f28d1be858e2c5c5c4ef2777,0x2a014ef22293be786738a7b436a6b3,0x53be9de704280557688a55b9e195929d22322a95546a82543131508a843429b7d22e674a41327750069f6402a3d5bc2a4d00a80844c4a486d045c0d62a6a2dfa6c934e1f6,0x5d9a8034f320195945e9,0x12692a24de8a81379aa85d5c8464e79d29086e272b0a14c360df48baa7753ecde15612add570a5170fb875c391740d3291ce961b253415e539c9dc4d7a729b709c24ea1e7012629176fa2111f68866f924291d2900150baf134cf023a31cf9d70dee]
def reasons43 : Array Nat := #[0x4584ebb46e273d3a29ca4ea024d0d8d624341739da48052b4a00d468df44159638b171763bb45c9dd4a46150baf1b5eebd,0x2a48524bc6dc3a9b94d93b2535e2914e0a378f9256d220223cf981f259eba3dc7cd9a8bbacadb5eebd,0x11300a152f06c18bb90f5b56ebc,0xa6e5d929af148a7051bc44253b3c6d490a4932b9f2511e7cc3703a3dc7cd9a8bca469238594586ac222f0a32441a8dd12e0b16d78a85d7aebc6e6351c4aee9a6c30a751cedcd0c9b4bcae8d84,0x5b7070e42c0b0c56a9d44ec2728dfe9cb384a1710bcde1421afdd094bdf26f2fa001adf42df12f8b789a7,0xa7293b89d42b08b0ce94eae6fa1bcca726f46b8133546aa3470e386e2f67cc3e4bb285427508b93ba948c73e75c2699e04dee3bb9de9b6e291,0x54b4de1523afdd4a2bdf2f4afa1be80762661328f986f43e49bcdd94eae70e0a8458717b05884505bca3778928ca2f82914d33c09bdc777,0xa91d4a2a607729a3dbe88f21ba96381b858b47495a510c439476a19910820d14a2189dbeeeb7163b41b16dee,0x53ec9dd6dc2798e1cebb,0x29ca4e8a750ab22c316145fdbc2bf75ef9738dfebe86fa1c600e05be2de1e34b7e164,0x4f987843e49bd1d946f3150bab81262c3,0xbb350069cf4033588bd2aca,0x1474a4012142a1429bb290867c94231f309a44ca5449bd15026f3550bab939e74a7139584360df48c135c146aa464ee28c9394a374ea0452302ab755c387dc3ae1c4d3c600eed17d148c5f8e8c9a639f3c09d70dee6f937a08a63b9083351d648d2f,0x4984a495869c25490b0837fa9d967a70e2211100586db84e0a6ad3589af4d326c934ee8f71c87bcffc7c93e638f9b08db7,0x14e0a6bc8849b953b3c6d490a4970ec611d922916db9f24f98e3e,0x256f524ad19490b4178bada486c466,0xa4210a2f17421a92108ca49269171161ab0859ec618e9073e3a790cdb485a43f887b8f927cc71f10e0dc0d9a,0x4b2891c586a46961097d59e91088808de6d33ac4dfe7056d6461ddc68af474a2ed1da86614a2189d80edf775bb4230a7974421e6d10c0733703a09c7cd9a8c19e8cf2d17a77415d032e1956c237384aee9a6c3114c7721066a38a751cedcd,0x2843425213c9bcde14811ddd7eebac3bb2f7d75078b5f43cd9be801a4749634b162cf222a3b510ca3751b0a51108a327183881db8a466f737548a63b9,0xa1189a4843385ac350a46ff5842424e20b3d4748b3c884440476a8ad4542941532899d7e0bf7879e5cfd27ec3fa1e6cf920733e61b81c7cd9a8c4b579dce0a3022b71db7adb66ad346db9c3b9,0x152d378548ebf7528af7c9a2be86fa01d89984ca3e61bd0f926f37653ab85422c3058845146ea3251aac8a2fcdf22298ee5a5edf058f3b95b82f2a,0xbb7d1091854431b81d04d9a8c5b7c1b64b1e7952c1e3105748c50a751ced846c33a69b9adc6,0x4eec7778c045ed34eda5,0x9330f986f46129f24de6bdf7653ab97ee2a1161b78416211452d28dd48ea32528a8d5c38291,0x4584ebb2ac9dd939e9d18b927294649d451b824c1622a175e1e59c467a3535059631a9a78c70a45b6e25774d3735b0d05a0832699e0429c05038c1bdcd47,0x5502a8954893f88760e100d2fd54a02d06efa91d476a3a53028c97beef347928d17d09a74749638b1a569476a2190cc43914a22110c4ef07163b7dda0de81dca699e0429c05038c1a8e91a49023a91d8d39,0x631eb24583bca9b8318e8c8292149a6702d997a5b0cde8229b8c4096e306f715d1b0905a,0x41269d4150a729d789cf3cb389cf4616e8c68dd9ae2291,0x24ca3e61bd0f926f37653ab85422c3058a75146e9ca519274946a55b727348232429176fa21110c58b0f937d2322d8682d37a08a6106718a699e0429c05038c1bdcd47,0x50944de4219ddd09e7764811e217582cf222a8dd46ca326f0a8d17eeba847496397bef366fa23b510cbe873535785288842bc15a6312e2076e046c1740a3022b71db7adb68c9b8c85380a071837b9baadca6c34169a8e4531dcb7180b004b,0x22a07193a083df194,0x319569b22cd1648b145846306f905a]
def reasons44 : Array Nat := #[0x40e679b71f1e5dbdcec372a4659a36dce,0x158a10ed60ebf55902f7cb62bef07f16bd5e2ade57524291ec8e957da3b55be294571386cad457f6ef90e5b82db914e1d195b0f217910280e7cad47183ae07b2add6f73611a8edcd,0x5b7070e41a8b0c56a9d44fc27293ba9cf37fa799ac47090069738f06070,0x2ab75652ae5ac4e264e7a6e53949af4ea2710126db81509e71d78291,0x4dfe7093871304586db85a22709388b414d7adb53643778cc9e8cf2d19a6d2bb35c36291,0x2a51523adb54c0b414792d111d28272b623b50cc43914a2189de0e2c768466d1d48eb41c03fceec8032d89ded00e27f2a117bcd7e5746c21d18e7ceb8,0x13849bfcb9270e22136e13829c4,0xab7d5c4afb25f910a33a9c1,0x126e1d0164084939f85a5086eb9712216c2da9b94d926be33cb23583bca9b82e1b,0xb8e53649d24d7a7293849d42ad8b0c58519f71d81b9b6eb23583bca9b82e1b,0x24c5422aa19086a824262acd1f8b21,0x919958cab355baa09576a86704381d3be9de783468516e76539f9d09c1e1ae,0xa10d09884947e1371e2ab2052405a549801471201293728c3,0x27e43e48b08f971a271dc68d63e58e0b8a70117a8ca47826bd15e8e94e22335200db81509e71d787963d1810db411a0591ac9160ef2a6e0b86c522e9a6e6a8a144ca2d,0x2a355192c89474b074812c8105a4dc401a12500e843700a144e8070539f9bfdd74eb16d3237886c9082213c955f6adf57123a4ada56a0ed23b50cc43814a2189dd6e2c76846923388b045ab8dce8c73e75c073db9ad9a8cc28a144ca2d,0xa94548eb6d5302d051e4b44474a09cad88ed4330a510c4ec07681e5e33679b41c20e48727764018830ef68076c01508bde6bf36286fc3a0dcd6e6351cae8d84,0x8a511daec04749e5d21079b428a0e5086803424a01c9b8e013a01cfcecc70f3829bfdd62da646f1109160f2557da2d486aadf71b87615c40542b502a50cc86276810e23491a66bd4695450a262ba28b5b08dce0e7b735b35198,0xab895be68c57e23292048af474a2ed1da294222bafd46c7975191e6d47c82d41cbb9d0068b0403a2d5b1c27f2f79a88daa1cf,0x2442515174944c79b7879e5dc40ebf,0x500e803700a0b0e802a139f82c51fa76d51ba8d85bca322b93ba147c4421fd3c955f6b5b56fad055c4b442b515b039e3f6,0x2447596b03d610c08586b0289a40782c81c2d5c46ff4812b7ce2859d2e92bec5b444222028d9456a2a5192899468a288d53b9d1608b571b8154b1c0604653b8d15e8e945da3b45291a98d404241460456e3b6f5b6cd5a8d3ba69b9ad9a8cc371820cd47,0xb4b453c042,0x10a1c65c77246911186084422716c4360c6f8ed1431a190afedcd6c2416a35916f,0x18c938c9c628b2458a2c22f4b073cb3ca8f46dc12de3929b0c106768a18d0c857f6e6b611a8ed780f93b7db8eedc6eaa21110c58b8d62699e04dee,0x24ca3e61bd0f926f37653ab85422c305884514e2a48524b87534f1ae148a699dbee3078137b9da286343215fdb9ad844422218b16bc95e2bcedb0d1ac,0xc5e960e7967951e8db64106768a18d0c857f6e6b612358d47,0x51bcda62203ac567a6ff5841c1561b1872ca3b8d2388af48d23a517695d476850ddd68b045938c83df1ac,0x27482691cf961a8463a7ac21086da459ea140fe318615210cd20a9070f71f24f98e3e,0x2b08586ac9cb282ed48e00a9234eb10622600dfe2a11521c15a38d78,0x95bd492b465242d054ecb661d98ed91748bb,0xa3a630f1b2771a2be3691b38d8a1985282c95bc350d0c4ec075abbaddbe63b768461636019574d34c0afedcd6c235e16e8b7e370221110c58b5e4af15e76d8645822c9c641ef8d61c00e080357099e5cf3607371f46bc446221138b621b06dce,0x15c12e3d71a3bb4aba57523491c2ca2c356106df59e8e78880a2a5130a44528f0f8d49fa9b8edbd8da9f24f98e3e8d79b38dc0f315e4add178ab7e79dc6b44462216c311a44e2d886c1ba69b8ced1431a190afedcd6c2416a35916f]
def reasons45 : Array Nat := #[0x5d927c91c91f315885e55f7af7d7ea45579f2f2dbbebd653ba9d956ea4855c2925c3ee1d,0x5576ab77042b253be9cf4ef27294149d76efafd48aaf3e5efaf2d7debd6,0xa7293ae9cf6efab257eabdf22aafa1e56abd5842add61aabb0b93821c0e9df4ef2826370d86,0x14ee2728ac2f053a50b26372db83ce1ec0f2c7ad7139e8dd8a16e35716f02ce1644d3b70636e2914d31cf9b8eedf7813ae1db8dee6eab7c83e41f1,0x534e9a6033a6ae30ae8f,0x4f2c79c3d1b6e0b889ac524a69961aa484d3ac214ed0f859e910889c21311035f637634976036122dee9a6e6c169d1e7973cd81cdc7cdce,0x1524a920a3cb0d53b1c61610bd637facf5796eb113abcf85cc3a6,0x132ba92561aa4858429d967a44222723791bed428dea1990c4ed0148c6f20b516f,0x11d121e14568725133b58522f0f3f8c6a4fd40456e3b6f5b6d1be4581f251647cc71938f83df1ba4422218b166e05e4af15e764452298de9aff1b66c3346db8ced1431a190afedcd6c2416a35916f,0x5160eeb45aade4d446d5,0x1775a2c08708b55ad96bd7debdf5fa8eede7cbcb5eb47015f6b4156f8a45688ae25e4b86cad856a5ba2f15bbedc16dcadf9e76ad87910ee40a6ad48cc0f64684add6c346b039edcd,0x174fb7adb8319b70da8a144c838516b71dd80ebf3cb9e6d072dcd,0x18d5850c77224a5bf10e56e8ef08e00a463848ea47583fceec8032d89ded00e2a913f9508bde6bf35111a44e2d886c1873dda286343215fdb9ad848d6088db351c1,0x47745d78d397786da36b1241e6dc3643921c1e5d450e2e716bb0144d1a4516b71e352d836e30419da286343215fdb9ad848d6351daf11c1,0x57ea3a05efabd57de3b45ad8eeda8c43879f46adbd6eeb46f2f2c76ef4945811097acd935f022d55f6be15a0b8dd5be1e75a201515c456c05495a9b9ed866e6351c39eed1431a190afedcd6c246b23828664313b405231c4,0x63563b71dcb665da286343215fdb9ad848d60920870f0e51328a238ad83,0x31ab0a1bb450c68642bfb735b091ac12410e1e1ca265144714446469138b622386d83,0xae09718b8f5960eed610c0f586b020b28c0a0709640880e9a,0x15c6b3f1704b8f1ddb03d810c0a3642de9148884443472238eb745bf47185420b17609c2cf2eae237f9e6d5be6ce38a17495f623e16d371c88439e22010e1456a2d5153c3944ca288e28a463891c38e0888db0c469138b621b06e9a6e33b450c68642bfb735b091ac,0xbc995bedc1571386cd62a2851328b5b8eebf,0x152a8ea148ef49528af816dabe15a0879d68856c51428991bea2b,0x9a315c48ca56fa2bde4c8cf4403b590e48781d1472d04e8664313b405231ca3cb9e6d052839401a2c100e8b513f97bcd44dcf6c346b03a0dcd,0xa77dc109de55dbc1956eb215631af88aaf2b5842c34b28b1f070963916e8ca457a3345aceb037f9c600562c270786b8ab49b94e026bd384b077952b755a8f226e0b86dc48168,0x4f2c79c3d1b6e0b829c460526bd8109b96079af9c48168,0x16dc2824f389de3cb277cf46e712e205c961ab08795915639c44222735fa39a1675712b755bead47933c89b82e1b514289945adc78d48d24522dc60833b450c68642bfb735b08d47,0x50e487f43c2bfc74cde979f2f2d7acafb,0x176b21c8b3a8780228e89b6c442515a8b5454a2651415a95c4adf8e821990c4ed08e7c7321a84531bd0f0e3931bf6e33b450c68642bfb735a8ed846c346b22de469138b621b0705a,0x1574ab78b4caed771a3dd15e8e945da3b42863b9414adf888a8035ba086500eb7b6e8b6005005ef3742e9c516dd8,0x1574ab78aecaec787bc35b7ad4a2b236e5ad6d4b,0x147b960d632dd0583b0f9640410,0xb7415d8f3756f2ea55d2bab,0x4784af8799b661c88adf5702dd56ecd677233705ad6d4b]
def reasons46 : Array Nat := #[0xb0f87cc3e4,0x2adc220231981e585223b74a3a88af474a2ed1da1435682b3de4029470d2bd5b2cadf5703919b98e440f1b73db0cad456d1691b36dd76043028b4d1d582d1c162ded7b6b33915b826ff38cb69dad6d4b,0x515e8c645dbc9cb0a3b5220374981ebf51ddc761e7cbdf6042f2d7d6c0a5ea1698bd88873e6a2103c67c976d15a8fd0db96ebab7d5c0e465682b3de40dcc722373db0c29470d1c14dfe7196d3c6b22ded968eac169af6d66722b705ad6d4b,0x28bb1dba2bd4caee35239a694a03dd,0x16e930f8b0a5804633c9d5beae0723373db0d05a382c5bdaf6d66722b704dfe7196d3b5ada96ee3,0xa2bd1771db1da91015a0acf7903731c882948b7b5edacce4570d3705ad6d4b,0x28e9476a3dc776b195c7911d704b07607ae2962ac082c196a1814dd007b169a3b6ee36b3abd55beae072347723aad962214749730b996b4b920e0a6ff38cb69dd5add714a45bdc3505a6bdb5995a0acf7903915b98e446e0b5ada971d6,0xae3c776b82607ae298105a860503d8b4cd6772347723aad962214749730b996b4b920e0a6ff38cb69dd5add782d2b4159ef206e639102868bb457c77452916f6bdb599c8ae1a6e0b5ada971d6,0x56f4b5f452302873cc08373b03dbaeb415a139215a0acf7903731c88dcf6c34169af6d66722b705ad6d4b,0x291a4aba47473a5a857a2e2971abd45c12f2d71ef3e1ddc77d1088878ef2dd16fa3b70a1a2ed15f1dd8ee2d956d41e18ed4764718ed54393b5a3aa59d6cb110a3a51ac6b3bab5baeadf5703919682b425682b3de40dcc7222e61732d69724373db0d05a1118a50522e1a382c5be3acd7b6b33915b826ff38cb69dad6d4b,0x2ed54390e31dac8c2076a2be3bd1dd6c241685351e08b7c759af6d66722b705ad6d4b,0x5da68698eba1ae3aa59d5682b3de40c286c341695beae07232b595a8ada2d2366dbae7058b7b5edacc6ff38cb69dc8adcc7223705ad6d4b,0x282d435a00d0d280776997bc7ca4428f13b8c5b48af37c2324de429f37bc78429ead1382888c7a916f8eb3531ab4d4a37f9c65b4edd882d35edaccad0567bc81c8adcc7223705ad6d4b,0x28072f7a00c88482d2cebb590e48783828a4474516f70d1bfce32da76ec4169af6d6656837315a23c38f1b91159ef20722b705ad6d4b,0xa320f728af37bb29994a6f27a09be17982df1c5af390f2ed521f0de96ca8723daabd18501e276b36b1d8ebc78ea88fc2c0e857202f19b26f286c93cf1b2f1e41e1c78d604dcf6c34169682adf753b66daf6b42570375daccdcc70d3921c8ce457223705b72d4c6b5b569a96d4a,0x2c0860830247b658d2b4ab755a8ad86ef300107cbe04432f8510863976fb7363cadee756a0ed078e43,0xc604eec1143bd28dca72a328c728d47b2dc770e386dc402918f33485b3cea46eab8c1bdcead,0x14fb37853bab654f42d05596b4555b85c1574e294e7a7293aee9776720ed078e43,0x2c0860830247365be4209e8cf2c5593ce0235b711e8148a1b10d0ed22b4ab75bbcad436e3c886ec9a76e2b711b831e78f2bb450c686475220ed078e434d33c09bdcead,0x12b4a8d15baa3256a28d95b039f6ef300107cbe044321997c288443108f1dbeed0706b6ddb4d1e941da0f087adee721bab63a2d866e33b450c68642bfb611b9b1e5,0xacb488eb08607a40961ac0847496518148ed070964239044010d3a69b9b1e5,0x47768ed5c7a3a57049095c6a1492c684348d21192384d22ca2c356106df59ea32a3d670b37f9c505b48794390a99dacd356e31100ba46ce11fa2bd17c37d10dba69da286343215fdb08ae256fabedb9b1e5,0xa909464e6851b8b785b471437f9c14b3b1ec6e3b568cc444274d3b450c68642bfb611b9b1e5,0x205471ba21916a88445822a51c4213,0x13829bfe3507140a1b71c5b43b9472238d6fc8b05ba22d63806a237047b63dcd9a111873db8ced1431a190afed846e6c79453029714a0a45a351ea,0x63deead,0x90ed628bf5583a3d97beb20474afbcb628f42d783f871e8b579f22c17968e25eb11095f6adf571044dc9614f6efb705a9aad756c3c85e44ad41ecab74b16df46e33b450c68642bfb611b9b1e54432211dc0dee,0x509484326f213c0307053a01bfce7e7143b7371d2cede116d2fdd22abdf48123a97d0bac48d23b0b1aba849034e55e2f362d9ab78d44066032aba92148f6474a3b4772439222bb450c68646ea9d18e7ceb84432211dc0dee,0xb0418103db604b928b1a10956eb71d5a883e48b2b611d483b6ef23b1078c00746390db9b1e5,0xadfa3e4b741062dec434d7474d1b2e3e6be05f0996487ad866e33b450c68642bfb611b9b1e54432211dc0dee,0x18f93bc52288ea5d6a3b1750d3979b16ccd4405745aa2c91608e28fa47ce3e2be04431d197c288439f1965dc0eb821e88b5bdd1f014a0a5c53429868d47a9b8ced1431a190afedcd8f2b5e1b08d86,0xb694fe675151426e544c2aa4d7a8a9cb29c16d4b699d64eb137f9c14e7c7c92210180e8c7ca35138ddd04e7d6cd0341b9d1e5]
def reasons47 : Array Nat := #[0x8b68df014f6e0b5355aef22,0x2a4651939a946e75016d1be21c6df48f29cf9d70add56a47ddca8dee,0x137c0b686d69154b8a3a92348ec49034e4b671f80329d18e7ce5475c37ba3ecdeb7a4a2d57c00014582f85a340a0379239ccec675053b4b635829c37b8a7454029e6a3b7363cad84,0x5c3aa49148a69d49063c8d729c88d2df46cf088438ce986b2373a3cad3f6a9a699e04d7b,0xa1289bc8433bba13ceec9021521e255f80b90580b3c88aa3b51ba8d94648e951a23b4b1c3b9234b7363cad78,0x283e41d8f6d078c10721c7ed5beae36f09a3d7ee569459221910abdf60421991608845f430250c4eeb76f98f5da029114a35f038cd646e74795a7e18b6e33950ae6d535d6aea1e6c6a2075b4c9af6d78,0x2bdf5fbafa1bc2abe52d2add48eab8528b87dc38d536e3b881aa8d7b,0x22c275d9564eec9d14e7c5c9394a324ea28dc1260b1150baf0f2c7a38c6ac9160ea6a795269db831fd5242934d1e670718a2c91628b08c611a444225774d373438ce986b2373934cf020833951a8f1e50993505af85735d6aea1e6c6a2075b4c9af0e230c5b54db8ee206aa36ddc591fc8fd47e5b0cd7b,0xabc98208416041e8d8127962b11e70136db856f47a1e469a76e2b705c38a3551928e9076dde41e2f61c86ea48ff371dc411fc5e5af48a7828c8fd4795b0d1f968cb4cdaa89a678104d1a7ed7b,0x18f93bc52288ea47647cd75ad395f022197505b35f0a211e6d1f132cbb80cb829414b8a68530d1a8ff8190e8cdc603d1cf87fae546a9b479d7021574c35ee3ea57f8fcb735ac8dce8f289c5b10de56bc088db08d86,0xc38822806086d92b9be91e5699b951106ed9,0x16959df539e7766b11de959453955bb5c1570a3524011f5a430bd51936b1394a3785ba7502282f717b3629d3010672a351e4020eb6990719ac8dce8f2b5ee22b200,0x27763bc9dfca4adac85b4285bc2bf75efafa143aa176dc28608f2dfc9014805b0c1c66b2373a3cad3f6a034d1af80eb69935ee22b200,0x61970ca14643bd34edac0548bdc5ec0473e80bf9b54d1a901a2adb8e8a976fbb711088866e689c5b10de56c20719d30d646e70855b0cd543e43b2134cf026e30419ca8d7b88ac801a8f1e5,0x2862768219a406042249481038d1159003591b9d1e5,0x30e717b8b3ccb863c277438dbe825774d3735b0c1c674c3591b9d1e569f862daa6d1a3e81f21d90d7b,0x11593b2c9747c95289f2948f09852d371e12e30118e8b68228d516e6c795aa8e54,0x1865431a18862617b346820cd476e6b6123cad86,0xaf7d7eebe86f0997640e2fe6a983ada64d7b,0x30cb6d6482216f2095d6aea1e6c68f8621a885192063130bd8fa0d1a902837092520408303acf90d8a72a3551a64ec874c0719af71159003619b08d476e6b591b9d1e5138b621bcad78,0xb5f20b4d75,0x5b0720b,0x5b0920b,0x5b0d20b,0x5b0f20c,0x5b1120c,0x5b9f20e,0x5adb211,0x5d34d926e6c82a3cb20b,0x28af8eda2ec8823b6,0x58f0bcb6d12f55c8039e6e32291db68af4423b8d10ea565bd1695650b36606b01d819214523a99488e0c51c62bd55a2ad076aac215beacf4390a445283c56e62c255c11d5790375cf2eed62c53869c5e5662b29590f4e59d1ea28adb82db9022b53144cd6b6db356a3a6d4b6a546b08ce4682368a39b3cb745be91ba417211,0x27f03e4ade8f986c72673034e16c0737fb0305427141b011041622da6e3a8a9456a2d74d371a41b20b]
def reasons48 : Array Nat := #[0xa9d9490dbd5249fa8adc7c95869f31610e3e59ea8a1e1ea2690b3b450c68642bfc6b1d827973cd9748ad4ae256fabee41720d,0x2886442162ddbe3d96f7485cad48664313b42358ae256fabedb9b20b,0x49847093d19bfcf2c70e3ce0b0db70a05504a7793bee2a0b92d45680f2e6e0b875492a4853b1725b8f1a9148c861b8ced1431a190afedcd8d637d08ceb745be91ba41720d,0x5e1cd7c51348563a72192368a388ced9e,0x27c93f81f3454293a26b031164cda22be89a8bd6b7a5bc2ded232b744932df878046f909acda417211,0x148ca4892683bc58d2e4160eb82589ae30a0eb621418a284fadd7,0x25075c3b02d704c085c7bd287763ba,0x2c0b2d3b021626f4a5839119632aed47ba3a51daade90e911d5d321c2d2c84daccdd7,0x15b02e2d816b826042e41e943bc1dd05182868bb45222bd108ee3443c879b48448416a0a443a80359c201c73c21a6e82e55c84ea690d8f11676b83568ab41682b085c22b3c4fe2961488a51b98b42584b5a1e40dd86ebb599c34e2f2b39598ac83d46e0b6e408ad4c6b5b6d9ab4d4b6a546b1b3921a111c84e42320b,0x4342b784949311d967ea15c9f2506e81b3e6200d4e2f1b03b2019450a4826895ad49270b58595b8dfeb080febac56641da2eeb6996f28de775a2c116ae37401018d01ab745bf3c3d44ca2a,0x256e5a8a925680a487973c601a40be028812054d1ac,0x2b0b2b5ac207b2b322c5ade510ceeb44222c1dbe8b56f716ba440063910a51928eb7b5e4a464564b745e2a498c76b7e79d8f008df1ac232896e42720e,0x47789225c824657049415c62cb965920b,0xa408d988e922323b5e9521d6040a0d816da4,0x2a375190ded46b223796ac21616591912484dda286343215fc434e9a443221e41720d,0x15842c2de5a56b51aa8a1464a2651da8b9d44827401a01dc8520c,0xa8dd46437b51ac88de5b213,0x428c3bc45dae4115eb824652e1cb22507912484dd44da4,0x1364ae2d816b826042e41e943bc1dd05191da8bb474a2bd20cee39142291109225909b625d381cf10d0e79d34b0b584489dda286343215fe41b20b,0x52048e936623b488c3ba7a530218165914432211dbf2291bda8ad44ca282b5ac2d6112275bf2dd0890b7b10e886a426e9a6c9bb450c68642bfba8904e803403b90a41b20b,0x2b885ae2e097e0b905ef8ef17e61471dd23b51d29023660dec73ea3751b28c972aa355c1bcb5658b855842d04390b0b5a215acad8a2851320cd45522a4168a90173226159237ddd6828413a2c10068b5403ba29c8427d75135e24261cf6e33b450c68642bfc6b241720d,0x96317a4add5e5ab51e7ead722b0f1242720e,0x12c9b7d41b858c1ec95ad618b0b,0x141e380907677741f9dd854878b05c80681602cf52aa96d48edde5282f60ad2bcb58eaf4960e5b058b24292668e948ca3b52441471de2e4244643c5c1112041eb8c2220875ae857f7181d18e7ceb86f7163c8ca25b6bcacb161122d8d6483a41720d,0x55ba56956a29415b0a476efa9504da448,0x2eeb4582e2116ab5c2d82fc17bebf31dd23b51d2b414813779688ad82b62b507b2add2c62f49704bcb5c83cfc77892248ca50439eb2c58448b510c88476fb7ba41d20b,0xa3d91d2b3347690e8774bf35efafc09b68073a0200ce7ebd24161db57962a116d2f6018814f6ef37055aead8790bc895a83d956eb4c1da28634322cb241d20b,0xa0f1c0483b3bba0fceec2a43c582e40340b0167b7794aaa5b5ec291d796a505e915a4b19231698c8c165d22f9172cc961122d6bcc8b0b1ebba4432ecce8c8845da1cf9dbee747183ae1bdd22b0c28df5d332222b421990c4ed014b0a445280016bc367039ed646e706fc3a0dcc6a391944b66cb909b719da286343215fdb9b1ac907484a41b20b,0x4f365da3cbade1d80e2c,0x55bef265713704ad4e1b,0xa6e5d92ab43e4aa08f98a832f238794509a7,0x1150baf119a7964579e851945b62c7ab895bef264e03704d5ae1b91aa69935e9aa4e0b6de46612869db88544c1805152de96f6bc95ba2f156fcf3b232896cd972136e33b450c68642bfc83a41b20b]
def reasons49 : Array Nat := #[0x50068394039e6dc847976f73b01c5920b,0x18aeb86d450a2600e15d145ada46e3a0b5d7e2a43cb8268f3682541ca00ceec11a4039dee44ce4270c3a8a41b20b,0x5e44dc156a386d5ba3d9,0x25e63e62f48f92bcb7652f60542dde058a8e946f20e,0xa72939e9d4766c6050067764031de9c7ee1478f2a09506e1e,0x24cb3e61bd0f926f37653ab85422c36fa82c422923a51ba8c946b23b70e269cad32394d3371de04e206f73756470d78768a18d0c857f8d6348a46f20d,0x138736e05869d74ea272939e6ff71e1c240e0783,0x2a825423c78af49cf461a72915e9d7466b6e054279c3d89e58f5a7a3762c8f4502dde1aa9111672f2d59636ee4781321a548ddc441851beba6437e1d06e6351dda286343215fe35836074d373641720d,0x12601c24f466ff3cb1c38f382c36dc27093889af4dcb8942d720b,0xa73d394f1e4ebaa09b70a843ce3894f2c9b93d1a6be47a9c16ef0d5647cb39796ac2161723f41c3b350067764039dec6a8e9672138604f8ea26dbb6edb7a0a291e04c869523771106146fae990df8741b98d47768a18d0c857f6e6c6b241720d,0x122b24f1e7e9195e5a4dd7a4a12508a83d420e2b55e2add114f1f412118539e9d235827291f69d4474824d2002a175e1e58f46836766a0ae426d8974e073e46edcd748059241d20b,0x2db84eb9c393946ff4e79c61d7678d,0x4e1c6ff6dc1c2508084241da0f1c047773bb490856a00d25f1e8cf2cebc150824c586d3e,0x22a149e3af123279649b9e8d07c84141da0f1c047773bb490858455957927b156aaa45412a15c509ce4e7a7753949f04ea490c8acdde7962ce6426106768a18d0c857f6a3c8ddb9aade791b88c2cb20d,0x25bd5e91e8d7967965ec3af1bbc2a1921824d3a89ca4e7b8a02deb0c5844911c78805401c9042c888f441bb66472dee92036f5b4a0a26ddb6e5a4323c0990d2a46ee220c28df5d3246f91b48c9da2465431896d0c81bf36595fc3a0dcc6e73735a8f21f6ce486a359213111c83a41720d,0xc850deec0c379301cdf0c0d16d16963c4ee3457a308718ed54393b58b3ab785bdadd16fc46f234484c53429468d4915accdd73829bfce32da75683731c8814f568ab3de40e456e0b5ada962236a63569a9520b,0x190f20a5dc66f74579bc917c6f81be8b69da6869435b69089082d10ea00d6708071f20869ba0f355ca8a09c84ea66cf367648c3c40a7ae0d5a2ad05a0ac21708acf6cd9c15684b096b43c81baedcc37fb921c8ee457221c65b82da76a635adab4d4b6a5484c44629714a346a48b20b,0xa2111528865bd163cd8f20d,0x5818dd5603b97d81a4629241104cb4dc6768a18d5c429d432371d5be6763312bedd3520b,0x25ae45a81511609374714921b8ced1431a190aff20d,0x8b69caa6f85bcb704de46837401bdc53a29e92511956f646712dc9257929195ba2f1524c65b5bf3cec78046f909873e41d20b,0x5b8ce572e32e116f4bcd5c18ae56e8bcc5ca9ad96fcf42,0x5810c0b7a5164488cb0b3662c212052234169c14dfe8e938a23d1b8e2da1bd8e391c88e341822c100644845aa01c43a21a4653a29c851ee7513a95d346cb6cf3719da286343215fe41720d,0x4b6090a22223a6462b2c47a2f4961038e5e5ac2c226bd8726053dbbcdc16a6ab5d5b0f2256a2b747b2ed1431a190e8c73e75c37ba41720e,0x283c41db80907e0184a09d00e0abb639f9bfc89076e38a0b6843cdc748ca455228916496a3a9bbc4064762f6176ee385e5aec80cabd279c81dc1ba58c92735e64580564431d1910873e76fbae1bdcdd5926a2bd17c1850578df4554dc6768a18d0c857f909ba6437e1d06e6483a41b20b,0x26f816d0dad22a91847523b1c700653a31cf9ca8eb86f73a2916a8b0379239cdee29d927c9304b66cb6cf492db9ad479238a58522294000801452e29a14c0a65a352456bc088e41720e,0x16e0b5adc8ad4b,0x550ca822462aa1236df548d0a352f66c3699354dacad7b,0x15413c7950712123f91f48debad5d43cda4a514a928b59838cd656bc484c228e546bdc5be4a120b,0x248a47aaa15c20a823bcaa90eed1193bf02451d29d2480ba4223e8bd447b6e5a432534e527505ee2f66991f21d9088376cb859a328af77135f020cd486e33951dbe8844429214316d536fa1189b1a46f5d6aea1e6d2528a54945accd78909924838cd656bdc5be4a120b,0x188ec461b591174d3b7da41d20b,0x623c48e245261d50a98654105a9332aa40fc446d1d24610e3a404a7b11a56f447d39cdac791a23da429ca187813861a8093e9494d3a925417b8bda4aa46f5d69189750d8d79b37d24a4edf4422215a54d2e05212149084828a5494420cd4812c2009b12dc60e3062dc2c9a64419f202feecc70ab951accd656aa354da64d197813b65d902156be35ee2df2506bc484e41d20b]
def reasons50 : Array Nat := #[0x5b9ae9a8eb364a4ad20b,0x5aff257,0x4e00723380b1ac02e45b700b908b3e807224200c43a06141696741daed643941a10f03e91d14795ab2d4a6ebc945b82d6b6a5c836417257,0x1814a1e08d887259b3b5978e37a11fba1578cc296c9b649e78d9792cac215bead15680a44526b095700f0db98e1a2b31595c5eacf6e0b6e408af206b5b71db6d2518f2b52da95210908c95e41720e,0x579263c5e2b4fde76d7b229c745b24e9a6e6c83a4af20b,0x18f3350887a3a5756baaa4b68664313b4241d257,0x51088868dd162cdc8bc95e2bcec38c22a222914e3a31ac6b23739b2421612bba69b9b25a92bc82e41d258,0xaf857c0abf85a2add464ab851ab87dc3920d,0x5810c106048e6cb7c8413d19e58ab279c046b6e23d0dde36e0dd934edc56e2497934cdc741dbc09c4083c91cb7b9baae43756ba91d5525d148c9706f4ed1431a190afedcd92d46b24af20d,0x51948af2c7a33d81aed6603a1c95c4c0c43c2b7c89e3a28e84868aff1ac6c93a69b9b25a92fc82e4af20d,0x2803416a01d282e015971d016107055fb1cfd6166ff5ef9db5c98028758bd154502e61d3a8991bea2b1bd3b450c68642bfb7364b51ac92fc82e4af20d,0x12bab44c08a92916e0af152601452c2981502b08700a91d510b0c403bc4cb2644440196181ac584414a201e4cadf571163d1948af467bb58878872224115841c87810e889844e3a26bf4985dca1d06c93a69da286343215fe35846322d89fd792bc579db64c0da81e401203528e043775a2c116ae37031a5184b66cb930373523292614b0f024428664313b424b446f92f8a4641f20c908c82e41d20d,0x55c4adf2b53c986e8dc193111be4be8664313b4052325a,0x2a82556aa0d282e533f8ad1ce0ab415fb371cdfeb665ef9db8050eb113b3d15e1e2e61d3a8991bea2b6c93a686f4ed1431a190afedcd92d497ce7e7437099f24f98e3e45822c9c641ef8d648364af20b,0x16df065008c7eb3f8a1f1dad20d,0xaa0955aa834a095c0fe2b47382ad057ecdc737fad997be10975889d9e8b2641730e9c7448784394995e30a4852495b961a7c95841f3167ae3e93191bc8da28e6c93a69b9a9194930a5878125f4332189da029192d48364af20b,0x1401a0b500e94126dacb8e807055f82fd8e7e6ff5efbae9d62f451730e9e4beb2c6e6c96a417257,0x9db4e7e2dc3a029609b4a47403bc4d006586414912110021d43923790f0d42933a2c116a5ae6e0c7415f6f2b56f8f65610ae22c5c8b4b1e88644211880c4edf7398d15bdd266910a1992328624933b4052c2910e83b450c68642bfb7364b51ac22d8f01792bc579d91bd7a4bcb79f115451d25f92bc82e41d20d,0x26ff3889c50ed2c6b44017510e444843c0874744dc739fa8a9456a2e5169d0144ce01514201dc7ce3d40181cc0e28392e948d0f368663cbb7b90c4ec07163b41b9cd9274d3735b8c37a768a18d0c9211906c832417257,0x8a8519aebc4579e591947a32c797015c4adf7933705c36a2851309fd45721a6c93a686f4ed1431a190afedcd92d46b1792bc579d91be4bf268907495e41b20b,0x17571bcda206f42ea131c89079b10e9e5cd9656075fc6a5a48dc76dea8b544ca2870dc83641720f,0x24bd40b0abd00412a2db20353809474d7a465e14a094e225013bc2a66dc0a8d3beee43ce1ec5c548af3cb1eb42e48ca3d1bb142ce58f2e02b896a2adf5a03c99e5c3746e0c9ad81ac076060d8089ed7e9353649d34dc60833b450c68646a3c9a64d045b237c97cafedcd8d6496a41720d,0x191aa69935e9ab4e14868440d925e4af15e76349934916c8df25f2bfc6b045821c74d3735d1ea26516b71dd7e7973cd81cdc7d26c6e7496a4d120b92c495e41b20e,0x27b53e11ee8ec22a33848258dfe9f43872775a209f56dc27153889af556a6e4890f1b78c0875504a48365aa0d4930f870f38748da28e934916c8df25f2bfc6b0e7e743709bb24710ec63d71ebc0ea7fe6e3bafcf2e79b039b73a4d07c93e638fa4d8d7e1b149b5b24e9a6e6c96a41b20c905c95e41d211,0xa7f13ba7e74fa0b2458a70e37f9c249847a33cb3f70f38db84d63c0d34c9a79371b1d81ac07606113c6c526d3ff0e21b8eec675f9eb8f2eb0d3d79e6cf9273f58401d40e67cc3a1acf5c7ce13747c9b1b9c46d1473649d35269934116c8df25f2bfb73635925a906c83a42320b,0x16dc1f993887c94d79f3246a5e4356c6e944c884516a21934cdc72c5bc09c412396f73755b9526f9342f2578af3b23791a235925a92fc82e4af20e,0x1515a898744a2843c3a890e4dee44015adce85810f308ed79abcc74f3d0a42320d,0x282d023200d0f48079133909dad20b,0xa21910858c76fab75bdd27256a2b657a487f5e5a1c9e7e87822b0e94450de8938a1990c4ed06c93a686f4ed1431a190afedcd907495e41b20b,0xb71dd7eaaa3cbaa08f36a832e8387979adc15e63a79e8520d,0x16dc2710f389af3cb26e4f46e252e105ad616b087963705c36a2851328b5b8eebf3cb9e6d072c0b401b02100ef4a74b3909d4445493a3736417257,0x5bbcbf35562f7c88ebf01452aae4b120b]
def reasons51 : Array Nat := #[0x2ec93e48e48f98ac52f349d956ea8255c2a0dc3ee1e91cb71dc40dd5,0xa75dbbc9ca5b1a73d682f1f5a3aadc2e8abc,0xafcd7bedde5f82851426a0f50838ae4f0db83ce1e5888ee283d18a282de16a2de9abc2c89a76e249dd34c1f40f9bc0a472dee93aaf49796f3f22b08a08a9274148c9cdb3b27092fb7364b51ac92bc83a4b120b,0xafcd7bedde5f819e4cef20b,0x2ad456eab64b1887f14ec9e888e28a2d824291d28864789d1910837f39f3735dbee5475c4945bdcdd714bb7a08a822943921e074a29168d49e64b1257,0x2b087962c2d1005914149e791ce7966e69e820202aa6d2a688e289a137f9e5de02dc73829e611c08e4416b02d16080360422d500e8ca7a53a29c84ea293daf49796f3f14c0a48002d9d6e83a988a83eb457a33ddac87243c0e94522d1a93cc82e41d257,0x522e29d6ef47cd7b0be04432f2d7c28844752f48c72edf47649ec87adee6e6ba31d5b1e522b49f1a843a51140a60522d1a93cb67641d257,0x28794390de9100ed1414a18c53a86414bb741d4ce9e401a01dc84dee73a08ed79abcc7a149f4522d1a93cc95e41b20b,0x64b2ad05689c1559e6ff7901c58c4edcd6e499d24fc2e31e1b730c5423b7222f35b82bcc74f3d0a4faea81480a4c522d1a93cc8364af211,0x116e23c4eda8e939fa428e805ae26d2f5900ebcb401bcf90525836f4a201b82ad97912b515ba3d943f962cafebc95e2bcec8a727f0e81d18e7ceb84432211dbe29168d21c90f237a72a37b852f279906c95e41720e,0x91557eaf3e5efaf2d7debd62d796b916addf45819e11ce67614eca00e8c73e75c37b888abc95e2bcec8a727f92bc82e41d258,0x1363be8d81a45b73e114e4fe299603b0308831ee6e308b0438e9a38a1bfce0a7f13e49f31c7ced643921e46f4ed1431a190afe2976e3a2ad1088867414a04531279906c95e417258,0x148d25fd2384502ca1b825042a41101fc5154b0d3e4a2116107cc4432cf5c7ce825e4af15e7645393f91023dcdc61164a04438e9a76b21c90f237a768a18d0c857f14bc9e641920d92bc82e4b120e,0x9c44ed26ff39f9c50e80c6b26da01c3aa4444019618b08829224220043af2657dab7d5c458f606916c8a61d0768a18d0c857f908c836417257,0x5e56455584303d61ac082ca30281c25905712b7de4d257,0x500e5ef40191090525834404a16508dc7472a3911608b571b8151195283603b0304f88af43911048808be43cc7b86fa37a6e33b450c68642bf8a6052f2795e4af15e7645393f874045928110e3a6a41920b92bc8364b120e,0x9120cf421d635a689454a2e178b6a544c9a175928a13486ff3a99fdce0a73e3e4916c0c07463e547d9c6e8b537c22c1b82da7379239ccece820683a00dee29d1500a7a50d2811581899b9cdcd14d8a40002d1a93c914e4ff20d906495e42320b,0x143921e5dac37a742b0a5b24d9792cab7d5a2ad0382ab80786dcc37fb919c88719567b705b4ef206b5c945a972871488a4c52ed1a93cc95e41720e,0x2a825542a0d7a447f5e5b485e7f11f22b452845421612b8719aa6d7b1143ced78abc9361c5bdb24e9a6e6b591b9d20e944482e4af258,0x5284de148cafdd272bdf5b72fa16821f55a29260f2478f3c8386641d288,0x14a13785232b65498ad05596b4555b85c157448b3c88dda188dc5138ba90f1e79070c989a23a22a10b095c38cd646e70419a8e8f5474a40dbbcbd85e5af48d5228c69fb6b216e37a72a35ee2ded9274d3735d2f2896cf4a2241d20b92bc8364b1210,0x4e10db037f8aa922271189f3490f28dc76de8f6e19d0cd0538109c94d219459f4a5148fc474a40d22edde5ec2f2d7a478f4754474d5279047636b0518e197463a9216f28979daf157926c36cf08a842c2570e33591b9cd3f6aa1f21d900eb6990de820ce546bdc5bdb24e9a6e6b51e51120e906c82e4af258,0x64a514a0e345bdb24e9a6e6b591b9cbc95e2bcec8a728c944482e41d257,0x30e3877c80651adac1a48180d8663c2572f2578af3b229ca306f40eb72a34fda66d320e308a9af62168b7895db24d6474d3739b9b20b944495e41d258,0x5a9528e,0x5a9728e,0x63cb28e,0x64a328e,0x5ab528f,0x5ad7290,0x5acd292,0x5a99293]
def reasons52 : Array Nat := #[0x5b73294,0x5b83294,0x5af7295,0x123dca3a511297,0xb91a51d298,0xb91e51d298,0xc5be511299,0x55c129b,0x904652329b,0x561329c,0x5e7929d,0x5b2529d,0x55bf29e,0x56112a0,0x578d2a1,0xba164172a2,0xbca253b2a3,0x578f2a5,0x5b592a6,0x5dad2a6,0x858252d2a7,0x159b4a924232a8,0x1252ca2253f2a9,0x50e52aa,0x8c125352ab,0x91b25232ac,0x523b2ad,0x5dab2ae,0x52352b1,0x8e2e4212b2,0x296b9584abe5692b3]
def reasonsRead (i : Nat) := ((if i < 832 then (if i < 416 then (if i < 192 then (if i < 96 then (if i < 32 then reasons0 else (if i < 64 then reasons1 else reasons2)) else (if i < 128 then reasons3 else (if i < 160 then reasons4 else reasons5))) else (if i < 288 then (if i < 224 then reasons6 else (if i < 256 then reasons7 else reasons8)) else (if i < 352 then (if i < 320 then reasons9 else reasons10) else (if i < 384 then reasons11 else reasons12)))) else (if i < 608 then (if i < 512 then (if i < 448 then reasons13 else (if i < 480 then reasons14 else reasons15)) else (if i < 544 then reasons16 else (if i < 576 then reasons17 else reasons18))) else (if i < 704 then (if i < 640 then reasons19 else (if i < 672 then reasons20 else reasons21)) else (if i < 768 then (if i < 736 then reasons22 else reasons23) else (if i < 800 then reasons24 else reasons25))))) else (if i < 1248 then (if i < 1024 then (if i < 928 then (if i < 864 then reasons26 else (if i < 896 then reasons27 else reasons28)) else (if i < 960 then reasons29 else (if i < 992 then reasons30 else reasons31))) else (if i < 1120 then (if i < 1056 then reasons32 else (if i < 1088 then reasons33 else reasons34)) else (if i < 1184 then (if i < 1152 then reasons35 else reasons36) else (if i < 1216 then reasons37 else reasons38)))) else (if i < 1472 then (if i < 1344 then (if i < 1280 then reasons39 else (if i < 1312 then reasons40 else reasons41)) else (if i < 1408 then (if i < 1376 then reasons42 else reasons43) else (if i < 1440 then reasons44 else reasons45))) else (if i < 1568 then (if i < 1504 then reasons46 else (if i < 1536 then reasons47 else reasons48)) else (if i < 1632 then (if i < 1600 then reasons49 else reasons50) else (if i < 1664 then reasons51 else reasons52))))))).getD (i % 32) 0


/-- The top sentinel distinguishes a terminal zero-valued field from an empty suffix. -/
def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, word =>
    if word ≤ 1 then [] else word % (2^width) :: unpack width fuel (word >>> width)
def db (i : Nat) : List Nat := unpack 11 24 (clausesRead i)
def hints (i : Nat) : List Nat := unpack 13 101 (reasonsRead (i - 3095))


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


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3095 : Slice 3095 3127 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3127 : Slice 3127 3159 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3159 : Slice 3159 3191 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3191 : Slice 3191 3223 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3223 : Slice 3223 3255 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3255 : Slice 3255 3287 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3287 : Slice 3287 3319 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3319 : Slice 3319 3351 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3351 : Slice 3351 3383 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3383 : Slice 3383 3415 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3415 : Slice 3415 3447 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3447 : Slice 3447 3479 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3479 : Slice 3479 3511 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3511 : Slice 3511 3543 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3543 : Slice 3543 3575 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3575 : Slice 3575 3607 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3607 : Slice 3607 3639 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3639 : Slice 3639 3671 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3671 : Slice 3671 3703 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3703 : Slice 3703 3735 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3735 : Slice 3735 3767 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3767 : Slice 3767 3799 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3799 : Slice 3799 3831 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3831 : Slice 3831 3863 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3863 : Slice 3863 3895 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3895 : Slice 3895 3927 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3927 : Slice 3927 3959 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3959 : Slice 3959 3991 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r3991 : Slice 3991 4023 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4023 : Slice 4023 4055 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4055 : Slice 4055 4087 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4087 : Slice 4087 4119 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4119 : Slice 4119 4151 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4151 : Slice 4151 4183 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4183 : Slice 4183 4215 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4215 : Slice 4215 4247 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4247 : Slice 4247 4279 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4279 : Slice 4279 4311 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4311 : Slice 4311 4343 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4343 : Slice 4343 4375 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4375 : Slice 4375 4407 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4407 : Slice 4407 4439 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4439 : Slice 4439 4471 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4471 : Slice 4471 4503 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4503 : Slice 4503 4535 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4535 : Slice 4535 4567 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4567 : Slice 4567 4599 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4599 : Slice 4599 4631 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4631 : Slice 4631 4663 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4663 : Slice 4663 4695 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4695 : Slice 4695 4727 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4727 : Slice 4727 4759 := sliceOfCheck (n := 32) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem r4759 : Slice 4759 4790 := sliceOfCheck (n := 31) (by decide +kernel)

theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l))
    (inputs : ∀ j, j < 3095 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 4789) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices r3095 r3127) (joinSlices r3159 r3191)) (joinSlices (joinSlices r3223 r3255) (joinSlices r3287 r3319))) (joinSlices (joinSlices (joinSlices r3351 r3383) (joinSlices r3415 r3447)) (joinSlices (joinSlices r3479 r3511) (joinSlices r3543 r3575)))) (joinSlices (joinSlices (joinSlices (joinSlices r3607 r3639) (joinSlices r3671 r3703)) (joinSlices (joinSlices r3735 r3767) (joinSlices r3799 r3831))) (joinSlices (joinSlices (joinSlices r3863 r3895) (joinSlices r3927 r3959)) (joinSlices (joinSlices r3991 r4023) (joinSlices r4055 r4087))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices r4119 r4151) (joinSlices r4183 r4215)) (joinSlices (joinSlices r4247 r4279) (joinSlices r4311 r4343))) (joinSlices (joinSlices (joinSlices r4375 r4407) (joinSlices r4439 r4471)) (joinSlices (joinSlices r4503 r4535) (joinSlices r4567 r4599)))) (joinSlices (joinSlices (joinSlices r4631 r4663) (joinSlices r4695 r4727)) r4759))) i lo (by omega)) 4789 (by decide)
  have he : db 4789 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx
  simp at hi
end W93Proof

namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,22,23,24,26,27,35,36,37,38,39,40,42,43,52,53,54,55,57,69,70,71,73,74,75,87,88,90,91,103,105,106,120,122,138,171,188,291,292,293,294,295,296,297,298,299,301,308,309,310,311,312,313,314,325,326,327,328,330,331,333,342,343,344,346,347,349,359,360,361,362,376,378,381,393,394,397,427,429,444,445,564,565,566,567,568,569,570,571,572,581,582,583,584,585,586,587,588,589,590,598,599,600,601,602,603,604,605,606,615,616,617,618,619,620,632,633,634,635,637,638,649,650,651,652,653,654,666,667,668,683,684,685,686,700,701,702,734,837,838,839,840,841,842,843,844,845,846,847,854,855,856,857,858,859,861,871,872,873,874,875,876,877,888,889,890,891,892,893,905,906,907,908,909,922,923,924,925,939,940,941,956,957,973,975,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1127,1128,1129,1130,1131,1132,1133,1144,1145,1146,1147,1148,1149,1161,1162,1163,1164,1165,1178,1179,1180,1181,1195,1196,1197,1198,1199,1212,1213,1214,1215,1229,1246,1247,1263,1383,1384,1385,1386,1387,1388,1389,1400,1401,1402,1403,1404,1405,1406,1407,1417,1418,1419,1420,1421,1422,1423,1434,1435,1436,1437,1451,1452,1453,1454,1455,1468,1469,1470,1471,1485,1486,1502,1503,1519,1656,1657,1658,1659,1660,1661,1662,1663,1673,1674,1675,1676,1677,1679,1690,1691,1692,1693,1694,1707,1708,1709,1710,1711,1724,1725,1727,1741,1742,1743,1758,1929,1930,1931,1932,1933,1934,1935,1946,1947,1948,1949,1950,1963,1964,1965,1966,1967,1980,1981,1982,1997,1998,2014,2015,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2223,2236,2237,2238,2239,2253,2254,2255,2270,2271,2287,2475,2476,2477,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2767,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4357,4359,4360,4362,4363,4364,4375,4376,4377,4378,4379,4380,4381,4391,4392,4393,4394,4395,4396,4397,4398,4411,4413,4414,4415,4429,4430,4431,4445,4446,4447,4461,4462,4463,4477,4478,4479,4493,4494,4495,4527,4613,4614,4615,4616,4617,4618,4631,4632,4633,4634,4635,4647,4648,4649,4650,4651,4652,4653,4665,4666,4667,4668,4669,4681,4682,4683,4684,4685,4686,4698,4699,4700,4701,4702,4703,4716,4717,4718,4719,4733,4734,4749,4750,4751,4766,4767,4783,4869,4870,4871,4872,4873,4874,4887,4888,4889,4890,4891,4903,4904,4905,4906,4907,4908,4909,4921,4922,4923,4924,4925,4937,4938,4939,4940,4941,4942,4954,4955,4956,4957,4958,4959,4972,4973,4974,4975,4989,4990,5005,5006,5007,5022,5023,5039,5125,5127,5128,5130,5131,5132,5143,5144,5145,5146,5147,5148,5149,5159,5160,5161,5162,5163,5164,5165,5166,5179,5181,5182,5183,5197,5198,5199,5213,5214,5215,5229,5230,5231,5245,5246,5247,5261,5262,5263,5295]

def point16 (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag12 (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def atom (i : Nat) : Atom :=
  let n := physical.getD i 0
  if n < 4096 then .inl (point16 (n / 256), point16 (n / 16), point16 n)
  else .inr (tag12 ((n - 4096) / 256), point16 (n / 16), point16 n)

def asLit (v : Nat) : Atom × Bool := (atom (v / 2), decide (v % 2 = 1))
def model (h : Coloring) (v : Nat) : Prop := atomValue h (atom (v / 2)) = decide (v % 2 = 1)

theorem opposite (h : Coloring) (v : Nat) : model h v → ¬ model h (W93Proof.opp v) := by
  intro hp hn
  have d : (W93Proof.opp v) / 2 = v / 2 := by unfold W93Proof.opp; split <;> omega
  have e : (W93Proof.opp v) % 2 ≠ v % 2 := by unfold W93Proof.opp; split <;> omega
  unfold model at hp hn
  rw [d] at hn
  have eq := hp.symm.trans hn
  by_cases a : v % 2 = 1 <;> by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all <;> omega

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),true),((5,6,7),false),((8,9,10),false),((2,3,4),false),((11,12,13),false),((4,5,8),true),((7,10,11),true)]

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

def translated (i : Nat) := (W93Proof.db i).map asLit

def sourceOK (i : Nat) : Bool :=
  let c := translated i
  let r := guess c
  decide (r.Valid units) && decide (r.clause = c)

theorem sourceSound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    {i : Nat} (ok : sourceOK i = true) : W93Rup.Satisfied (model h) (W93Proof.db i) := by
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

end W93Geom


namespace W93Geom


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s0 : SourceSlice 0 64 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s64 : SourceSlice 64 128 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s128 : SourceSlice 128 192 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s192 : SourceSlice 192 256 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s256 : SourceSlice 256 320 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s320 : SourceSlice 320 384 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s384 : SourceSlice 384 448 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s448 : SourceSlice 448 512 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s512 : SourceSlice 512 576 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s576 : SourceSlice 576 640 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s640 : SourceSlice 640 704 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s704 : SourceSlice 704 768 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s768 : SourceSlice 768 832 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s832 : SourceSlice 832 896 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s896 : SourceSlice 896 960 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s960 : SourceSlice 960 1024 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1024 : SourceSlice 1024 1088 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1088 : SourceSlice 1088 1152 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1152 : SourceSlice 1152 1216 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1216 : SourceSlice 1216 1280 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1280 : SourceSlice 1280 1344 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1344 : SourceSlice 1344 1408 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1408 : SourceSlice 1408 1472 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1472 : SourceSlice 1472 1536 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1536 : SourceSlice 1536 1600 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1600 : SourceSlice 1600 1664 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1664 : SourceSlice 1664 1728 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1728 : SourceSlice 1728 1792 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1792 : SourceSlice 1792 1856 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1856 : SourceSlice 1856 1920 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1920 : SourceSlice 1920 1984 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s1984 : SourceSlice 1984 2048 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2048 : SourceSlice 2048 2112 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2112 : SourceSlice 2112 2176 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2176 : SourceSlice 2176 2240 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2240 : SourceSlice 2240 2304 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2304 : SourceSlice 2304 2368 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2368 : SourceSlice 2368 2432 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2432 : SourceSlice 2432 2496 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2496 : SourceSlice 2496 2560 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2560 : SourceSlice 2560 2624 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2624 : SourceSlice 2624 2688 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2688 : SourceSlice 2688 2752 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2752 : SourceSlice 2752 2816 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2816 : SourceSlice 2816 2880 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2880 : SourceSlice 2880 2944 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s2944 : SourceSlice 2944 3008 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s3008 : SourceSlice 3008 3072 := sourceChecked (n := 64) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem s3072 : SourceSlice 3072 3095 := sourceChecked (n := 23) (by decide +kernel)

theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin s0 s64) (sourceJoin s128 s192)) (sourceJoin (sourceJoin s256 s320) (sourceJoin s384 s448))) (sourceJoin (sourceJoin (sourceJoin s512 s576) (sourceJoin s640 s704)) (sourceJoin (sourceJoin s768 s832) (sourceJoin s896 s960)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin s1024 s1088) (sourceJoin s1152 s1216)) (sourceJoin (sourceJoin s1280 s1344) (sourceJoin s1408 s1472))) (sourceJoin (sourceJoin (sourceJoin s1536 s1600) (sourceJoin s1664 s1728)) (sourceJoin (sourceJoin s1792 s1856) (sourceJoin s1920 s1984))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin s2048 s2112) (sourceJoin s2176 s2240)) (sourceJoin (sourceJoin s2304 s2368) (sourceJoin s2432 s2496))) (sourceJoin (sourceJoin (sourceJoin s2560 s2624) (sourceJoin s2688 s2752)) (sourceJoin (sourceJoin s2816 s2880) (sourceJoin s2944 s3008)))) s3072)) i (Nat.zero_le i) hi)
end W93Geom

namespace W93Bridge
open W40Coloring

private abbrev On (g : Coloring) (t : Bool) (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → g x y z = t

private theorem spread {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

private theorem card3 {a b c : Point} (ab : a < b) (bc : b < c) :
    ({a, b, c} : Finset Point).card = 3 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne]

set_option maxHeartbeats 1200000 in
private theorem on3 {g : Coloring} {t : Bool} {a b c : Point}
    (ab : a < b) (bc : b < c)
    (sabc : g a b c = t) : On g t ({a, b, c} : Finset Point) := by
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ncc : ¬ c < c := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card4 {a b c d : Point} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a, b, c, d} : Finset Point).card = 4 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne]

set_option maxHeartbeats 1200000 in
private theorem on4 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sabc : g a b c = t)
    (sbcd : g b c d = t) : On g t ({a, b, c, d} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have ndd : ¬ d < d := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card5 {a b c d e : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ({a, b, c, d, e} : Finset Point).card = 5 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne]

set_option maxHeartbeats 1200000 in
private theorem on5 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t) : On g t ({a, b, c, d, e} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nee : ¬ e < e := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card6 {a b c d e f : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ({a, b, c, d, e, f} : Finset Point).card = 6 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne, ((((ab.trans bc).trans cd).trans de).trans ef).ne, (((bc.trans cd).trans de).trans ef).ne, ((cd.trans de).trans ef).ne, (de.trans ef).ne, ef.ne]

set_option maxHeartbeats 1200000 in
private theorem on6 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t)
    (sdef : g d e f = t) : On g t ({a, b, c, d, e, f} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨scdf, scef⟩ := spread hp cd de ef scde sdef
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  obtain ⟨sbcf, sbdf⟩ := spread hp bc cd (de.trans ef) sbcd scdf
  have sbef := (spread hp (bc.trans cd) de ef sbde sdef).2
  obtain ⟨sabf, sacf⟩ := spread hp ab bc ((cd.trans de).trans ef) sabc sbcf
  have sadf := (spread hp (ab.trans bc) cd (de.trans ef) sacd scdf).2
  have saef := (spread hp ((ab.trans bc).trans cd) de ef sade sdef).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nfa : ¬ f < a := not_lt_of_ge ((((ab.trans bc).trans cd).trans de).trans ef).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have nfb : ¬ f < b := not_lt_of_ge (((bc.trans cd).trans de).trans ef).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have nfc : ¬ f < c := not_lt_of_ge ((cd.trans de).trans ef).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nfd : ¬ f < d := not_lt_of_ge (de.trans ef).le
  have nee : ¬ e < e := lt_irrefl _
  have nfe : ¬ f < e := not_lt_of_ge ef.le
  have nff : ¬ f < f := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction



theorem eightAnchors : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 _ no6 ⟨h0,h1⟩ ⟨h2,h3,h4,h5⟩ ⟨h6,h7⟩
  have units : W40Rules.UnitsHold g W93Geom.units := by
    intro u hu
    simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases W93Geom.finiteOutcome g hp units with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h
    exact False.elim (no5 ⟨{a,b,c,d,e}, card5 ab bc cd de,
      on5 hp ab bc cd de s1 s2 s3⟩)
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,s1,s2,s3,s4⟩ := h
    exact False.elim (no6 ⟨{a,b,c,d,e,f}, card6 ab bc cd de ef,
      on6 hp ab bc cd de ef s1 s2 s3 s4⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,haxy,hxyb,hauv,huvb⟩ := h
    apply Or.inl
    refine ⟨a,b,{a,u,v,b},{a,x,y,b},ax.trans (xy.trans yb),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card4 au uv vb, card4 ax xy yb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans (xy.trans yb)).le | exact au.le | exact (uv.trans vb).le | exact (au.trans uv).le | exact vb.le | exact ax.le | exact (xy.trans yb).le | exact (ax.trans xy).le | exact yb.le
    · intro i hi j hj k hk ij jk _
      exact on4 hp au uv vb hauv huvb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on4 hp ax xy yb haxy hxyb i hi j hj k hk ij jk
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,haxb,hauv,huvw,hvwb⟩ := h
    apply Or.inr
    refine ⟨a,b,{a,u,v,w,b},{a,x,b},ax.trans xb,
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card5 au uv vw wb, card3 ax xb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans xb).le | exact au.le | exact (uv.trans (vw.trans wb)).le | exact (au.trans uv).le | exact (vw.trans wb).le | exact (au.trans (uv.trans vw)).le | exact wb.le | exact ax.le | exact xb.le
    · intro i hi j hj k hk ij jk _
      exact on5 hp au uv vw wb hauv huvw hvwb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on3 ax xb haxb i hi j hj k hk ij jk

end W93Bridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := W93Bridge.eightAnchors
