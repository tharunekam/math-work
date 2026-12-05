import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Finite case of Erdős 107 using W40 geometric rules and W93 resolution checking. -/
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
def lit0 : Array Nat := #[8862568449,8858376192,8661245953,8657053696,8870961153,8866768896,8665446400,8879353857,8879378433,8912916481,8912945153,8711577603,8946458627,8942266370,8954851331,8950659074,9013571589,9030352901,9063985157,8820645895,9122635783,9181356043,8711602191,9219119118,9256898585,9282048015,9340764177,9340801041,9365934097,9441431571,9441488923,9508540437,8837451799,9617592345,9793769503,9818939423,9818976287,0x25f417027,0x25f41b02f,0x26c41702b,0x27841a033,0x279c1d033,0x27ec1b035,8946585665,8942393408,9215021121,9210828864,9210865728,8954978369,9223413825,9219221568,9219258432,9240199233,9256984641,9282158657,9282195521,9013698627,9307299907,9307365445,9022091331,9017899074,9311565894,9319893058,9340870723,9340936269,9064054851,9366044739,9374502995,9386997828,9089204293,9085012036,9399582789,9395390532,9105989701,9416368197,9416462413,9424760901,9441542213,9441636421,9449934917,9458417733,9454225476,9487677510,9512835144,9529620552,9168910410,9592541259,9181495373,9617702989,9617825869,9651261521,9651392593,9676435541,9689028692,9735209045,9089241175,9772914774,9793892439,9819066455,9819123799,9835905111,9923922010,9965865052,9965951072,9181532255,0x25543105f,0x25544605f,9089269861,0x25cc34065,0x25c834864,0x25d435065,0x25e437065,0x25f438065,0x25f43f065,0x261434067,0x262837866,0x264835868,0x265837868,0x266838868,0x26c43806d,0x26c44606d,0x27783c876,0x27843d077,0x279c3f077,0x27a840876,0x27ec3f07b,0x27ec4607b,0x28544007f]
def lit1 : Array Nat := #[0x28b843884,0x2b1c4708d,9307467925,9303275668,9676566677,9676607637,9676607639,9672415382,9315860629,9680808088,9324253333,9689200788,9689200794,9332646037,9701785749,9710178453,9718530197,9714378900,9714378912,9722771604,9735356565,9764731030,9764731032,9399750807,9395558550,9777238167,9773045910,9408143511,9403951254,9785708695,9416536215,9794023575,9794101399,9789909142,9794101407,9424928919,9798301846,9810886807,9441714327,9819201687,9819279511,9836064919,9857046684,9873832088,9882224792,9517195419,9907267738,9911591067,9911591069,9525588123,9533980827,9924053146,9563343004,9965996188,9966143644,9999550622,0x254c7909f,0x25487989e,0x25547a09f,0x25547a0a5,0x255c7b09f,9651433637,0x2594530a5,0x25947e0a5,0x25c05f8aa,0x25c05f8ac,9399791787,9395599530,0x25cc570ab,0x25c8578aa,0x25cc600ab,9408184491,0x25d4580ab,0x25d4610ab,0x25d4610b1,9416577195,0x25dc620ab,0x25dc620b3,9424969899,0x25e45a0ab,0x25e4630ab,0x25ec640ab,9441755307,0x25f4650ab,0x2614570ad,0x2614680af,0x26286b8ac,0x26306c8ac,0x2648588ae,0x264c6e0af,0x264c6e0b1,9525629103,0x26546f0af,0x2658708ae,9542414511,9550807215,0x2684730b3,9563383984,0x26885a8b0,0x26b8798b2,9617916083,0x26cc7b0b3,0x270c5d0b9,0x270c7e0b9,0x273c600bf,0x277c6e0c3,0x2784620c1,0x27846f0c1,9529866432,0x2790718c0,0x279c650c1,0x279c720c1,0x27ac670c1,9563420866,0x27e4640c5,0x27e4790c5,0x27e4790c9,0x27e0798c8,0x27ec650c5,0x27ec7a0c5,0x27f47b0c5,9634738373,0x27f8678c4,0x284c660cb,0x284c7e0cb,0x28547f0cb,0x2878698d0,0x28846a0d1]
def lit2 : Array Nat := #[0x28846f0d1,0x2890718d0,0x28b4730d3,0x28b4730d5,0x28b86b8d2,0x28e0798d4,0x29487e8da,0x298c720dd,0x298c760dd,0x29a8798de,0x29a8798e2,9618006239,0x29d47d0e1,0x29d07d8e0,0x2a147e0e5,0x2a40798ea,0x2a54770e7,0x2afc7a0f3,0x2b0c7c0f3,0x2b1c7b0f5,0x2b347c0f7,0x2bc47f0fd,0x25c082902,0x25c08c902,0x25c08c904,9777459459,9773267202,0x25cc83103,0x25c883902,0x25c88d902,0x25d48e103,9794244867,0x25dc85103,0x25dc8f103,9802637571,0x25e486103,0x25e086902,0x25f488103,0x25f492103,0x25f492111,0x260494103,9852956933,0x261483105,9861349637,0x261897908,9869742341,0x262899904,0x26309a904,9894920453,9907489030,0x264884906,9920073991,0x265886906,9945252103,0x266c88107,0x266ca1107,0x266ca1111,9966217480,0x268886908,0x26bca910b,0x26c48810b,0x26c4aa10b,0x26c4aa111,0x270cb2111,0x2714b3111,0x273c8d119,0x275099918,0x277c9d11b,0x27848f11b,9924315418,0x27889091a,0x27889f920,0x2790a091a,0x27b48f11d,9966258460,0x27b8a491c,9978847517,0x254c9111f,0x25549211f,0x27ec9211f,0x27ecaa11f,0x27f4ab11f,0x27fcac11f,0x284cb2125,0x2854b3125,0x285cb4125,0x28789792c,0x28849812d,0x28849e12d,9928544557,9924352300,9936937261,9945329965,0x28b49812f,0x28b4a3131,0x28ecaa131,0x29089a932,0x298ca113b,0x298ca513b,0x29a0a893e,0x29b4a113d,0x29b4aa13d,0x29c4ac13d,0x2a14b2145,0x2a1cb3143,0x2a24b4143,0x2a5cac147,0x2a64a7147,0x2a64ad147,0x2abcb414b,0x2accb614f,0x2ae4aa151,0x2afcb0155,0x2b1cab155,0x2b1cb2155,0x2b24b3155,0x2b2cb4155,0x2b34b5157,0x2b3cb6157,0x2b50af95c,0x273cc2173,0x2628bc970,0x2750bc970,0x2750c5970,0x2758c6970,0x2778ba972,0x277cc9173,0x2778c9974]
def lit3 : Array Nat := #[0x2784bb173,0x2658bc972,0x2788bc972,0x2788cb972,0x2788cb978,0x2790cc972,0x266cbe173,0x2798cd972,0x2670bf972,0x27a0ce972,0x27a8cf972,0x27b8bc974,0x27b8d1974,0x26b0bc976,0x27d8d6976,0x27e4bd177,0x27e4d7177,0x26c0be976,0x27ecbe177,0x27ecd8177,0x27ecd817d,0x26ccbf177,0x27f4bf177,0x27f4d9177,0x27f0d9976,0x27fcc0177,0x2804db177,0x284ce117d,0x2848e197c,0x284ce117f,0x2848e197e,0x2850c097c,0x2854e217d,0x2878c3984,0x2884c4185,0x2884ca185,0x265cc5185,0x2664c6185,0x289cc7185,0x289ccd185,0x28b4c4187,0x28b4d0189,0x2688c5986,0x28b8c5986,0x28b8d1986,0x28ccc7187,0x28ecd8189,0x28f0d9988,0x2908c698a,0x292cdf18f,0x294ce118f,0x2978cb992,0x2978d1996,0x2984d2193,0x298ccd193,0x298cd3193,0x298cd319b,0x2994d4193,0x2994d419d,0x29a0d6996,0x29b4cd195,0x29b4d8195,0x29b8ce994,0x29e4ce197,0x29f4df199,0x2a14e119b,0x2a1ce219b,0x2a24e319b,0x26b0d19a0,0x2a54d91a1,0x2a5cd51a1,0x2a5cda1a1,0x2a64db1a1,0x2a94df1a5,0x2704d41a5,0x2aacd41a7,0x2ab4e21a7,0x2abce31a7,0x2ac8e59a8,0x2ad4e61ab,0x2b04d91af,0x2b04e01af,0x2b1cd91b1,0x2b1ce11b1,0x2b18e19b0,0x2b1ce11b3,0x2b18e19b2,0x2b24e21b1,0x2b2cdb1b1,0x2b2ce31b1,0x2b34e41b3,0x2b44e61b7,0x2b50de9b8,0x2b50e09b8,0x2b90e09be,0x2b90e19c0,0x2884e91cf,0x2884f01cf,0x278cea1cf,0x2894f21cf,0x289cec1cf,0x28b4f61d3,0x28c4f81d1,0x28ccf91d1,0x28d4fa1d1,0x28ecfd1d3,0x28f4fe1d3,0x2808eb9d4,0x294d091d9,0x2978f79de,0x2978f79e2,0x2984f81df,0x2984f81e5,0x298cf31df,0x298cf91df,0x298cf91e7,0x2994fa1df,0x2994fa1e9,0x27dcf11e1,0x29b4f31e1,0x29b4fd1e1,0x29bcfe1e1,0x27fcf51e1,0x29d5011e3,0x29d1019e2,0x2814f31e3,0x29dd021e7,0x29f5051e5]
def lit4 : Array Nat := #[0x29f5051e7,0x29f8f49e4,0x29fd061e5,0x29f9069e4,0x29fd061e9,0x29f9069e8,0x2a05071e5,0x2a14f41e7,0x2a15091e7,0x2a15091e9,0x2a1d0a1e7,0x2a250b1e7,0x2a2d0c1e9,0x2a290c9e8,0x2a2d0c1eb,0x27e4f81ed,0x27ecf91ed,0x2a4cfd1ed,0x2a54fe1ed,0x2a5cff1ed,0x2a65001ed,0x2a95051f1,0x2834fa1f1,0x2a98fa9f0,0x2a99069f0,0x2aa1079f0,0x2aacfa1f3,0x2aa9099f2,0x2aa9099f4,0x2ab50a1f3,0x2ab10a9f2,0x2abd0b1f3,0x2ac10c9f4,0x2adcfc1f7,0x281cfe1f7,0x2b04fe1f9,0x2b0cff1f9,0x2b1cfe1fb,0x2b1d091fb,0x2b19099fa,0x2b19099fc,0x2b250a1fb,0x2b2d0b1fb,0x2b350c1fd,0x2b3d0d1fd,0x2b450e1ff,0x2b4d05203,0x2b4d05205,0x2b5103a02,0x2b5106a02,0x2b6104a02,0x2b6108a02,0x284d03205,0x2b810da08,0x2bdd0e219,0x28b110a1e,0x297911a1e,0x297917a1e,0x28c112a1e,0x298112a1e,0x28c913a1e,0x298913a1e,0x298919a1e,0x28d114a1e,0x299114a1e,0x28dd11221,0x29a511221,0x29b513221,0x29b51d221,0x28f514221,0x29bd14221,0x290912a22,0x29d112a22,0x29d121a22,0x291914a22,0x29e123a22,0x29f525227,0x293114a24,0x29f914a24,0x29f926a24,0x29f926a28,0x294914a26,0x2a1514227,0x2a1529227,0x2a292ba28,0x2a3d1b22d,0x28f51a22d,0x2a5d1f22d,0x2a652022d,0x2a791aa2e,0x2a7d23235,0x2a8124a2e,0x2a991aa30,0x2a9926a30,0x2a9926a34,0x2aa127a30,0x29491aa32,0x2aa91aa32,0x2aa929a32,0x2ac12ba34,0x2afd1d239,0x2b0126a38,0x29391fa38,0x294120a38,0x2b1929a3c,0x2b4d25243,0x2b4d25245,0x293123a42,0x2b5123a42,0x2b5126a42,0x2b5927a42,0x2b5927a48,0x2b6128a42,0x2b6923a44,0x2b6929a44,0x2b792ba46,0x294926a4a,0x2b9126a4a,0x2b9129a4c,0x2ba128a4a,0x2bdd2d259,0x2a3d2f25d,0x2a453525d,0x29b53125d,0x2a4d3625d,0x2a553725d,0x2a5d3825d,0x2a653925d]
def lit5 : Array Nat := #[0x2a6d3025f,0x2a6d3a25f,0x2a753b25f,0x2a753b263,0x2a9531261,0x2a953e261,0x2aad32263,0x2aad42263,0x2ae93ca68,0x2af13da68,0x29f136a6a,0x2b0137a6a,0x2b013fa6a,0x2b0940a6a,0x2b1937a6c,0x2b1942a6c,0x2b1942a6e,0x2b4d3b275,0x2b4d3e275,0x2b4d3e277,0x2b553f279,0x2b913fa7c,0x2ad94da8e,0x2ae14ea8e,0x2ae94fa8e,0x2af150a8e,0x2b014aa90,0x2b0153a90,0x2b0954a90,0x2b194aa92,0x2b1955a92,0x2b1955a94,0x2b214ba92,0x2b2156a92,0x2b2156a96,0x2b3158a94,0x2b3158a96,0x2b4d4e29b,0x2b4d5229b,0x2b555329b,0x2b5d5429b,0x2b6d5529d,0x2ac150a9e,0x2b7950a9e,0x2bad582a7,0x2ba958aa8,0x2bbd5a2a9,0x2bc5582ab,0x2b4d5f2b7,0x2b055d2b7,0x2b55602b7,0x2b6d632b9,0x2b75642b9,0x2b9163ac0,0x2b9d642bf,0x2bad662c1,0x2bad662c3,0x2bc5642c7,0x2bc5662c7,0x2bc166ac6,0x2bc5662c9,0x2bcd652c7,0x2b45652c9,0x2bd5682cb,0x2bdd682cd,0x2b6d6a2d3,0x2b796bad4,0x2ba96bad4,0x2ba96fad4,0x2bb971ad6,0x2bc56f2dd,0x2bdd702df,0x2bdd712df,0x2bd971ae0,0x2ba973ae4,0x2bc173ae4,0x2bc175ae4,0x2bc976ae4,0x2bb974ae6,0x2bd177ae6,0x2bb976aea,0x2bdd772eb,0x2bd977aea,0x2bdd792f1,0x2bdd7a2f1,0x2bdd7a2f3,9210822656,9219211264,9227599872,9235988480,9244377088,9252765696,9261154304,9269542912,9311490048,9319878656,9328267264,9345044480,9353433088,9386991616,9395380224,9403768832,9420546048,9470881792,9487659008,9496047616,9529606144,9563164672,9680625666,9689014274,9714180098,9764515842,9772904450,9873571842,9881960450,9923907586,9932296194,9965854722,9999413250,0x25c032004,0x261833004,0x262833004,0x263033004,0x264834004,0x265834004,0x266034004,0x26b036004,0x27403a006]
def lit6 : Array Nat := #[0x27883b006,9680756750,9689145358,9714311182,9764646926,9773035534,9873702926,9882091534,9907261454,9965985806,0x25c055010,0x261856010,0x262856010,0x263056010,0x264857010,0x268858010,0x26b059010,0x27405f012,0x277860012,0x279060012,0x287868014,0x29786e016,0x25c08101c,0x26288201c,0x26308201c,0x26488301c,0x26588301c,0x26888401c,0x27408c01e,0x27788d01e,0x27888d01e,0x27b88e01e,0x28b897020,0x290899020,0x2740b8026,0x2750b8026,0x2758b8026,0x2768b8026,0x2778b9026,0x27b8ba026,0x2908c5028,0x2b78de02c,0x2978ef032,0x29790f038,0x2ba96a03e,9680756800,9689145408,9697534016,9714311232,9722699840,9764646976,9773035584,9781424192,9798201408,9806590016,9856925760,9873702976,9882091584,9907261504,9924038720,9932427328,9965985856,9999544384,0x25c055042,0x261856042,0x262856042,0x263056042,0x264857042,0x265857042,0x266057042,0x266857042,0x267057042,0x267857042,0x268858042,0x26b059042,0x26e05a042,0x26f05a042,0x27405f044,0x27505f044,0x27585f044,0x277860044,0x278860044,0x279060044,0x27b861044,0x27d862044,0x280863044,0x281063044,0x281863044,0x284865044,0x287868046,0x28b869046,0x29086b046,0x29186b046,0x29206b046,0x29386c046,0x29786e048,0x29906e048,0x29d070048,0x29e070048,0x2a787404a,0x2a807404a,0x2b507d04e,0x2b587d04e,0x25c081054,0x262882054,0x263082054,0x264883054,0x265883054,0x266083054,0x268884054,0x26b085054,0x26e086054,0x27508c056,0x27588c056,0x27708c056,0x27788d056,0x27888d056,0x27908d056,0x27b88e056,0x287896058,0x28b897058,0x292099058,0x29789d05a,0x29d09f05a,0x29e09f05a,0x2b50ae060,0x2740b8064,0x2750b8064]
def lit7 : Array Nat := #[0x2758b8064,0x2768b8064,0x2778b9064,0x2788b9064,0x27b8ba064,0x27c0ba064,0x27d0ba064,0x2808bc064,0x2878c2066,0x28b8c3066,0x28d8c4066,0x2908c5066,0x2918c5066,0x2920c5066,0x2978c9068,0x29d0cb068,0x29d8cb068,0x29e0cb068,0x29e8cb068,0x29f8cc068,0x2a00cc068,0x2a38d006a,0x2a78d106a,0x2a80d106a,0x2b50dc06e,0x2bc0e1070,0x2978ef076,0x2a78f7078,0x2ae8fb07a,0x29790f082,0x2a8117084,0x2b5121086,0x2ba96a090,0x25c081094,0x261882094,0x262882094,0x263082094,0x263882094,0x264883094,0x265883094,0x266083094,0x267083094,0x268884094,0x26b085094,0x26e086094,0x26f086094,0x270888094,0x27408c096,0x27508c096,0x27588c096,0x27788d096,0x27888d096,0x27b88e096,0x27e08f096,0x280890096,0x287896098,0x28b897098,0x28d898098,0x290899098,0x29389a098,0x29789d09a,0x29d09f09a,0x29d89f09a,0x29e09f09a,0x2a10a109a,0x2a28a209a,0x2a78a409c,0x2a80a409c,0x2a88a409c,0x2aa8a509c,0x2b00a909e,0x2b08a909e,0x2b18aa09e,0x2b50ae0a0,0x2b58ae0a0,0x2740b80aa,0x2750b80aa,0x2758b80aa,0x2778b90aa,0x2788b90aa,0x2790b90aa,0x27b8ba0aa,0x27d8bb0aa,0x27e8bb0aa,0x2808bc0aa,0x2818bc0aa,0x2830bd0aa,0x2838bd0aa,0x2840bd0aa,0x2848be0aa,0x2850be0aa,0x2860bf0aa,0x2868bf0aa,0x2878c20ac,0x28b8c30ac,0x28d8c40ac,0x2908c50ac,0x2930c60ac,0x2938c60ac,0x2948c70ac,0x2958c80ac,0x2978c90ae,0x29d0cb0ae,0x29d8cb0ae,0x29e0cb0ae,0x29e8cb0ae,0x29f8cc0ae,0x2a00cc0ae,0x2a10cd0ae,0x2a28ce0ae,0x2a38d00b0,0x2a78d10b0,0x2a80d10b0,0x2a88d10b0,0x2a98d20b0,0x2aa8d30b0,0x2ac0d40b0,0x2b00d70b2,0x2b18d80b2,0x2b50dc0b4,0x2b58dc0b4,0x2b68dd0b4,0x2b78de0b4,0x2978ef0c0,0x2990ef0c0,0x29d0f10c0,0x29e0f10c0,0x29e8f10c0]
def lit8 : Array Nat := #[0x29f8f20c0,0x2a00f20c0,0x2aa8f90c2,0x2af0fb0c4,0x2b00fc0c4,0x2b18fd0c4,0x2b30fe0c4,0x2b51010c6,0x2b69020c6,0x2b79030c6,0x29790f0d0,0x29e1110d0,0x29e9110d0,0x29f9120d0,0x2a01120d0,0x2a79170d2,0x2a81170d2,0x2a99180d2,0x2ac11a0d2,0x2b51210d6,0x2b59210d6,0x2b69220d6,0x2b79230d6,0x2aa1300dc,0x2b01350de,0x2b915f0f2,0x2ba9600f2,0x2ba96a0fa,0x2bb96b0fa,0x2740b8102,0x2750b8102,0x2758b8102,0x2760b8102,0x2768b8102,0x2778b9102,0x2788b9102,0x2790b9102,0x27a8b9102,0x27b8ba102,0x2808bc102,0x2818bc102,0x2830bd102,0x2838bd102,0x2848be102,0x2850be102,0x2860bf102,0x2878c2104,0x28b8c3104,0x28d8c4104,0x2908c5104,0x2918c5104,0x2930c6104,0x2938c6104,0x2958c8104,0x2978c9106,0x2998c9106,0x29d0cb106,0x29d8cb106,0x29e0cb106,0x29e8cb106,0x29f8cc106,0x2a00cc106,0x2a08cc106,0x2a10cd106,0x2a28ce106,0x2a38d0108,0x2a78d1108,0x2a80d1108,0x2a88d1108,0x2a98d2108,0x2ac0d4108,0x2af0d610a,0x2b00d710a,0x2b08d710a,0x2b18d810a,0x2b30d910a,0x2b50dc10c,0x2b58dc10c,0x2b68dd10c,0x2b78de10c,0x2bc0e1110,0x2978ef11a,0x29e0f111a,0x29e8f111a,0x29f8f211a,0x2a00f211a,0x2a10f311a,0x2a28f411a,0x2aa8f911c,0x2b00fc11e,0x2b18fd11e,0x2b5101120,0x2b5901120,0x2b7903120,0x29790f12c,0x29e11112c,0x29f91212c,0x2a011212c,0x2a311512c,0x2a791712e,0x2a811712e,0x2a891712e,0x2a991812e,0x2ac11a12e,0x2b5121132,0x2b5921132,0x2b6121132,0x2b6922132,0x2b7122132,0x2b7923132,0x2b8924132,0x2ba926134,0x2bb927134,0x2bd92b138,0x2b013513c,0x2b794f148,0x2b814f148,0x2b8950148,0x2bc163154,0x2ba96a15c,0x2bb16a15c,0x2bb96b15c,0x2bd96f15e,0x2bc172160,0x2bd975162,0x2878e7170,0x28b8e8170,0x2908ea170]
def lit9 : Array Nat := #[0x2918ea170,0x2930eb170,0x2938eb170,0x2940eb170,0x2948ec170,0x2958ed170,0x2960ed170,0x2978ef172,0x2990ef172,0x29d0f1172,0x29d8f1172,0x29e0f1172,0x29e8f1172,0x29f8f2172,0x2a00f2172,0x2a10f3172,0x2a28f4172,0x2aa8f9174,0x2ac0fa174,0x2ae8fb176,0x2af0fb176,0x2b00fc176,0x2b08fc176,0x2b18fd176,0x2b30fe176,0x2b5101178,0x2b5901178,0x2b6101178,0x2b6902178,0x2b7903178,0x2b8103178,0x2ba90617a,0x2bc10917c,0x29790f184,0x29e111184,0x29e911184,0x29f912184,0x2a0112184,0x2a7917186,0x2a8117186,0x2a8917186,0x2a9918186,0x2aa919186,0x2ac11a186,0x2b011c188,0x2b091c188,0x2b311e188,0x2b512118a,0x2b592118a,0x2b612118a,0x2b692218a,0x2b792318a,0x2b892418a,0x2ba92618c,0x2bb12618c,0x2bb92718c,0x2bd92b190,0x2af134194,0x2b0135194,0x2b0935194,0x2b3137194,0x2b4138194,0x2b513a196,0x2b693b196,0x2bc14219a,0x2af1471a0,0x2b09481a0,0x2b794f1a2,0x2b814f1a2,0x2b89501a2,0x2bc1551a6,0x2bc1631b0,0x2ba96a1b8,0x2bb16a1b8,0x2bb96b1b8,0x2bc16d1ba,0x2bd96f1bc,0x2bc1721be,0x2bd9751c0,0x2bd9781c2,0x2bc1421e6,0x2ba9531f0,0x2bc1551f2,0x2ba96a202,0x2bc17220a,0x2bd17320a,0x2bd97520c,0x2a792f21e,0x2a812f21e,0x2a892f21e,0x2a993021e,0x2aa13021e,0x2aa93121e,0x2ab13121e,0x2ab93121e,0x2ac13221e,0x2b513a222,0x2b593a222,0x2b613a222,0x2b693b222,0x2b713b222,0x2b793c222,0x2b813c222,0x2b893d222,0x2b913e224,0x2ba93f224,0x2bb13f224,0x2bb940224,0x2bc142226,0x2bd143226,0x2bd945228,0x2b794f22e,0x2b814f22e,0x2b895022e,0x2ba953230,0x2bc155232,0x2bc955232,0x2bd156232,0x2bd958234,0x2ba96a242,0x2bb16a242,0x2bb96b242,0x2bc16d244,0x2bc96d244,0x2bd96f246,0x2bc17224a,0x2bc97224a,0x2bd17324a]
def lit10 : Array Nat := #[0x2bd97524c,0x2ba96026a,0x2bb16026a,0x2bb96126a,0x2bc16326c,0x2bc96326c,0x2bd16426c,0x2bd96626e,0x2bc17227c,0x2bd97527e,0x2bc163292,0x2bd164292,0x2bd96f29e,0x2bd9752d4,0x2bd9782e4,0x120625420801,0x121625420801,0x122225420801,0x122625420801,0x122a25420801,0x122e25420801,0x123e25c20801,0x124a25c20801,0x124e25c20801,0x125225c20801,0x125625c20801,0x127a26c20801,0x128e27420801,0x12aa27c20801,0x12ae27c20801,0x12b227c20801,0x12b627c20801,0x12c228c20801,0x12ca29420801,0x12ce29420801,0x12d229420801,0x12da29c20801,0x12de2a420801,0x12ee2ac21801,0x12fa2ac21801,0x12fe2ac21801,0x13022ac21801,0x13062ac21801,0x132a2bc21801,0x13422c421801,0x13622cc21801,0x13662cc21801,0x136a2cc21801,0x136e2cc21801,0x137e2dc21801,0x13862e421801,0x138a2e421801,0x138e2e421801,0x13962ec21801,0x139a2f421801,0x13c230422801,0x13da30c22801,0x13f631422801,0x13fa31422801,0x13fe31422801,0x140231422801,0x140a31c22801,0x141632422801,0x142632c22801,0x142a32c22801,0x142e32c22801,0x143a33c22801,0x144234423801,0x147635423801,0x14ba37424801,0x14da37c24801,0x14de37c24801,0x14e237c24801,0x14e637c24801,0x152639c25801,0x154a3ac25801,0x157e3cc26801,0x158e3d426801,0x15923d426801,0x15963d426801,0x159a3dc26801,0x159e3dc26801,0x15a23e426801,0x15e23f428801,0x15e63f428801,0x15ea3fc28801,0x15ee40429801,0x12ee40c2a803,0x12fa40c2a803,0x12fe40c2a803,0x130640c2a803,0x132a41c2a803,0x13424242a803,0x136242c2a803,0x136642c2a803,0x138e4442a803,0x13c246c2b803,0x13da4742b803,0x13f647c2b803,0x14264942b803,0x143649c2b803,0x14ba4ec2d803,0x14fa5042d803,0x157e54c2f803,0x158e5542f803,0x15925542f803,0x15965542f803,0x159e55c2f803,0x15a25642f803,0x15e259431803,0x15ea59c31803,0x13c25cc32805,0x13da5d432805,0x13f65dc32805,0x14265f432805,0x142e5f432805,0x14365fc32805,0x144261433805,0x147662433805,0x14ba64c34805,0x14da65434805,0x157e6bc36805,0x158e6c436805,0x15926c436805,0x15966c436805,0x159e6cc36805,0x15a26d436805,0x15e270c38805]
def lit11 : Array Nat := #[0x15e670c38805,0x15ee72439805,0x14ba77c3b807,0x14da7843b807,0x14de7843b807,0x157e7e43d807,0x158e7ec3d807,0x15927ec3d807,0x15967ec3d807,0x15e284c3f807,0x15ea8543f807,0x15e2b1c4680b,0x15e6b1c4680b,0x15eab244680b,0x15eeb344780b,0x15eebc44980d,0x136242c4a80f,0x13864444a80f,0x138a4444a80f,0x138e4444a80f,0x139a4544a80f,0x13da4744b80f,0x13f647c4b80f,0x13fe47c4b80f,0x142e4944b80f,0x14ba4ec4d80f,0x157e54c4f80f,0x158e5544f80f,0x15925544f80f,0x15965544f80f,0x159e55c4f80f,0x15ea59c5280f,0x13da5d455811,0x13f65dc55811,0x13fe5dc55811,0x142a5f455811,0x142e5f455811,0x14ba64c57811,0x14da65457811,0x158e6c459811,0x159a6cc59811,0x15a26d459811,0x15e670c5c811,0x14ba77c60813,0x14da78460813,0x157e7e462813,0x158e7ec62813,0x15927ec62813,0x15967ec62813,0x15e284c65813,0x15ea85465813,0x15ee86466813,0x15dab0479819,0x15e2b1c7a819,0x15e6b1c7a819,0x15eab247a819,0x15eeb347b819,0x15eebc47e81b,0x13da5d48181d,0x13f65dc8181d,0x142a5f48181d,0x143a6048181d,0x158e6c48581d,0x15926c48581d,0x15ee7248981d,0x14ba77c8d81f,0x14da7848d81f,0x15267b48e81f,0x155a7cc8e81f,0x157e7e48f81f,0x158e7ec8f81f,0x15927ec8f81f,0x15967ec8f81f,0x15e684c9281f,0x15ea8549281f,0x14da88496821,0x15e2b1caa823,0x15e6b1caa823,0x15eab24aa823,0x15eeb34ab823,0x15eebc4b2825,0x14ba77cb9827,0x14da784b9827,0x14e6784b9827,0x152e7b4ba827,0x157e7e4bb827,0x158e7ecbb827,0x15927ecbb827,0x15967ecbb827,0x15e284cbe827,0x15e2b1cd882b,0x15e6b1cd882b,0x15eab24d882b,0x15eeb34d982b,0x15eebc4e182f,0x14da884e7831,0x15a69d4f1833,0x15e2b1cfd835,0x15e6b1cfd835,0x15eab24fd835,0x15eeb34fe835,0x15eebc509837,0x15eebc56383d,0x12ee40c4a841,0x12fa40c4a841,0x12fe40c4a841,0x130240c4a841,0x130640c4a841,0x132a41c4a841,0x13424244a841,0x136242c4a841,0x136642c4a841,0x136a42c4a841,0x136e42c4a841,0x137e43c4a841,0x13864444a841,0x138a4444a841,0x138e4444a841,0x139244c4a841,0x139644c4a841,0x139a4544a841,0x13c246c4b841,0x13da4744b841,0x13f647c4b841,0x13fa47c4b841,0x13fe47c4b841,0x140247c4b841,0x141648c4b841]
def lit12 : Array Nat := #[0x14264944b841,0x142a4944b841,0x142e4944b841,0x143a4a44b841,0x14424b44c841,0x14764c44c841,0x14ba4ec4d841,0x14da4f44d841,0x14e24f44d841,0x14e64f44d841,0x14fa5044d841,0x150a50c4d841,0x152e51c4e841,0x155652c4e841,0x157e54c4f841,0x158e5544f841,0x15925544f841,0x15965544f841,0x159a55c4f841,0x159e55c4f841,0x15a25644f841,0x15a657450841,0x15e259452841,0x15e659452841,0x15ea59c52841,0x15ee5ac53841,0x13c25cc55843,0x13da5d455843,0x13f65dc55843,0x13fa5dc55843,0x13fe5dc55843,0x14025dc55843,0x14165ec55843,0x14265f455843,0x142a5f455843,0x142e5f455843,0x144261456843,0x147662456843,0x14ba64c57843,0x14da65457843,0x14de65457843,0x14e265457843,0x14e665457843,0x152668458843,0x152a68458843,0x157e6bc59843,0x158e6c459843,0x15a66e45a843,0x15e270c5c843,0x15ea7145c843,0x15ee7245d843,0x144273c5f845,0x14ba77c60845,0x14da78460845,0x14de78460845,0x14e278460845,0x14e678460845,0x14fa79460845,0x15167a460845,0x15267b461845,0x152a7b461845,0x15567cc61845,0x15627d461845,0x157e7e462845,0x158e7ec62845,0x15927ec62845,0x15967ec62845,0x159a7f462845,0x15a27fc62845,0x15e284c65845,0x15e684c65845,0x15ea85465845,0x15ee86466845,0x14da88468847,0x14de88468847,0x14e288468847,0x14e688468847,0x154a9846e849,0x155698c6e849,0x155a98c6e849,0x15e2a1472849,0x15a6adc7884d,0x15e2b1c7a84d,0x15e6b1c7a84d,0x15eab247a84d,0x15eeb347b84d,0x15eebc47e851,0x13c25cc81855,0x13da5d481855,0x13f65dc81855,0x13fa5dc81855,0x14265f481855,0x147662482855,0x14ba64c83855,0x152a68484855,0x157e6bc85855,0x144273c8c857,0x14ba77c8d857,0x14da7848d857,0x15627d48e857,0x157e7e48f857,0x158e7ec8f857,0x15927ec8f857,0x15967ec8f857,0x15ea85492857,0x15ee86493857,0x14da88496859,0x154a9849d85b,0x155698c9d85b,0x155a98c9d85b,0x15e2b1caa85f,0x15e6b1caa85f,0x15eab24aa85f,0x15eeb34ab85f,0x15eebc4b2863,0x14ba77cb9865,0x14da784b9865,0x15567ccba865,0x157e7e4bb865,0x158e7ecbb865,0x15927ecbb865,0x15967ecbb865,0x159a7f4bb865,0x15ee864bf865,0x14da884c2867,0x154a984c9869,0x155698cc9869,0x155a98cc9869]
def lit13 : Array Nat := #[0x15a69d4cb869,0x15e2aacd386b,0x15eeac4d486b,0x15e2b1cd886d,0x15e6b1cd886d,0x15eab24d886d,0x15eeb34d986d,0x15eebc4e1871,0x14da884e7875,0x1526974ef877,0x154a984ef877,0x155698cef877,0x155a98cef877,0x15a69d4f1877,0x15e2aacf9879,0x15d6b04fc87b,0x15e2b1cfd87b,0x15e6b1cfd87b,0x15eab24fd87b,0x15eeb34fe87b,0x15eebc50987f,0x1596a4d16885,0x15eebc56388d,0x13c25cc81895,0x13da5d481895,0x13f65dc81895,0x13fa5dc81895,0x13fe5dc81895,0x14025dc81895,0x140a5e481895,0x14165ec81895,0x14265f481895,0x142a5f481895,0x142e5f481895,0x14365fc81895,0x144261482895,0x147662482895,0x14ba64c83895,0x14da65483895,0x14e265483895,0x14e665483895,0x14fa66483895,0x152668484895,0x152a68484895,0x152e68484895,0x153268484895,0x157e6bc85895,0x158e6c485895,0x15926c485895,0x159e6cc85895,0x15a26d485895,0x15a66e486895,0x15e270c88895,0x15e670c88895,0x144273c8c897,0x14ba77c8d897,0x14da7848d897,0x14de7848d897,0x14e27848d897,0x14e67848d897,0x14fa7948d897,0x152e7b48e897,0x15567cc8e897,0x15627d48e897,0x157e7e48f897,0x158e7ec8f897,0x15927ec8f897,0x15967ec8f897,0x159a7f48f897,0x15a27fc8f897,0x15a680c90897,0x15e284c92897,0x14da88496899,0x14de88496899,0x14e288496899,0x14e688496899,0x14fa89496899,0x14fe89496899,0x15a690c99899,0x15269749d89b,0x154a9849d89b,0x155698c9d89b,0x155a98c9d89b,0x15629949d89b,0x15a69d49f89b,0x15a6a6ca489d,0x15a6adca889f,0x15e2b1caa89f,0x15e6b1caa89f,0x15eab24aa89f,0x15eeb34ab89f,0x15eebc4b28a5,0x14ba77cb98ab,0x14da784b98ab,0x14e2784b98ab,0x14e6784b98ab,0x15167a4b98ab,0x15267b4ba8ab,0x152a7b4ba8ab,0x152e7b4ba8ab,0x15327b4ba8ab,0x154a7c4ba8ab,0x15567ccba8ab,0x15627d4ba8ab,0x157e7e4bb8ab,0x158e7ecbb8ab,0x15927ecbb8ab,0x15967ecbb8ab,0x159a7f4bb8ab,0x159e7f4bb8ab,0x15a27fcbb8ab,0x15a680cbc8ab,0x15d6834bd8ab,0x15e284cbe8ab,0x15ea854be8ab,0x15ee864bf8ab,0x14da884c28ad,0x14de884c28ad,0x14e2884c28ad,0x14e6884c28ad,0x14fa894c28ad,0x152a8b4c38ad,0x152e8b4c38ad,0x15328b4c38ad,0x157e8e4c48ad,0x15a690cc58ad,0x1526974c98af,0x152e974c98af]
def lit14 : Array Nat := #[0x1532974c98af,0x154a984c98af,0x155698cc98af,0x155a98cc98af,0x1562994c98af,0x15a69d4cb8af,0x15eea2cce8af,0x15a6a6cd18b1,0x15e2aacd38b1,0x15e6aacd38b1,0x15eeac4d48b1,0x15a6adcd68b3,0x15d6b04d78b3,0x15deb0cd78b3,0x15e2b1cd88b3,0x15e6b1cd88b3,0x15eab24d88b3,0x15eeb34d98b3,0x15eebace08b7,0x15eebc4e18b9,0x14da884e78bf,0x15268b4e88bf,0x152e8b4e88bf,0x154a8c4e88bf,0x157e8e4e98bf,0x15a690cea8bf,0x154a984ef8c1,0x155698cef8c1,0x155a98cef8c1,0x15a69d4f18c1,0x15d69fcf28c1,0x15e2a14f38c1,0x15eaab4f98c3,0x15a6adcfb8c5,0x15d6b04fc8c5,0x15deb0cfc8c5,0x15e2b1cfd8c5,0x15e6b1cfd8c5,0x15eab24fd8c5,0x15eeb34fe8c5,0x15eebad068c9,0x15eebc5098cb,0x15a6a6d178d3,0x15a6a6d2f8dd,0x15eebad608f3,0x15eebc5638f5,0x14ba77cb9903,0x14da784b9903,0x14de784b9903,0x14e2784b9903,0x14e6784b9903,0x14fa794b9903,0x15267b4ba903,0x152a7b4ba903,0x152e7b4ba903,0x15327b4ba903,0x154a7c4ba903,0x15567ccba903,0x15627d4ba903,0x157e7e4bb903,0x158e7ecbb903,0x15927ecbb903,0x15967ecbb903,0x159a7f4bb903,0x15a680cbc903,0x15e284cbe903,0x15ea854be903,0x14da884c2905,0x14de884c2905,0x14e2884c2905,0x14e6884c2905,0x14fa894c2905,0x15268b4c3905,0x152a8b4c3905,0x152e8b4c3905,0x15328b4c3905,0x154a8c4c3905,0x159a8f4c4905,0x15a690cc5905,0x1526974c9907,0x152a974c9907,0x152e974c9907,0x154a984c9907,0x155698cc9907,0x155a98cc9907,0x155e98cc9907,0x1562994c9907,0x15a69d4cb907,0x15a6a6cd1909,0x15e2aacd3909,0x15d6b04d790b,0x15e2b1cd890b,0x15e6b1cd890b,0x15eab24d890b,0x15eeb34d990b,0x15eebc4e1911,0x14da884e7919,0x15268b4e8919,0x15328b4e8919,0x154a8c4e8919,0x15a690cea919,0x1526974ef91b,0x152a974ef91b,0x152e974ef91b,0x1532974ef91b,0x154a984ef91b,0x155698cef91b,0x155a98cef91b,0x15a69d4f191b,0x15a6a6cf791d,0x15e2aacf991d,0x15eaab4f991d,0x15a6adcfb91f,0x15d6b04fc91f,0x15deb0cfc91f,0x15e2b1cfd91f,0x15e6b1cfd91f,0x15eab24fd91f,0x15eeb34fe91f,0x15eebc509925,0x15a6a6d1792f,0x15a6a6d2f93b,0x15e2aad3193b,0x15d6b554d949,0x15eebad60953,0x15eebc563955,0x1526974ef973,0x152a974ef973]
def lit15 : Array Nat := #[0x152e974ef973,0x1532974ef973,0x154a984ef973,0x155698cef973,0x155a98cef973,0x15a69d4f1973,0x15d69fcf2973,0x15deaa4f8975,0x15e2aacf9975,0x15eaab4f9975,0x15eeac4fa975,0x15a6adcfb977,0x15d6b04fc977,0x15deb0cfc977,0x15e2b1cfd977,0x15e6b1cfd977,0x15eab24fd977,0x15eeb34fe977,0x15eebad0697b,0x15eebc50997d,0x15a6a6d17987,0x1596a4d2e993,0x15a6a6d2f993,0x15e2aad31993,0x15eebc54299b,0x15eebc5559a7,0x15eebc5639b1,0x157e9ad109cf,0x158e9b5109cf,0x15929b5109cf,0x15969b5109cf,0x159a9bd109cf,0x15a29c5109cf,0x15a69d5119cf,0x15d69fd129cf,0x15e2a15139cf,0x15e6a15139cf,0x15eaa1d139cf,0x15eea2d149cf,0x157ea45169d1,0x158ea4d169d1,0x1596a4d169d1,0x159aa55169d1,0x159ea55169d1,0x15a2a5d169d1,0x15a6a6d179d1,0x15d6a9d189d1,0x15eeac51a9d1,0x15d6b051c9d3,0x15deb0d1c9d3,0x15eeb351e9d3,0x15eebc5299d9,0x1592a4d2e9df,0x1596a4d2e9df,0x15a2a5d2e9df,0x15a6a6d2f9df,0x15e2aad319df,0x15eebc5429e7,0x15eebc5559f3,0x15eebad609f9,0x15eebc5639fb,0x15eebad6aa9b,0x15eebad6aab7,0x15eebc56dab9,5899172,6308600,5752838,5752850,5752862,5752870,0x2e9422000,0x2e942b002,0x2d0432805,0x2e944b00e,0x2d0455811,0x2d048181d,0x181225c20801,0x18122ac21801,0x181240c2a803,0x181240c4a80f,5903270,6312698,5756976,0x2e9c23000,0x2d0c23801,0x2d0c2c803,0x2d0c33805,0x2e9c3a006,0x2d0c4c80f,0x2e9c5f012,0x2d0c8281d,0x2e9c8c01e,0x2e9cb8026,0x181626420801,0x18162b421801,5907368,0x2ea424000,0x2d1424801,0x2ea42d002,0x2d142d803,0x2ea434004,0x2d1434805,0x2ea43b006,0x2ea44d00e,0x2d144d80f,0x2ea457010,0x2d1457811,0x2ea460012,0x2ea48301c,0x2d148381d,0x2ea48d01e,0x2d1496821,0x2ea4b9026,0x2d14b9827,0x2d14c2829,5911466,0x2d1c25801,0x2d1c35805,0x2d1c58811,0x2eace8030,0x2eacef032,5915564,6316796,5761034,5761048,5761058,5761066,5761076]
def lit16 : Array Nat := #[0x2eb426000,0x2eb43d006,0x2eb48f01e,0x2d2510839,0x181a27c20801,0x181a2cc21801,0x181a31422801,0x181a37c24801,0x181a39c25801,0x181a42c2a803,0x181a47c2b803,0x181a4f42d803,0x181a51c2e803,0x181a65434805,0x181a42c4a80f,0x181a47c4b80f,0x181a4f44d80f,0x181a51c4e80f,0x181a65457811,0x181a68458811,0x181a5dc8181d,0x181a6548381d,0x181a7848d81f,0x181a88496821,0x181a784b9827,0x181a884c2829,5919662,0x2ebc27000,0x2d2c27801,0x2ebc30002,0x2d2c30803,0x2d2c37805,0x2ebc3e006,0x2ebc5000e,0x2d2c5080f,0x2d2c5a811,0x2ebc63012,0x2d2c8681d,0x2ebc9001e,0x2ebcbc026,5923760,6320894,5765132,5765146,5765156,5765166,5765174,5765180,0x2ec428000,0x2ec438004,0x2d356983f,0x181e29420801,0x181e2e421801,0x181e32c22801,0x181e36c23801,0x181e3b425801,0x181e4442a803,0x181e4942b803,0x181e52c2e803,0x181e5f432805,0x181e69c35805,0x181e79c3b807,0x181e7cc3c807,0x181e98c44809,0x181e4444a80f,0x181e4944b80f,0x181e52c4e80f,0x181e7cc61813,0x181e5f48181d,0x181e7cc8e81f,0x181e7ec8f81f,0x181e7ccba827,0x181eb4cdc82d,0x181e9b510839,5927858,6324992,5769332,0x2d3c4c841,0x2d3c56843,0x2ecc5f044,0x2d3c82855,0x2ecc8c056,0x2eccb8064,0x18224144a841,5931956,0x2ed44d040,0x2d444d841,0x2ed457042,0x2d4457843,0x2ed460044,0x2d4468847,0x2ed483054,0x2d4483855,0x2ed48d056,0x2d4496859,0x2ed4b9064,0x2d44b9865,0x2d44c2867,5936054,0x2d4c4e841,0x2d4c58843,0x2d4c69847,0x2edc6e048,0x2d4c97859,0x2d4cc3867,0x2edcc9068,0x2edce8074,0x2edcef076,5940152,6329090,5773388,5773406,5773420,5773434,0x2ee44f040,0x2ee459042,0x2ee462044,0x2ee485054,0x2ee48f056,0x2ee4bb064,0x2d5510883,0x182642c4a841,0x182647c4b841,0x18264f44d841,0x182651c4e841,0x18265dc55843,0x182665457843,0x182668458843]
def lit17 : Array Nat := #[0x182678460845,0x18267b461845,0x182688468847,0x18269746e849,0x18265dc81855,0x182665483855,0x182668484855,0x18267848d857,0x18267b48e857,0x182688496859,0x18268b497859,0x18269749d85b,0x1826784b9865,0x1826884c2867,0x18268b4c3867,0x1826974c9869,0x1826974ef877,5944250,0x2d5c50841,0x2d5c5a843,0x2d5c63845,0x2d5c6b847,0x2eec70048,0x2eec7404a,0x2d5c86855,0x2eec90056,0x2d5c90857,0x2d5c99859,0x2eec9f05a,0x2eeca405c,0x2eecbc064,0x2d5cbc865,0x2d5cc5867,0x2eeccb068,0x2eecd106a,0x2eecf1076,0x2eecf7078,0x2eed2f088,5948348,6333188,5777488,5777506,5777534,5777548,0x2ef452040,0x2ef45c042,0x2ef488054,0x2d64d886d,0x2d6569891,0x182a4444a841,0x182a4944b841,0x182a4dc4c841,0x182a52c4e841,0x182a5f455843,0x182a66c57843,0x182a69c58843,0x182a79c60845,0x182a7cc61845,0x182a89c68847,0x182a98c6e849,0x182a9dc70849,0x182a9f471849,0x182ab4c7d84f,0x182a5f481855,0x182a69c84855,0x182a6c485855,0x182a7cc8e857,0x182a7ec8f857,0x182a98c9d85b,0x182a9dc9f85b,0x182a9f4a085b,0x182ab4cae861,0x182a7ccba865,0x182a98cc9869,0x182a9b4ca869,0x182a9dccb869,0x182ab4cdc86f,0x182a98cef877,0x182a9dcf1877,0x182ab4d0187d,0x182a9b510883,0x182aa4d16885,6337286,5781586,5781646,5781650,0x182e6a458843,0x182e6cc59843,0x182e7d461845,0x182e7f462845,0x182e9946e849,0x182e9e470849,0x182e6a484855,0x182e7f48f857,0x182e84c92857,0x182e9949d85b,0x182e9e49f85b,0x182ea54a385d,0x182e7d4ba865,0x182e7f4bb865,0x182e994c9869,0x182e9e4cb869,0x182ea14cd869,0x182eb04d786d,0x182eb04fc87b,5952446,0x2efc8d096,0x2d6c96899,0x2efcb90aa,0x2d6cc28ad,5956544,0x2d7484895,0x2d7497899,0x2d74c38ad,0x2f04c90ae,0x2f04e80be,0x2f04ef0c0,5960642,6341384,5785758,5785778,5785796,0x2f0c85094,0x2f0c8f096,0x2f0cbb0aa,0x2d7cca8af,0x2d7d108d1,0x2d7d168d3]
def lit18 : Array Nat := #[0x183265483895,0x183268484895,0x18327848d897,0x18327b48e897,0x183288496899,0x18329749d89b,0x1832784b98ab,0x18327b4ba8ab,0x1832884c28ad,0x1832974c98af,0x1832884e78bf,0x1832974ef8c1,5964740,6345482,5789928,5789936,0x2d8486895,0x2f1490096,0x2d8490897,0x2d8499899,0x2f149f09a,0x2f14a409c,0x2f14bc0aa,0x2d84bc8ab,0x2d84c58ad,0x2f14cb0ae,0x2f14d10b0,0x2d84ea8bf,0x2f14f10c0,0x2f14f70c2,0x2f152f0dc,0x18365e481895,0x183678cb98ab,5968838,6349580,5794034,0x2d8c9a899,0x2f1ca009a,0x2f1ca909e,0x2d8cae8a1,0x2f1cbd0aa,0x2d8cc68ad,0x2f1ccc0ae,0x2f1cd20b0,0x2d8cd28b1,0x2f1cd70b2,0x2d8cdc8b5,0x2f1ceb0be,0x2f1cf20c0,0x2d8cf28c1,0x2f1cf80c2,0x2f1cfc0c4,0x2d8d018c7,0x2f1d120d0,0x2d8d128d1,0x2d8d188d3,0x2d8d218d7,0x2f1d300dc,0x2d8d308dd,0x2d8d3a8e1,0x2d8d4d8e9,0x183a984c98af,5972936,6353678,5798052,5798072,5798090,5798132,0x2f2488094,0x2f24a109a,0x2f24a509c,0x2d94a589d,0x2f24aa09e,0x2d94b08a3,0x2f24be0aa,0x2d94be8ab,0x2f24d30b0,0x2d94d38b1,0x2f24d80b2,0x2d94dd8b5,0x2d94df8b7,0x2f24ec0be,0x2f24f30c0,0x2d94f38c1,0x2f24f90c2,0x2d94f98c3,0x2f24fd0c4,0x2d94fd8c5,0x2d95198d3,0x2d95228d7,0x2d95258d9,0x2f25310dc,0x2d95318dd,0x2f253b0e0,0x2d953b8e1,0x2d954e8e9,0x2d95698fb,0x183e5f481895,0x183e66c83895,0x183e69c84895,0x183e6ec86895,0x183e79c8d897,0x183e7cc8e897,0x183e89c96899,0x183e91499899,0x183e98c9d89b,0x183e9b49e89b,0x183e9dc9f89b,0x183eb4cae8a1,0x183e7ccba8ab,0x183e7ecbb8ab,0x183e814bc8ab,0x183e82cbd8ab,0x183e89cc28ad,0x183e8ccc38ad,0x183e92cc68ad,0x183e98cc98af,0x183e9b4ca8af,0x183e9dccb8af,0x183e9f4cc8af,0x183ea4cd08b1,0x183ea94d28b1,0x183eb4cdc8b5,0x183e8cce88bf,0x183e914ea8bf,0x183e92ceb8bf,0x183e98cef8c1,0x183e9b4f08c1]
def lit19 : Array Nat := #[0x183e9dcf18c1,0x183e9f4f28c1,0x183eafcfc8c5,0x183eb4d018c7,0x183e9b5108d1,0x183e9f5128d1,0x183ea4d168d3,0x183eb4d218d7,0x183ea95308dd,0x183eb4d3a8e1,0x183eb4d4d8e9,5977034,6357776,5802150,5802170,5802188,5802230,5802236,0x2d9c9c899,0x2f2ca609c,0x2f2cab09e,0x2d9caf8a1,0x2f2cb10a2,0x2d9cb18a3,0x2f2cb20a4,0x2f2cbf0aa,0x2d9cbf8ab,0x2d9cc88ad,0x2d9cce8af,0x2f2cd40b0,0x2d9cd48b1,0x2f2cd90b2,0x2d9cde8b5,0x2f2ce00b6,0x2d9ce08b7,0x2f2ce10b8,0x2d9ced8bf,0x2f2cf40c0,0x2f2cfa0c2,0x2f2cfe0c4,0x2d9d038c7,0x2f2d060c8,0x2f2d090ca,0x2f2d140d0,0x2d9d1a8d3,0x2d9d238d7,0x2d9d268d9,0x2f2d290da,0x2f2d320dc,0x2d9d328dd,0x2f2d3c0e0,0x2d9d3c8e1,0x2f2d3f0e2,0x2f2d600f2,0x2d9d608f3,0x2f2d630f4,0x2f2d6a0fa,0x2d9d6a8fb,0x18426a484895,0x18426cc85895,0x18427a48d897,0x18427d48e897,0x18427f48f897,0x18429949d89b,0x18429e49f89b,0x18427a4b98ab,0x18427d4ba8ab,0x18427f4bb8ab,0x184281cbc8ab,0x1842834bd8ab,0x184284cbe8ab,0x18428a4c28ad,0x184291cc58ad,0x1842994c98af,0x18429bcca8af,0x18429e4cb8af,0x18429fccc8af,0x1842a14cd8af,0x1842a9cd28b1,0x1842aacd38b1,0x1842b04d78b3,0x18428d4e88bf,0x184291cea8bf,0x184294cec8bf,0x1842994ef8c1,0x18429e4f18c1,0x18429fcf28c1,0x1842a14f38c1,0x1842aacf98c3,0x1842b04fc8c5,0x18429bd108d1,0x1842a55168d3,0x1842b55218d7,0x1842aad318dd,0x1842b6d3b8e1,5981132,6361874,5806248,5806268,5806286,5806328,5806334,5806336,0x2f350a0ca,0x2da5408e3,0x2da5618f3,0x2f35780fc,0x184683cbd8ab,0x1846854be8ab,0x1846864bf8ab,0x1846a04cc8af,0x1846ab4d38b1,0x1846ac4d48b1,0x1846b0cd78b3,0x1846b34d98b3,0x1846bace08b7,0x1846954ec8bf,0x1846a04f28c1,0x1846a2cf48c1,0x1846ab4f98c3,0x1846ac4fa8c3,0x1846b24fd8c5,0x1846b34fe8c5,0x1846a5d168d3,0x1846ab5318dd,0x1846b7d3c8e1,5985230,0x2dacc3905]
def lit20 : Array Nat := #[0x2f3cef11a,5989328,6365972,5810442,5810462,0x2f44bb102,0x2db51092d,0x184a884c2905,0x184a974c9907,0x184a974ef91b,5993426,0x2dbcbc903,0x2dbcc5905,0x2dbccb907,0x2dbcea919,0x2f4cf111a,0x2f4cf711c,0x2f4d2f13a,5997524,0x2f54bd102,0x2f54cc106,0x2f54d2108,0x2dc4d2909,0x2f54d710a,0x2dc4dc90d,0x2f54f211a,0x2f54f811c,0x2f54fc11e,0x2f551212c,0x2dc51292d,0x2dc51892f,0x2f551c130,0x2dc521933,0x2f553013a,0x2dc53093b,0x2f553513c,0x2dc53a93f,0x2dc54d949,6001622,6370070,5814544,5814564,5814594,5814612,0x2f5cbe102,0x2dccc7905,0x2f5ccd106,0x2f5cd3108,0x2dccd3909,0x2f5cd810a,0x2dccdd90d,0x2dccdf90f,0x2f5cec118,0x2f5cf311a,0x2f5cf911c,0x2dccf991d,0x2f5cfd11e,0x2dcd02921,0x2dcd1992f,0x2dcd22933,0x2dcd25935,0x2f5d3113a,0x2dcd3193b,0x2dcd3693d,0x2f5d3b13e,0x2dcd3b93f,0x2dcd6995d,0x184e79cb9903,0x184e7ccba903,0x184e7ecbb903,0x184e814bc903,0x184e82cbd903,0x184e89cc2905,0x184e8ccc3905,0x184e914c5905,0x184e92cc6905,0x184e98cc9907,0x184e9b4ca907,0x184e9dccb907,0x184e9f4cc907,0x184ea4cd0909,0x184ea94d2909,0x184eb4cdc90d,0x184e8cce8919,0x184e914ea919,0x184e92ceb919,0x184e98cef91b,0x184e9dcf191b,0x184e9f4f291b,0x184ea94f891d,0x184eafcfc91f,0x184eb4d01921,0x184e9b51092d,0x184ea4d1692f,0x184ea951892f,0x184eafd1c931,0x184eb4d21933,0x184ea4d2e93b,0x184ea953093b,0x184eb4d3a93f,0x184eb4d4d949,6005720,6374168,5818642,5818662,5818710,5818724,0x2f64bf102,0x2dd4bf903,0x2dd4c8905,0x2dd4ce907,0x2f64d4108,0x2dd4d4909,0x2f64d910a,0x2dd4de90d,0x2f64e010e,0x2dd4e090f,0x2f64e1110,0x2dd4ed919,0x2f64f411a,0x2f64fa11c,0x2f64fe11e,0x2dd503921,0x2f6506122,0x2dd506923,0x2f6509124,0x2dd51a92f,0x2f651e130]
def lit21 : Array Nat := #[0x2dd523933,0x2dd526935,0x2f6529136,0x2f653213a,0x2dd53293b,0x2f653c13e,0x2dd53c93f,0x2f653f140,0x2dd53f941,0x2dd542943,0x2f655514a,0x2f6560152,0x2f6563154,0x18527a4b9903,0x18527d4ba903,0x18527f4bb903,0x1852834bd903,0x185284cbe903,0x18528a4c2905,0x185291cc5905,0x1852994c9907,0x18529e4cb907,0x18529fccc907,0x1852a54d0909,0x1852a9cd2909,0x1852aacd3909,0x1852b04d790b,0x18528d4e8919,0x185291cea919,0x185294cec919,0x1852994ef91b,0x18529e4f191b,0x18529fcf291b,0x1852a14f391b,0x1852aacf991d,0x1852b04fc91f,0x1852b1cfd91f,0x1852a551692f,0x1852aad3193b,0x1852b553a93f,0x1852b6d3b93f,6009818,6378266,5822740,5822760,5822808,5822822,5822826,0x2ddd61953,0x2f6d78164,0x185683cbd903,0x1856854be903,0x1856864bf903,0x1856a04cc907,0x1856ab4d3909,0x1856ac4d4909,0x1856b34d990b,0x1856954ec919,0x1856a04f291b,0x1856a1cf391b,0x1856a2cf491b,0x1856ab4f991d,0x1856ac4fa91d,0x1856b0cfc91f,0x1856b24fd91f,0x1856b34fe91f,0x1856a5d1692f,0x1856ac51a92f,0x1856b0d1c931,0x1856aa53093b,0x1856ab53193b,0x1856ac53293b,0x1856b7d3c93f,0x1856bc542943,0x1856bc55594b,0x1856bad60953,0x1856bc563955,6382364,5826838,5826858,5826906,5826920,5826924,5826926,0x185a96cee919,0x185aabcf991d,0x185ab14fc91f,0x185ab2cfd91f,0x185abb506923,0x185aa651692f,0x185aabd3193b,0x185abcd42943,0x185abd543943,0x185abdd5894d,0x185abb560953,0x185abbd61953,0x185abcd63955,0x185abd564955,0x185abdd66957,0x185abdd75963,0x185abdd78965,6013916,0x2f74f2172,0x2f74f8174,0x2f74fc176,0x2de512985,0x2de518987,0x2f751c188,0x2de52198b,0x2f7530192,0x2de530993,0x2f7535194,0x2de53a997,0x2de54d9a3,6018014,6386462,5831036,5831066,5831088,0x2f7cf3172,0x2f7cf9174,0x2f7cfd176,0x2f7d02178,0x2ded0597b,0x2ded19987,0x2ded2298b,0x2ded2598d,0x2f7d31192]
def lit22 : Array Nat := #[0x2ded31993,0x2ded3b997,0x2ded3e999,0x2ded699b9,0x185e98cef973,0x185e9dcf1973,0x185e9f4f2973,0x185ea94f8975,0x185eb4d01979,0x185e9b510985,0x185e9f512985,0x185ea4d16987,0x185eb4d2198b,0x185ea9530993,0x185eb4d3a997,0x185eb4d4d9a3,0x185eb4d5b9ad,6022112,6390560,5835134,5835186,5835202,0x2f84f4172,0x2f84fa174,0x2f84fe176,0x2f850617a,0x2f850917c,0x2df51a987,0x2f851e188,0x2df52398b,0x2df52698d,0x2f8532192,0x2df532993,0x2df53c997,0x2f853f198,0x2df53f999,0x2f854219a,0x2df54299b,0x2df54f9a3,0x2f85551a6,0x2f85601ae,0x2f85631b0,0x2df56a9b9,0x1862994ef973,0x18629bcf0973,0x18629e4f1973,0x18629fcf2973,0x1862a14f3973,0x1862a9cf8975,0x1862aacf9975,0x1862b04fc977,0x1862b1cfd977,0x18629bd10985,0x1862a1513985,0x1862a5516987,0x1862b552198b,0x1862a9d30993,0x1862aad31993,0x1862b553a997,0x1862b554d9a3,6026210,6394658,5839232,5839284,5839300,5839304,0x2f8d0c17e,0x2dfd2498b,0x2dfd3d997,0x2dfd40999,0x2f8d4319a,0x2dfd509a3,0x2dfd549a5,0x2dfd569a7,0x2f8d581a8,0x2f8d611ae,0x2dfd619af,0x2f8d661b2,0x2dfd6f9bd,0x2f8d781c2,0x1866a04f2973,0x1866a2cf4973,0x1866ab4f9975,0x1866ac4fa975,0x1866b0cfc977,0x1866b24fd977,0x1866b34fe977,0x1866a5d16987,0x1866bad2698d,0x1866bc52998f,0x1866aa530993,0x1866ab531993,0x1866bc54299b,0x1866bad539a5,0x1866bc5559a7,0x1866bad609af,0x1866bc5639b1,6398756,5843330,5843382,5843398,5843402,5843404,0x186ab14fc977,0x186ab2cfd977,0x186abb50697b,0x186a9cd10985,0x186aa6516987,0x186abbd40999,0x186abcd4299b,0x186abd54399b,0x186abbd549a5,0x186abcd559a7,0x186abd5569a7,0x186abdd589a9,0x186abb5609af,0x186abbd619af,0x186abcd639b1,0x186abd5649b1,0x186abdd669b3,0x186abdd759c1,0x186abdd789c3,6030308,0x2e05219d5,0x2f95301de,6034406,6402854,5847526]
def lit23 : Array Nat := #[5847546,0x2e0d229d5,0x2e0d259d7,0x2f9d311de,0x2e0d69a03,0x186e9f5129cf,0x186ea4d169d1,0x186ea95189d1,0x186eb4d219d5,0x186ea95309df,0x186eb4d3a9e3,0x186eb4d4d9ef,6038504,6406952,5851644,5851666,0x2e151a9d1,0x2e15239d5,0x2e15269d7,0x2fa5321de,0x2e15329df,0x2e153c9e3,0x2fa53f1e4,0x2e153f9e5,0x2fa5421e6,0x2e154f9ef,0x2fa5531f0,0x2fa5551f2,0x2fa5601f8,0x2fa5631fa,0x2e156aa03,0x2fa56d204,0x18729bd109cf,0x18729fd129cf,0x1872a55169d1,0x1872aad199d1,0x1872b051c9d3,0x1872b55219d5,0x1872a9d309df,0x1872aad319df,0x1872b553a9e3,0x1872b6d3b9e3,0x1872b554d9ef,6042602,6411050,5855742,5855764,5855768,0x2e1d159cf,0x2e1d249d5,0x2e1d279d7,0x2e1d2b9db,0x2e1d3d9e3,0x2e1d409e5,0x2fad431e6,0x2fad451e8,0x2e1d509ef,0x2e1d549f1,0x2fad561f2,0x2e1d569f3,0x2fad581f4,0x2e1d5e9f7,0x2fad611f8,0x2e1d619f9,0x2fad661fc,0x2e1d6ba03,0x2fad6e204,0x2e1d6fa07,0x2fad7320a,0x2fad7520c,0x2fad78212,0x18769c5109cf,0x1876a05129cf,0x1876a2d149cf,0x1876ac51a9d1,0x1876b0d1c9d3,0x1876bad269d7,0x1876bc5299d9,0x1876aa5309df,0x1876ab5319df,0x1876ac5329df,0x1876b5d3a9e3,0x1876b7d3c9e3,0x1876bad3f9e5,0x1876bc5429e7,0x1876b5d4d9ef,0x1876b7d4f9ef,0x1876bad539f1,0x1876bc5559f3,0x1876bad609f9,6046700,6415148,5859840,5859862,5859866,5859868,0x2e25419e5,0x2e25469eb,0x2e25519ef,0x2e25629f9,0x2e2570a07,0x2fb57420a,0x2fb57620c,0x2e2576a0d,0x2fb57720e,0x2e2577a0f,0x2fb579212,0x2fb57a214,0x2fb57b218,0x2e257ba19,0x187a9cd109cf,0x187aacd1a9d1,0x187ab151c9d3,0x187abbd279d7,0x187aabd319df,0x187aad5339df,0x187abbd409e5,0x187abcd429e7,0x187abd5439e7,0x187abdd459e9,0x187ab8d509ef,0x187abbd549f1,0x187abd5569f3,0x187abdd589f5,0x187abb5609f9,0x187abbd619f9,0x187abcd639fb,0x187abd5649fb]
def lit24 : Array Nat := #[0x187abdd669fd,0x187abdd6fa07,0x187abdd75a0d,0x187abdd78a13,6050798,0x2fbd3121e,0x2e2d69a43,6054896,6419246,5864018,0x2fc53221e,0x2fc542226,0x2fc555232,0x2e356aa43,0x187eb554da2f,6058994,0x2fcd43226,0x2fcd56232,0x2fcd58234,0x2e3d6ba43,0x2e3d6fa47,0x2e3d75a4d,0x2fcd78252,6063092,0x2fd557232,0x2e4576a4d,0x2e4577a4f,0x2fd579252,0x2fd57a254,0x2e457ba57,6067190,0x2e4d4da5f,0x2fdd5b268,6423344,5868140,0x1882b4d4da5f,6071288,6427442,5872238,5872260,0x2e554fa5f,0x2e5553a61,0x2fe56026a,0x2fe56326c,0x2e556aa75,0x1886b554da5f,6075386,6431540,5876336,5876358,5876362,0x2e5d50a5f,0x2e5d58a65,0x2fed6126a,0x2fed6426c,0x2fed6626e,0x2e5d6ba75,0x2e5d6fa79,0x2fed7527e,0x2e5d75a7f,0x2fed78284,0x188ab5d4da5f,0x188ab7d4fa5f,0x188abad53a61,0x188abc555a63,0x188ab9d69a75,0x188abad6aa75,0x188abc56da77,6079484,6435638,5880434,5880456,0x2e6551a5f,0x2ff56226a,0x2ff56526c,0x2ff56726e,0x2ff568270,0x2e6570a79,0x2e6571a7b,0x2ff57627e,0x2e6576a7f,0x2ff577280,0x2e6577a81,0x2ff579284,0x2ff57a286,0x2ff57b28a,0x2e657ba8b,0x188ebcd55a63,0x188ebd556a63,0x188ebdd58a65,0x188ebbd6ba75,0x188ebd56ea77,0x188ebdd6fa79,0x188ebdd75a7f,0x188ebdd78a85,6083582,0x2ffd63292,0x2e6d6aa9b,6087680,6439736,5884566,5884588,0x300561290,0x300564292,0x300566294,0x2e756ba9b,0x2e756fa9f,0x2e7575aa7,0x3005782aa,0x1892b9d69a9b,0x1892bad6aa9b,0x1892bc56da9d,6091778,6443834,5888664,5888686,5888690,5888692,0x300d62290,0x300d65292,0x300d67294,0x300d68296,0x2e7d6ca9b,0x2e7d70a9f,0x2e7d71aa1,0x300d762a6,0x2e7d76aa7,0x300d772a8]
def lit25 : Array Nat := #[0x2e7d77aa9,0x300d792aa,0x2e7d79aab,0x300d7a2ac,0x2e7d7aaad,0x300d7b2b0,0x2e7d7bab1,0x1896ba569a9b,0x1896bbd6ba9b,0x1896bcd6da9d,0x1896bdd6fa9f,0x1896bdd75aa7,0x1896bdd78aab,6095876,6447932,5892808,0x2e856bab7,0x3015782c6,0x189abad6aab7,6099974,6452030,5896906,5896910,5896912,0x2e8d6cab7,0x2e8d71abd,0x2e8d76ac1,0x2e8d77ac3,0x301d792c6,0x301d7a2c8,0x189ebbd6bab7,0x189ebcd6dab9,0x189ebdd6fabb,0x189ebdd75ac1,2591,2652,2592,2417,2714,2789,2770,2604,2510,2514,2528,2540,2716,2724,0x5564474bd0a4f704149e01e00a4d81e4617b9de,0x182aab21ea5e8530e4f722648e10613ad749e01cf124d5eb03c8c2f7,0x531c3d4bd0e61b8dc5def5d4291a,0x9c223eb35639fb,0x531a5e1567ea09843,0xa5e158114559de,0x5561d15bf07c221d4,0x21960aa634bc2ac70179,0x138447cc0292892b34ef98d324bd958ad5,0x130ab516f84683ed85430ad,0x5110ad86e908602d4,0x247c452221d039e24ac91f477c00842162634c5a525ed0dcf90c2,0x14443e8242d4,0x21956a3c900277870262,0x157e47cb9043580468fd8af,0x8fa552bc1792aa,0x4c2ad52e70e4c5095,0x23e91343d55279d552f0,0xa5e1f4b556f00008b05456a2684f0ee1e9ee3beaa61ca63,0x15289f51309f84f0acef8c055aa14f391b,0x2979dac1f3aa98c4b040,0x56a8421945f0dea12,0x200578c0f796bdc4f841,4300851,4444279,4585642,4585644,4587711,4595905,4649153,4626640,4628689,4649169,4665555,4665557,4729090,4770050,4770052,4772121,4780315,4780317,4815148,4817197,4841773,4817199,4862257,4989299,5001593,5153145,5153163,5157261,4960627,4995460,4997509,5022085,4997511,5046665,5108133,5114302,5118400,5183956,5319140,5323224,5364218,5368316,5224930,5466598,5466618,5470716,5241322,5229040,5233138,5544442,5548540,5552638,5556736,5263857,5263875,5263877,5435939]
def lit26 : Array Nat := #[5435951,5341733,5440037,5345831,5444135,5444147,5349929,5448233,5356066,5458466,5466662,5466682,5368360,5470760,5536310,5368372,5552702,5556800,5395011,5395013,5401162,5413452,5536350,5540458,5466722,5544556,5548654,5552752,5556850,5440095,5481055,5485151,5485155,5444193,5497441,5485173,5497461,5497463,5503612,5616270,5620366,5679782,5683880,5692074,5632695,5651136,5692116,5722855,5735143,5735147,5739245,4399108,4542480,4620308,4722716,5144614,5152806,5156902,5165094,5435448,4542530,4620358,4722772,4808792,5144676,5152868,5156964,5165156,4989030,5435522,4722836,4808856,5144746,5152938,5157034,4989100,5435600,5632242,5144834,5153026,5157122,5161218,5165314,4989188,5435692,5734752,5337552,5378516,5386708,5398998,5403094,5407190,5411288,5419482,5423578,5435780,5734846,5734922,5567070,5571166,5575262,5583456,5587552,5591650,5595746,5599842,5603940,5497380,5734986,5739082,5735036,5747440,8594270401,8594270403,9466546247,8594278621,8594282731,9777100803,9785489411,9911146587,8611666021,8611670117,8611702887,8611731561,0x277c03877,8619539053,0x29bc03877,9785620495]
def lit27 : Array Nat := #[9911457807,8662001835,8662063279,0x277c098c1,9400707091,0x25d48181d,0x277c0f91b,9778194463,0x2a4c0f91d,9853691937,8754493811,0x25cd36827,8754796915,8754870645,5466161,0x29d4f1833,9777055895,9785620545,9852733505,9911273627,8863279265,8871712939,8871303541,0x261456843,8871311763,8871856309,4585541,0x277c228c1,9399577197,8880617665,0x29c460845,0x29cc60845,8880691395,8880695491,9467816007,9467820103,9467824199,9467828295,8896572001,0x2adc7884d,0x25cc81855,0x25d481855,0x264c83855,4769879,0x277c2b91b,9778194519,9853691993,0x29849d85b,9014540659,9014831475,0x261536867,9031162465,9031625111,5466229,0x277d49877,0x277d30877,0x278d3a877,9149242003,0x25cc81895,0x25d481895,0x26144a905,0x264c83895,9215789325,4769943,0x277c4b91b,9778194583,0x29bc8d897,9777232497,9777232499,9224632605,0x280c4b921,9853692057,9853696153,9852734065,9852734067,9232849203,0x2a4c4d93b,0x29844d93b,0x29d44d93f,4868253,0x2adc4f951,9308141939,9308432755,9308440947,9308445043,9308510581,9308514677,9308518773,9308522869,9308178805,9308215673,0x2615368ad,0x261456a6f,9316346481,9316346483,9316903303,9316907399,9316911495,9316735371,0x2a4c57993,9325296019,9324763801,9324763745,9324771957,5052593,0x2adc599ad,5466303,0x27445fa93,0x27445fa97,0x27445fa31,0x2afc5fa39,0x2755218bf,0x277d308c1,9400723939,0x2adc629f7,5339347,5437661,9677240691,9677531507,9677535603,9677539699,0x29ccb9903,9677609333,9677613429,9677617525,0x2a64ba903,9677277557,9677314425]
def lit28 : Array Nat := #[0x261536905,0x261537905,0x261538905,0x261539905,0x261d49905,0x2a54c3905,0x2a5cc3905,0x2a64c3905,9685449265,0x262c82a43,0x2a4cc9907,0x264d4a907,0x2a5cc9907,0x264c83a61,0x265d3a907,5052681,5466393,0x274549919,0x27454c919,0x274518919,0x275521919,0x277d4991b,0x2a54ef91b,9778280927,9778285023,0x277d3091b,0x29d48d9e3,5208349,0x2adcfb91f,5339439,5437755,9971391189,0x277d49973,0x2a54ef973,0x2a5cef973,0x2a64ef973,0x2984ef973,0x29d4f1973,0x2adcfb977,5339527,0x2b2d49993,5437843,5634667,5651053,5655149,5659245,5663343,5671537,5483043,0x2bad3fa25,0x2bc513a85,0x2bcd13a85,0x2bd513a87,0x2bdd45a29,0x2afce8a91,0x274563a93,0x274565a93,0x274566a95,0x274567a95,0x274568a97,5339601,0x2bad60a39,0x2bbd61a39,0x2bdd66a3d,0x277d64a93,0x277d65a93,0x277d68a97,5437919,0x2bdd6aaeb,6109222,5916729,9776987149,9854543905,0x25cc13c0d,0x261606829,5924927,0x303cdc82d,8830282767,6133860,5941379,8879737875,8879741971,9468680263,0x304c248dd,9777101843,9785490451,9854556249,9862944857,9911327763,9015695731,0x261609867,0x261c33c13,0x264c34c13,0x277e09877,5949585,0x30547d84f,0x3054ae861,0x3054dc86f,0x30550187d,9141529197,9149917843,5961937,5961939,9777232921,9223859225,9854568601,9911458841,9307921433,9307925529,0x261456c19,0x264c57c19,6342847,0x277e0c8c1,5970153,5974249,5974267,0x307cae8a1,0x307c589a5,0x307cdc8b5,9400708127,0x307d018c7,9467816991,9476283423,0x307d218d7,0x307c6ea61,0x307d3a8e1,6355177,9468709487]
def lit29 : Array Nat := #[0x308469a95,0x308c69a97,5990701,0x261612905,0x3094c9907,0x277c8dc25,5998921,6003037,0x269484c27,0x309cdc90d,0x309cf891d,0x309d01921,9853692967,0x2a4c97c27,0x309d1892f,0x309d21933,0x2a4e1393b,0x309d3093b,0x309d3a93f,6371657,9862990485,0x30ac97a97,9862998681,6015395,6019513,0x30bcf8975,0x30bd01979,0x261536c2f,0x261e17a93,0x30bcc5a43,0x30bcc9a61,0x30bd3a997,6388131,0x2ade179ad,0x30c537973,0x30c4c2a6f,0x30c4c3a95,0x30c56a9a3,0x30cd4b987,0x30d4c2a73,0x30d4c3a99,6035971,0x29f61ba25,0x27461ba93,0x27461ba31,0x30dceaa43,0x30dcefa61,0x30dd3a9e3,6404591,6408815,0x30e53fa25,0x27461ca95,0x30e560a39,0x2b54f7c39,6044203,6412913,0x30ed40a25,0x30ed45a29,0x30ed61a39,0x2b5e1d9ef,0x30f562a39,6257250,6052419,6261348,0x2b561fa2f,6068831,6425183,0x297e21ad5,0x31152fad7,0x311573a75,6085333,6089431,6441703,0x312575ad5,0x312578adb,6093529,6445801,0x312d77ad7,0x312d79adb,0x48fa5e5aaac400af1382b6856bb583f0ecf7045,0x5110ad86e301212d6,0x48fa945e098cefc01,0x9d13bebbd65437,0x9df58cb297b9fa,0x13beb21759fa,0x127a979e480113f0b578263484a1554841,0x52f0013be07a0fa61,0x200422af158f0f5e5af7,0x2afc8faeb5ee7ec6201f,0x48fa5e896004ef8443f0bacfdaf7,0x52f42d5eeb04fe2a63c6f1de589e,0x24f52f00113e98d55841,0x27454a0f8486ac05fad7,0x127a9780089f0890b531af73b88c963041,0x93d4bc0044f84485a98d7bac63b8414c3841,0xa5e896004ef8443f047d7baeb,0x51700115a1161eaf71e8aa957104,0x48fa2e30aa507d80115a77c22c3d5eeba87a243,0x28b856aac5d707cc6104,0x29a88fa5f2ec8b93cc47852b50c5af7,0x14da001ae90534457512040,0x14d4aed2f80015abad1c2f7,0x14be000600ad88b0ad7b096,0x13a3114222d583f0e578a43,0x49ea5e00227d30841,0x9470022b5df89f3bebdd6f0441af0b4a4041,0xc4b3ae7797ba62,0x45598d3e907d5524d,0x247c0098b1847b84a097,0x91f896004210ab31677d7bade4f21161bc3d046b5563af1,0x57b2221d039e24c3731663400842162948ef8c223e229649f2,0x1862614e8c4500046cb9af1872b5613a43,0x14bd114000453dc46cb9849856bd96d4395aa9360ac274842b5e5a63,0x130a000229df5ec2b5e5c158767b921263,0x1862778bb9d54d88c16a2ea,0x3114ef1d53e0b5175a47,0x90b2ea004d89f1,0x186242c02a5e3bc0056a2ea,0x485a5e23600530843,0x242d2f1de3aaa497b80008a124c9a43,0x189690927132,0x52f00108698cd840d,0x118a75422a6c3c8b5175a47,0x14bc1156a41527c98c81979,0x14bc77c32192,0x9c2216978ef8015ee2b0bb9930887ed4918a,0x90b3be004d8973,0x14bc0042292542446932824]
def lit30 : Array Nat := #[0x1384c552f1df002bdd6a0642ee115492ea,0x189677d7b97458e30dd4af1,0x9df74ab1c4fc3778af4c9da75,0x625af715eb1cc9af1,0x4e111f444a50ef8640d10be1baf0,0x9c223e8894a44b3be0057ba790c85dc342c7,0x9df74a1004d896,0x10cc61cefaf15ab07db08ad,0x9c223e97a249df002bd8c02925aa2b158992,0x210d094153706f44b894,0x91f52877e1caa95e057179263,0x261c562eb84eab125905,0x2344c3800158bd96a17787b0de0a90354f0be0fc273ceab1b3a43,0x8d13be00178c215ab0ee0aa43,0x2978218ac5ec9360ac2f84f0ad31aaa508250848d9,0x297800043158bd8d124d3dd05617c2785662d319f355446942094,0x52f1df000114218ac5ec689269632ef0e61d9ee20705617c27856908c5a63,0x6259df3aabdd6a437,0x8f23ec014ef26d0cabdd6a044,0x4791f623e0152f86586abdc00ad4,0x625af73beb50bb1fa,0xa5e58cb287f09559842ccba6c,0xa5e00225d30841,0xa22528bdd3c8013be47c209e34c6121e49fa,0x144477d212635ac2b579437,0x9df4c6bbd790c1,0x2978820013be314fda635de1a44dac7,0x29780089785a7ed212c75e098de4841,0x55fa5e0cabdc020002345c96a11e3f705e10977,0xa5e084254d290b32eb3176421,0x186288a25ad5448109bf8ae,0x297d7b80100a19467a13,0x14bebdc009c300a194f5a12,0x14bebdc008f338601440865,0x14da004e1973,0x297d7b801386014400cf,0xa5f0023cc32805100af422ad5,0x52faf700270c02abd08a7e457acc1fabc1608cb,0xa5f5ee004799c300a7d822842,0x14da00455843,0x297d7b8011e670c029f6,0x8ab084a4cd08ca,0x52faf70023cce1805,0xa5f0023cc57af008a6e458c1f,0x52f8011e61087eaf008aaf4dc9a2,0x297c009c33583f5782c10081155e9a3,0xa5f0023cce1aea5e0010fb045,0x297c008fd0d28b95eac2,0x536b433722b42a095,0x14bebdc009c35e0ef460a2e69eb0cdcc2f,0x14be70c81af045caf4be895,0x14bebdc009c35e01a5de8c145cd3d619b9,0x52faf700270d750fd5e01a5de844,0x52f8011e670d782c1008114dcabd,0x297c009c3358a4c4babc,0xa5f5ee004799c3,0x536b4f6866e44a984,0x29b4e134f68601081af037290d61895,0xa5f5ee004609b912884d40840,0x52faf7002120222f0372b0c4a186,0xa5f5ee00479844008bc16a2c3,0x14be004220692e4b05782c2,0x297d7b8011e6110022f0,0xa6d5eed3c62b430081a481ac15e26e521895,0x52faf700230434ade5e26e44a0fd,0xa6d372250f2040,0x14dabdc0084c182ba9e5a6e37225210bfb,0x52faf70023cc22004,0x14be004798c100aa1160ae37ba145ea91a,0xa5f0023cce11d51828b802af0,0xa5f5ee3cc220055a8bc42a972,0x297d7b8011e61104aaea,0x52faf70023cc22095,0xa5f5ee00479844,0x14be004229e53f201178095,0x52f8011e6114212f01286e517040,0xa5f0027e560841,0x297c008f308a011781b9,0x297c008f3384114022f0,0x14da04c6d81a,0x14dabdc008453fb085fd8d1,0x536af700238c22af15d47f46dbfb,0x297d7b8011e60104aaea,0x52faf70023cc02095,0x52faf70023cc022ea,0x52faf70021e84a29e7864955022e,0xa5f5ee00479804,0xa5f002114f29f900abc0210cb,0x297c008f386211402af0,0xa5f5ee00479ac1,0x52faf70023cc8322e,0xa5f5ee00479906,0x14bebdc008f3,0x297d7b8010d211175095586bc1dea85,0x297d7b8010081104aaf0,0x52faf700201022095,0x297d7b801008111782d4,0x52faf7002010222f0,0x297d7b8014ca111750944dc6e610986,0xa5f5ee00402044,0x52f8010081144aaf0,0xa6d5ee04d788fd,0x4f3af7002994228c4210fec588cb,0x14dabdc0084215699422908342bc5fd8b1,0x536af7002108558af4ca114841a15e28b94fbfb,0x297d7b80100825560a2e,0x297d7b80100825560aa1,0x52faf70020104aac1,0xa5f5ee00402095,0x52f80108a251783fb,0x14be00462094526b055022e,0x297c008f20081144a2f0,0xa5f5ee0040222e582fecc30cb,0xa6d002250dcc27,0x14be004928ca,0x297d7b8010088b960bfb,0x52faf7002011172c1,0xa5f5ee0040222e,0xa5f5ee004022c1,0x14bebdc00804,0xa5f002014c2a85,0xa5f002254231d545c788252842e68485935d86ab0521af0,0x53680112a34c5935d560b05219b2,0x52faf7002254222c1,0xa5f5ee0044a844,0x297c0080508a685fdaf0,0x297d7b80112a8b9fd984,0x14be004c2847]
def lit31 : Array Nat := #[0x297d7b80112ab05173fb,0x200560bc32fa2e4fc843,0x52faf700225560a2e,0x14be00402845210b0413976084128c42a0,0xa5f5ee0044aac1,0xa5f5ee0044aa2e,0x14bebdc00895,0x52f8011285d9a98c4582ba9172a0,0x52faf700211560a2e,0x14be004028272ec10822ac10d4128c42a0,0xa5f5ee00422ac1,0x14bebdc00ac0,0x297d7b801,0x52f80012ab0517397,0x14bebdc02bfb30a285feaf0,0x14bebdc02aea45cfecc2840,0x14bebdc4a8055d48b9fd985,0x14bebddfd905344101feaf0,0x52faf712a01560a2e,0x52f80012a015608652065c93db97,0x9d900025402aea45e3413f97d,0xa5f5ee25402ac1,0x297c0009553c5f5cba2e,0x52f80012aa78beb97,0xa5f5ee25402a2e,0x14bebdc4a805,0x40035d12a40d172a0,0x52faf712afed23985,0x52faf712a8b960840,0x14da25481841,0x800156b04c41a3,0x297d7b895,0x14bebdd17397,0xa5f5eefed60985,0x297d7ba2e5825f509043,0x52faf745cb04bea12,0xa5f5ee8b96097d,0x13cebdd3290959a2c08f216,0xa5f5ee8b8c32cd0866f48f216,0x52faf745cb0509043,0xa5f5ee8b960a12,0x297d7b9093fa10e13acd,0x297d7b90942709d580b0,0xa5f5ee8b960843,0x297d7bbfb7fa84c5aaf0,0x14bebdd172c1,0x297d7ba2e,0x536af74ca1044b8b0342425fda12,0x14bebdd60843,0x14bebdd60b97,0x2765178d05d42d53fa12,0x297d7bac1,5438199,0xa5f5828b800843,0x14be8b932b97,0x575ac1206254bb1a3,0xa5f5821084a985,0x14beb04009a216241465908,0x14beb054f9b8,0x53680112a610dc8c1,0xa5f5828b800895,0x52fac10021084a185,0x297d60801196f544f845,0x297d60801128a7dfe840,0x14beb0517001,0x52fac102610d458cb172f74f4af5,0x14beb04600a17fa044bea87,0x52fac145c10c20185,0x14be2854fbfd1a001c3fa86,0x297c000407fa414d12ec,0x52fac145c42021840,0xa5f5828b84a841,0x14beb0517095,0xa5f58225021985,0xa5f45c25021909372a9918b71,0xa5f5828b821a86,0x14beb0517043,0x14beb0517286,0x297d60a2e,0x297ce80d0142a7dfea86,0x14beb0421840,0x2bad60897082478849a5,0x297d60843,0x14beb044a8ca,0x14beb0420095,0x14beb04201b9,0x297d60840,0x14da25c20801,0x2bad60897082478869b9,5438145,0x14be0048d043,0x14be00421095,0x297c00840,5437441,5437504,5437589,5437998,2655,2703,2718,2720,2722,2595,2607,2104,2178,2256,2348,2436,2742,2744,2746,2748,2512,2889,2901,2260,2270,2911,2352,2364,2925,2440,2452,2750,2705,2988,3000]
def lit32 : Array Nat := #[2278,3010,2374,3024,2464,2667,0xac10027ec4b9933f04208543186a30177bd5,0x2b0400a6d08010d752ef,0x1582468854353f8a057bbd5,0xac158c1209991a164428324355290e6259fc5d4bb940af7,0xac1590122279333be2a85910a8671261daeb,0x1582005368973847e085435180bb97bbd5,0x5608014da10021af7,0xac10029b420043,0x1582005368407fabbc2a9af,0x1582005368405d4ff57790a,0x5608014da1017bbfd5de42ccc9f9,0x9df1567e0812c2,0x400a6d3be2ad752ef7aa794fc102,0xac10029b4202ea5eeff577bd5,0x1582005368405d4bddfeaef,0x2b0400851166bdd619af,0x14da254212ea5eebb93fa42,0x2004288ab5ee8350797b,0x2b0400a6d080ba97bbfd,0x2b0400a6d080bbdea90a,0x400a6d12a77c55aea5de795ea977,0xac13be64c212ef35d0e61e9f9,0xaca32610977b79,0x1582005368405d4bbcf2bd5,0x2b0400a6d080ba9ccaef,0x100214455aea5eebb8bd9ef,0x8014da2ad752f73d2bb9ea902,0x5608010a2254c98425eeb0d763d54248361e9f9,0x14da254c58425d4bdd77379,0x2b0400a6d080ba97bbd5,0x5608014da101752f7,0xac10029b4202ea,0xac81570ec812df,0xac10029b4202ef,0x5608014da100bdbed,0x5640ab5d6408f1b89,0xac10029b420102,0x158200536840,0x56510387a19154aef,0x56510387a19158af7,0xac62070e4552d5,0x2005369032170ae14c3d8766ba1c843,0x5608dd89e278c5c2d87b0e4ef9743f878d752ef,0x11ba278c5c2d87a5d0fe1e35d4bb97bad4,0x21222789e3aa62e16c3d5290e4ba1fc3c6ba9772f7,0x56084889e2584f1d531a62e16c2b87aa521c9df2e87f0f1aea,0x158200536977,0x560ac609113c4b09e3aa634c5c2d8570f54a4393be5d1212ea,0x2b0400a6d,0x15820044a8970867ecbe90a26630177a43,0x9df5de98d79173,0x56080112a25c219775d47ec99aef,0x2b040089512e10c2aaea5ee7ecbe90a266301772d4,0xac10021004a8432eeba97b9fb,0x80112e10cebaf75aab1d779de,0x1002bdcfd2c75de77c9a9731b21149d1b1,0x2004202f73f490963aef3bf065b8973,0x12eabd4ef91c26b0061caf0,0x10021004b843204bdcfd2c75debd4efc19,0x200420097086409732f73f4b5563aef,0x80112e10cebaf75aab1e009de,0x20044b8435ee7e8baac780277c8e13559ab2e1c9b1,0x80108025c219775ee7e963c0159277e0c973,0x100225c21af73dcb242bc0336247cf99fd,0x100225c21af73f45d563c0159277c8e1357d700d659b1,0x80112a10cbbaf75924d4d81fd,0x2254bac013be4709ac033610e568af0,0x277d63c4b0021917b9770d0a508f9c2,0x1002254219775ee7e9639df360a5178bd7,0x400a92080254219025ee7e963ae8503004efc19,0x44b9085ee46a1ac215567c942bd7,0x4580aa5ee35cefc3186ab79b0899,0x112e4217b97580246a18c358730849aaf0,0x158200420095086409752f7,0x100225c21af17d2b1df39de,0x4008435ecb1e1b8c03ea315551b1,0x80108025c219025ec93563c19,0x112e420812f649b0dcba9df85f0ce0f935,0x2b040084012a10c812ea,0x400897086bad7b91b,0x8015245dd75af559677e0f9fb,0x4ea8aa5eeb50efc37,0x15820044b8433aa5dd75af7,0x80152425c219d52eebad7b1de,0x15820044a8435d642899a43,0x9df4c6bb57a173,0x2b040084012a10c811fb,0x400a9208677cfd2c95da788b9ac6,0x100210d789df3f4b51639b1,0x200549043154bc4ef91a3f4b25212d4,0x5789752384d601af2,0x56080108025421902,0x200421c335e2b50fdac7,0x8015241002190808a5da19c35168a9e24aeb,0x1080411b0c495d4ded222f6,0x2100821932eca505a36189312d7537b,0x80112a10e19aea3f64d563af6,0x264e1ac31528aa57324258ebdcd39b1,0xac10021004a843,0x20048c2f13445216a2c734c2d48e908,0x400918156bc42a8b10885216a2f33bd11d63aab,0x801230bc42a91b58e6c1318f5,0x80112a1547010d,0x80112a2ac59af12045d56a2ed5be77857a703d07d223ac7,0x22cc0eaed15eb25319b1,0x20044a8ab2045d56a2ed5be2bd381e888e98cbec1f,0x801524254558b35d67e97b102,0x20044aad44064340941f,0x10022557891f3be6896a2033c415d6390d,0x112a108579b94c6b7d4341f,0x10024117897720615d638f5,0x895084bda1eaa75a82bcdc9e74c6ab20fa42,0x400895084bacbbaf620668953a033c42bc2bac7,0x2254212eb5ec77e1eaa75a8de4f10af3ce98d5641f,0x8014d82544b8425d65dcfd2f6,0x100225455aeb3dcbde0f902,0x44aaeb2ef0dd7b903,0x15820044a897084bacbb9fa,0x21013ca474c2161a2b75,0x56080108025575977,0x15241004a8425d65d8d12d5,0x20044a9765a880e0f9fa]
def lit33 : Array Nat := #[9215245337,0x80112a109789763444696a2c7,0x200549095084bac819df4ea7ed31c1f,0x5608955d65d93a997,0x481ad44c62bd53af46e302609855,0x400a9212a25d759033beb50fda631ea2bcfc2a7,0xac10021004aaeb,0x4009181564096885849a7d10c802,0x8012302ad751022ea9d1131e968a16155af6,0x112a2ac811754e877c2c2f75e06c109802,0x80112a1097510258e9d0f90ae,0x44a8ab166409638444e907c57972,0xaea3af125022f6,0x1002254212ea204b1d3a41f,0x80112a1097510258e9d17b0ae,0x1002254212ea204b1d3a2f6,0x10022544b8425d440963a74,0x4009181562cd7510258e77a22af6,0x12302ac812d558e9d57baf1,0x22ac812422ea98d55a0f5e4ac0bec21,0x400a42528aa4268f7,0x10022ad731024845d457c475ee98d7841f,0x1002a484a897084ba8812d5,0x8012302ac812435e28342c002,0x4210552eebdd789c27d600c853d9,0x10024604b8425d44093aaf748632cd8af13849ed329df,0x20053609512e10975102,0x15820044a842206b197ba4341a9e4010ae,0x80112a1097510358ca5131af71f690c2a977,0xac100240d78a430aa314bb18b,0x15820044a8425d440d63002,0xa9212a10881ac65e2bdc01855,0x2b040089512e109752c6,0x400895084ba88191a58ebdd78ad4,0x20044f89508440d63af70aabc56a977,0x9df5e2b5519243,0x40089508477d7b8555e307e0797c3dcb55bda63,0x20044f895084ba88191a58ebdc2aaf1,0x80112a10881ac70aabc121977,0x80112a1097510358e009782d4,0x44a8423bebc16a91f484a521cc3d55307e18a63,0x2004ba2f70041552598b87ab7858c211c02bccd193,0x4009040845d17b802496b54c5c3d5bc2c60fc2186298942a75,0x2108ba2f700415525ad54490f625c3134ca160b8ae,0x40089508440d63af7004bc16a977,0x22542110358e5d9218ae,0x4010554862bc2dc13,0x80112a10881ac7004bc0bb243,0x44a8ab206bdcc99fb806b2555a63,0x1002bdcfd9fd802175648c5,0x1002a484a842206b1d7b8025e05d93f8ae,0x80158e1557824215e315319fb,0x2004c39df58e155781764842bc62a63,0x2005732c75ee0092109b18a989649fb,0x20054909f12a10975103234b1d7b802,0x20044f895084ba88191a58ebdc01af1,0x89520600d21977,0x2254212ea206b1c01ad4,0x112a25c211745ee00d7811f5290f53f9ee85e7cc848ae,0x8953be469638035e047d2129486f0e484a63,0x44a897084ba881ac75ee00d78177,0x112a10881ac72ec64c09a43,0x21004a8425eebc16a97e2110be258c4,0x21004a842206b1d7b8035e0b54bb055,0x8015241004a8425d440d63af7,0x130e108efaf15ab0be0fa43,0x4008950845d17b27f49b0bc0129687707c268ae,0x1002254211df5ecb55269c10aa47e1dc1f3dcb6857a63,0x40084012a1097510358ebd801177,0x112a10881ac75e2b54bb243,0x400895084b1d7b24d4fa008bb0ae,0x801080254212ea206b1d7b002,0x40089512e40d63af649a68801977,0x108025563af136092c019fb,0x158200420095,0x10029b02005418ab197baea314f54aa802,0x14d840c8391f5e2bdcc50f585200c4b9fb,0x53610320e47d632f74869fcc53d51eb0a401897,0x227cc515500625832acb,0x20053604020641c2a10d20ab197baea,0x80120ab696a2613aeb2c01097,0x20042005420ab6931ad44c275d65802,0x482ad64c2b2c01897,0x89f20a75d6580312c4661ba43,0xac1002101632f7,0x10029b08691f18a9f57b2eb12eed44d9fb,0x100227c868c558c98d6a2f615a134fd1df,0x14d84357b2eb136ac53cac8,0x20053604008443482ac65ec0104ba43,0x20053604008443482ac65ec00802097,0x10029b02010d20abd9758042321107aa43,0x10029b02010d20ab517b00423248422243,9013804051,0x400a6c0801082a10d20ab197b002,0x29b08691f15ebd97589700a8c13c9fb,0x10029b02004221a415630af5ec00c4ba43,0x20053604020e1088690558cbd801897,0x8014d8100869055a8bd84b243,0x22ac8fa63236bb5649fb,0x44fa63236bb5649df,0x5318af276014072ad,0x89f58c98c579195da4ed64864,0x1582004202c6,0x10021002a10d20ab1d7ba245a84c931802,0x4008400a843482ac75ee25d6a243,0x8010801508690558ebdc4bad4,0x1002a508f8c55eeba9219e215a3d1781df,0x801528134ec8bf49eaa5792ef,0x40089f21a43d4a44723eb1d7b918460ba9219d43c4fc45684d,0x100227c2110d21e41563af72310dd6aa43,0x40090518ab1d7b89748477d3184d,0x80120a31563af712e908efa63,0x227c8390558ebdc4ba4223492c9dc13,0x20044a1054f225cf711a5e0f5e10c271810e4cb18b,0x20042009458ebdc4b9df,0x89f20a68963af748426d3198b,0x100243d4a447896b1d7b8974847786198a,0x400840128b1d7b897,0x20044fac712c62832955,0x20044f90558ebdc4b11923648422243,0x89f52847d63af7236908efa63,0x40089f20ab1d7b919236111211df2e4120c5954,0x113ea51732c75ee90964955,0x227d4a2f75bc4652118a,0x80152427c828ab58ebdc8c91b08830d211df,0x210083ac75ee4653189a296014ebc27,0x2a482010720a68963af7232908b9a63,0x400a9208025163af7]
def lit34 : Array Nat := #[0x80158ebc5131b8486628ef8c1,0x200462ac75ed0dd131b8486628569df,0x40084220a31563af644c6e21ca43,0x400ac75e21a4c60f5,0x40084021e41563af632c25cc59e3,0x80120eb1d78c2727626cb9a63,0x400ac75e25cc348f5,0x8010a8b1d78c2732c6e09d8483bc98850ad4,0x20042009458ebd84b98b,0x400840128b1d7b097,0x40084020a2ad63af632c6604b1df,0x8402071257b42732c808b989a,0x8010a8b1d78c2732c6e0ef13b09026d312d4,0x2b0400840,0x1002a4820af72ee848fd897,0x1002a4820af75e298d6a095,0x4008415eeb504a097,0xac1002bdd631043bec5cf197789e120fa8a5,0x2b0400af758c410efb173f678c83177,0x1582bdd7891f7ba5f402976,0x5608015eeb18821df62e90cf1805,0x2b0400af758c4948d1f9,0xac1002bdd631043bec5d2191a,0x15820057bac620877d8ba43,0x801524bd48f9df5d6b2e0f9fb,0x57bad412c754efc37,0x1276b508191f3167edcec27,0x5608015eeb18821df,0x53613b25ebdd6a1d53bd12e18c27,0xac1002bdd63104,0x801276bdd31ad412c414efc27,0x801524bdd6a10b62a708ef8ac314ba8fd977,0x400a925eeb508591f62a708efa12158629751fb,0x400a925eeb188591f20ec54e144b3be8485618a,0xac1002bdd631df,0x10029b020af758c414ef427,0x15820057bac6,0x85a5eeb1c8f0272e4a513c902,0x49daf758e47a25af1,0x100210563897484bc0fda63,0x200420af758e410ef897,0x2268ef8963609de1b90a,0x200420af73be259789fa52909e07c4b,0x200420af758e77c4b2f1,0x200420af758e77c4b095,0x4008415e4b30abaa948437531a94,0x8015241057b91f3f6aa5210a7,0x8015241057b9df23e62def9fb03cbc96615708506554b79,0x2005490415eeb1cef91f20662def9fb,0x1002a4820af73be259781032ef0dd31c27,0x8015241057b9df23ebc0819773dc98caaa74,0x2005490415eeb1cef8962ef0dd21263,0x10021057b9037be475579934e89e5f589f,0x400af72065dcf72cd4f22b8cb849,0x4008415ee40def9773dc8908eaab55e64cf2a7459a7f0d944b,0x100210481bdf2ee7b955b3b,0x801082258b91e72ee64d429e2,0x801082bdc8190b7be5dcf722423aaad56aaf3269d0f28ab,0x801082bdc8f903216f7cbb9ee44847555aad55e64d3a1e5,0x2005490415eeb1c821df,0x10021057bac73bc754eb895,0x2005360415eeb1c822f1,0x8010825cc6190348498d780ab,0x400a6c082bdd63904,0x8015241057bac720647cef9fb,0x1002a4820af758e414efa63,0x4008415ee414efa4b23a35c2109f,0x10021057b9053be92d124374c4a1455977,0x200420af720a77d2591d1ae2acdc09f,0x200420af720a77d25a243f4989428ab,0x2005490415eeb1c829df,0x400a6c082bdd63af1,0x400841206258b98c386ebc055a63,0x10021057b9053bd0dd780ab,0x2b0400af7,0x20054904158cbac82097,0x1582005758ab3f627860177,0x1582005631df23e2acc59fb,0x80158c98d6a2eb3be258ea9fa,0x56080158c77c820ab,0x2005490415d647cfd895,0xac1002b18ef904,0x56080158c77cfd8ab,0xac1002b18ef9fb,0x1582005631df,0x2005490415d646cb99fb,0x2bd8a1ad454f0b5561e685edf50398b,0x2005490415ecb18a197308825a1b8ab,0x801082b193191b326bb56489f,0x200420a635dab24aa895,0x2b0400ac6,0x801082bd8efc2b84f07e22c493607e855a63,0x801082bda249fa1402acc5897,0x100277e13c372f03e84b2d4,0x200615c371565c93228b1c0258fa3e1,0x4008415ec77cac42783e6c0fd0ab,0x2004209df3f49dc55097,0x4008415ecb1cef89f,0x200420af658e278559fb,0x200420af61567e84a097,0x400a92276bd8ef8ac86e2504b4276ca5f16aa63,0x1002bd8efb655aa41d3a24a,0x400af63be2b04a3655aadec83a74,0x8015244ec2d2f659277c4f0ab86e2504b154,0x8011807ea06ad4,0x4008415ecb1c600ab3f4554c6a63,0x2005490415ecb1cef8ab,0x200420af13be2a8fd097,0x801082bc5639df13d0dc4b095,0x20044f01c4e865d3b954,0x400a92082bd9639df,0x93b5ec7782209686e41e17aa75b50b615c2783e798bc2d4,0x4008415ecb1cef0ab,0x24ed7b1de3af12450373,0x4008415ecb1cef09f,0x4008415ecb1cef0fa892f5d58895,0x200420af658e778aa449,0x1002104baa97,5638145,0x2000ef84058cbdc55902,0x2000ef84058cbdc819fb6fa8c1bcaea,0x2000ef84058cbdc819fa,0x100077c202c65ee40dbcaea,0x5609df080b197b903,0xac13be101632f7,0x1000469492755d62acb9102,0x1000265759033f6659bc906,0x8003be10131ad45d640c7a844]
def lit35 : Array Nat := #[0x5609df080b18819fb,0x100077c202635a8bac81844,0x84d132284f3ad45d6b2553c3b87aab05f24d,0x22856a2245d70ec602ec,0xac13be10163103,0x2000ef8404eabac810ab,0x158277c202c6,0x800234a5163af74f22acb9102,0x80020840d21844,0x8003be2848205518b12d63af7206b51122ea,0x4ef8c5896b1d7baeb,0x4001df1322848205558ebdc81ad4,0x4001df208a5062ae658ebdc819fb,0x109a77d63c3718290856a63,0x2000ef9040ab12d63af72065d0fd044,0x2000ef895132b1d7b9035aa114f9af1,0x4269df142a5163af7448aa4602635e07f08f8f5,0x2134ef8951322842aac75ee40d122a918098d78177,0x4001df12a2645085558ebdc81a63,0x89986e301212d6,0x10002657b97486e3012118b1bb07e1ea75,0x20004caf73dc11555a421bab361e9f3,0x800080bdcb910386e114602ab4843760f977,0x4001df080b1d7b8ab,0x8003be10163af7,0x100077d3bc1f86e408830ab,0x4001df13228c8d2f683f0be1b902,0x100041224af683e40cbc044,0x100077c4a8995ec7ea0f95c15611531ad4,0x277cc3af13f507e17a2615679d6aa43,0x8003be2657b2c983f0dc6026379690a1da75,0x4002c75e298c6e821,0x100077c4a89958ebd881a6349af2d21177,0x8003be10163a63,0x89986e301212d4,0x40004058ebd8818c055662d75177,0x2b04ef840,0x1000bdcbb9fb1544696a0375e30844b91e01ea49da972,0x100077c20af72ee7ec5511a5a890c1baf1863084fc097,0x2b04efaf720442921af186203cf1933,0xac13bebdc811fb5a890d87af1,0x2b04efac62047ed21af0,0x100077c20af72ee7ec5511a5a890d78a920e3084fc097,0x158277d7bac62047ed6a243,0x2b04efaf758c408fdad4,0x5609df5eeb18811fb,0xac13bebdd63102,0x8003be1057bac62067ec55977,0x10001057b9033f690d78895,0x15821057b9033f62acbb2435e26b949097,0xac1082bdc819fb4ea2acbb2435e246987a92,0x15821057b9033f69d455976486bc48d30f,0x2b0420af72067ed3a8ab2ec90d7891a,0x4001df082bdcb90ab48646caac29,0x5609df5ee40cfda751565d921af1,0x158277d7bac63f6b5055a43,0x21057b9035d661dbc895,0xaf75d698c83993,0x8003be2617b9fb5d6919669f85962505791a,0x13be2617b9fb5d6919669f85960004a0af,0x2b04efaf758c7ed6a0ab,0x9031547957520c,0x2104818aa486835788d7,0x800082bdc818aa0a8b28c991a24a90d06af1,0x5609df5eeb18fdad4,0x8003be1057bac62067ed6a8ab,0xac13bebdd631fb,0x4001df082bdd6311f596251319e220a6e4f211a,0x8003be1057bac62e47e84a243,0x158277d7bac6,0xaf75245dcfdacc00a34c25c01,0x4000415eeb1c811fb,0x9df5eebc617973,0x4ef8415ee254baaf13610553a263,0x277c20af758e40a1baf1,0x9df082b1c0e9fa5e0788b9a63,0x4000985eeb1cbb9fa48492d3aa9400a1a16f11e,0x54a2ad2387f0502cc,0x100077c20af758e4093a897,0x2000ef8415eeb1c81275,0x800130bdcbb9fa2ea4cd781e332f004b911e,0x8000822542297549700d64a95,0x420af703a114f72ab59a47de49b3,0x9df082bdd6391803a254229ee2eabc200c0359b0e48f8d9,0x13be1057b8952ea4cd781e332f00601acd87247c021f20046c13c897,0x2000ef8415eeb1c81172,0x4001df082bdd63902,0x20004c2c72067ec4a932,0x21057bac73f625618c35552a51212d6,0x800082bdd639033f7064cb095,0x2001639fb2342b04a18a,0x1082b1cfda750ec10c4a107484f7d6611e,0x40004158e7ed3a91a0ec10e17894484f25efacc,0xaf73fa10c83acd,0x1082b1cfda4b4ea1d82189420e9096611e,0x10001057bac72067ed3a9e3,0x10001057bac72067eccb095,0x4209034262512191e,0x200020ac72067ec4a243,0x100077c20af758e7ed3a91e,0x2000ef8415eeb1cfda75,0x420af72067f53a095,0x200020af73f692e01ac90ae41084a95,0x4000415ee40cfd9fd42692e00c03592aac4a11e,0x8415ee40cfd9fd42692e00c0359200155894,0x4001df082bdd639fb,0x2000ef8415ee40cfd095,0x9033f42512591e,0x8003f42ad21c13,0x40004158e250dc842,0x84158e2acea1050be315198ac,0x2000ef84158eaa44a1e2156b308f9d44c6b582f9fc,0x2000ef84158e7e84a275156b308fa43,0x8003bf0dcf10ab4845dd6b413,0x2000efaf758e5c84a1e25e047d212942ef0e5270d35eb00c2f8ac,0x100077c20af758e9d5661fc,0x2000ef8415eeb1d3aacc,0x100077c20af758e9d521af1,0x2000ef8415eeb1d3aa43,0x4001df130bdd639033f4250f111e,0x2000fd0ab09210d25c13,0x277c20af786e250f127920e7548faf184f05421a63,0x9df0827888fa99,0x9df082bdd63c371287893c9073aa47c21af1,0x8003bebdd639723f4250f12945cc9088fc39158bc02fa63,0x2bdc8397485298a1ebdf,0x2000ef8943c42ad6f0ac3170a49f18c,0x2000ef8415eeb1d3a8ac]
def lit36 : Array Nat := #[0x277c20af758f0dcf141f0929088fc3915b0a61daf1,0x9df86ea520fa4223e2b578263,0x4001df082bdd63a75,0x21057b9033f42513a0435e303c3b11e,0x21057b9ee1289d02198b5e30560791a0ec7ccbe200,0x21057b9033f42513a043316bc613c1581e4683b1f3,0x277c20af758e40cfd0944e810cc5af1,0x9df2067e84a40108661d78263,0x1000bdcf709480210d25aab23ef7cbba133d22b8cb8ab,0x80008a92cf9413,0x4002f72065c8fd0944e810c22a4b55698942bdf,0x4001df082bdd638ac,0x2b04efaf7,0x15e2b1822a6f,0x158277c811fb2e4479219fc,0x158277c812cd3f65c88f243,0x1082254bba633f678c4bb715da4f96f89a,0x2b04ef8952ee98cfda753c6479211fc,0x158277d631023f69d4f191e,0x2b04208952144ed75a61,0x2000219b1486bad539c4,0x1582104811fb2e44ed21aeb,0x158277d631023f69d4f1a43,0x2408fd91f01f00601a92,0xac13be408fda753c647d212d4,0x2b04efac62047ed3a9e3,0x5609df58c408fd973,0x2000ef8415ecb1881274,0xac13beb18811fb,0x158277d63102,0x800082bd9631033f69d521895,0x2b04ef9033aa90c4a11e,0xac13be40d21aeb0a8b205539d,0x158277c819fb48610d75977,0x5609df2067ec8d24312847c9daeb,0x2b04efac63f69d4f1a43,0x8415ecb18819fb4ea98d21095,0xac10829d44a2ed12e5d821a93,0x2b04209033f69d43b263128bb60091e,0x4819fb5bf01c21977,8871492243,0x2b04ef9033f69d48d0764c69084a2d4,0x5609df58c7ed3a9e3,0x5609df20690c4a11e,0x5609df58c7ed3aa43,0x1082bd9631033f69d521095,0x4ef9fb5da98d64877,0x2b04ef9033f69d455a42128b5131ac9,0x5609df58c7ed3aad4,0xac13beb18fda75,0x2000ef8415ecb1881a74,0x4001df0825dc62a63156bad64a4b3a84142f8ac,0x100077c20af658c7e84a1e73c4b5055a43,0x4efac63f4250f39e25a82ac83ac95da62d6f843,0x2b04efac6,0x277c20af158e408f1263,0x210578ac71d0191018a1,0x9df082bc5638e8204788632d4,0x20004c1335b492dabb73,0x2000ef8415ecb1c81275,4341980,6330471,6330439,0xa633f410c55c13,8871312403,8873089201,8862886931,8864700571,9794734167,5679808,0x2bdd75ad5,4511902,8862882417,8594262171,8653167629,5700509,0x27e44b91f,5659283,9677027833,4325534,0x24f96a04520698e0a979,8946990099,5343728,5708703,8594487363,8872233135,9323973645,0x2b008d11f2e47ec218af,4297182,4436446,4952542,4194380,8871319983,8670030329,8879745529,8594266289,4403590,0x45624d5ed0be1384350825131aaa8564246cc15,5087895,5681780,4993419,0x2bde27adf,8862886551,8594262173,8653171725,8611129775,8988399955,9794734111,9686825511,0x309d19919,0x8ac00062c219775ec68a15a6349b0ee139ee2070bd2143908a77cb1c15,0x3114004393dc46cb984984ebd96d24d5aa2b52141508a98de5c2b,5698168,4333764,0x20017b1df8767b856a6308a90a0abcb,0x25dc139f9,5671575,4645829,6367493,4727174,4549177,4499717,9215768843,8862869767,5722816,4329650,8661601293,8862869769]
def lit37 : Array Nat := #[8862890323,8653175123,0x10820053089f,4327577,5466265,6342809,4508507,4542838,4723062,5017704,5017774,5017862,4501790,4772318,5689974,5636735,5702264,5726912,4366602,5636775,0x2bde25adf,4444166,5466285,4549467,6342829,0x29f5128ad,4550829,4331693,4549235,0xad486e908600ad,5474477,0x4c99d5216a497b8003bc90c22849,5352325,5208965,0x2b6d79c4f,5677684,4510010,4915541,5208542,0x108200530897,6404657,6294210,4587998,4586135,4731141,0x25dc329f9,0x25dc559f9,8619547129,5556505,5481027,0x578c4500109e1cc314865cd6a91b,0x290e0fc395e31156a844,6199610,5685876,5480997,8594626637,4546950,5351924,5544217,5343513,0x30a48ca35,5933159,9686829609,4586041,8946997679,5636719,5636757,0x9df03c0060fa61,4497674,6093537,0x13bc2b055845,0x307d3ea25,6298308,6318121,8712109069,0x30845fa35,5663381,4586131,5466373,0x15d600625af723e77cfc044,4378938,4505902,5692102,5474375,0x2bdd6daf1,5933145,5933127,0x9df082bc5639754e898d25b73,0x10001056389508a7b958af349af5c8fc13,0x4001df130bd9639022107cd2691f85e5ca19897,0x100077c20af658e40931a4d,0x2000ef8415ecb1c81263,0x20004c2f158e5d53a1e332e92e17b73,0x200020af158e254229754e878d55a4b,0x4001df082bd963902,0x10001057b0e812a6c224c13,0x4001df082bd963895,0x8005e2b1c839fb,0x4001df5e307cfd0ab5aa98db0c13,0x44a42f5ab09d42243,0x1000bc56389449a47c4b8af6dea11210ac,0x100077c20af658e9d575263,0x20020f8493f42ad25c13,0x420af123eaadeb897,0x4001df082bc4f71e215692c8fa6227c2b0c5bd7,0x2000ef8415e22513b9ee3c42ad2591f4c49089f0ac,0x2000ef8415ecb1d3aaea,0x4001df082bc563903128124fd1e25d698d6a24d,0x4ef8415e2b1c4a1fa3c498d6a11e,0x8003be1057b2c74ea98d6a243,0x100077c20af658e9d531ad4,0x8004ea41d75ad5,0x277c20af158e3a04a1fa3c4b510191e,0x4741fa156b5021c13,0x4efaf13dc7896a2ab0865d090096,0x4001df082bd963a75,0x9df082bd9638945ab00cfd93b15810c6ca63,0x4001df082bd9639fb,0x800206ac4f704549a10cbbc13,0x8003be1057b2c74c6ba883097,0x100077c20af658e98d75106,0x100077c20af658e98ce0842,0x800082bc5638944e87b8f3a4d23e41c56097,0x800206ac4fd26308a93421c13,0x2000ef8415ecb1d31aea,0x4001df082bd963a63,0x4000415e2b1c4a1e35566fc8f842,0x21057890355647def897]
def lit38 : Array Nat := #[0x800082bd8819721289f6019fa55693421906,0x4000415e2b1c818944e878cf724d23e2b083897,0x1000bc5638944e878d258ac23a4fe13b7b,0x4001df082bd963aea,0x9df0820017b2c7,5638623,0x1582bdc4b8995e27556a2ea,0x1582bdd63040,0xac15ee4bcc99d508ae556a2ea,0x1582bdd63095,0x4ef1035a8baa188aa,0x1582bdd632ea,0x420a6159617dd4955,0x4b9af758c10481a0c4c22bd65843,0x2b057bac6,0x2b057b8405d4125302f1,0x8994850bc572d6,0x560af7080ba856193,0x560af7080ba824af1,0x213563899484bc154aaa,0x2bdc4ca943ae5d459a4289698c22849016f25582ab,0x113290824aa8,0xac15ee101750ac,0xac15ee101752f1,0x109ab1c4ca424c62bd78193,0x1582bdc202ea,0x2b057b840,0xac15eeba978902,0xac15eeba978ad4,0xac15b509e0ac0f20698d010ac,0x1582bdd752f1,0x460ac7082bc04a80f08a66debaf3,0x97358e64c36a61,0x1182b1c2091d5e02540784548466d54aaa,0x1582bdd78102,0x8005ee2594a2432f109d58044,0x15eebc14a24323217cecad7,0xac15eeba931a43,0x2b1c208965e098cea8bf,0x2b1c83a630beaa977993,0x1582b1c818453e68ccc3af3,0x560af75e098d212aa,0x12e6b1c20a630beaac57b17,0x4ef2f720690822ab06c27c0bd39f,0x9de5cc92c81a634841157936184e5e967ad6,0x27b881ab05af0a4bc0aa,0x1582bdd75263,0x2b057baea,0x12e6bdc4b2eb84f0dd12243,0x2b057b902,5638903,0x2b0575040,0xac113090dfc902,0x2b0575243,0x2b0575102,0x1582ba9318bf,0x1582ba931be9,0x2b0575263,5638890,0x2b05361e40ae7556a243,0x80003a37457a61,0x1582b18200bf,0x2b0563040,0x9733261b564a61,0x21dd319930dab26019b1,0x2b0563102,0xac158c111701d4,0x1582b182239f,0x2b0563044,0x1582b19219d5,0x1582b18ea39d,0x1582b19cfa43,0x42085f4c2b25d4955,0x2b056339f,0x2b0563243,0x12e698c209070bf00d64955,0x108262c9f0ad,0x531849806b24058dd,0x14c640e23ad408ab7d6493e1547c805af5,5638854,0x2b0420044,0x2b04200ab,5638208,5638212,5638723,0x9b012a03d31c0d,0x2b0481263,5638402,5638755,2753,2759,2773,2794,2796,2671,2687,2709,2727,2779,2731,2676,2800,2656,2658,2684,0x52329209a005588f5,0x46290212e2ac21001,0x10884084b8ab,0x25dc5b1e31bb0d625af7,0x225c999e3876bd8fe279,8858509570,0x1080110210015eee7c4b9df,0x210022042002bddcf897,0x4200440840057bb9f,0x1080110210015ee25cefa79,0x210022042002bdc4b9df,0x4200440840057b897,0x84008810800af7,0x120610800a7912a5e87f993,0x420044084005a8a7923cd14bd247,0x21002204200225cefa79,0x23148184200277d3c095,0x420042002bd84b894,0x84008810800897,0x108011055801,8858509312,4325444,8879870123]
def lit39 : Array Nat := #[8858898433,4325634,0x97a32f0f625af7,0x4818012f44cc4a99308465d7b2de,4325377,2112,2201,0x1088004efaf7,0x45598b3c6bd8fe2de,8875497473,4333739,2116,4544513,4549087,4549367,4194370,4724885,0x897244bdd3c93f,9307191451,9307470583,9307470407,4544663,4545246,2219,2064,2114,2516,2422,2049,5748887,0x2bdd3c9df,5173397,5749214,2807,2764,2631,2782,2973,3072,2754,2199,5175445,2527,2543,2240,2330,2197,2420,2669,3091,2533,2673,2675,2306,2707,2818,2573,2869,2871,2310,2760,2142,2426,3140,3142,2451,2791,2222,2885,3085,2984,2812,2389,2058,2839,3110,2367,2571,2547,2804,1]
def litRead (i : Nat) : Nat := ((if i < 2560 then (if i < 1280 then (if i < 640 then (if i < 256 then (if i < 128 then lit0 else lit1) else (if i < 384 then lit2 else (if i < 512 then lit3 else lit4))) else (if i < 896 then (if i < 768 then lit5 else lit6) else (if i < 1024 then lit7 else (if i < 1152 then lit8 else lit9)))) else (if i < 1920 then (if i < 1536 then (if i < 1408 then lit10 else lit11) else (if i < 1664 then lit12 else (if i < 1792 then lit13 else lit14))) else (if i < 2176 then (if i < 2048 then lit15 else lit16) else (if i < 2304 then lit17 else (if i < 2432 then lit18 else lit19))))) else (if i < 3840 then (if i < 3200 then (if i < 2816 then (if i < 2688 then lit20 else lit21) else (if i < 2944 then lit22 else (if i < 3072 then lit23 else lit24))) else (if i < 3456 then (if i < 3328 then lit25 else lit26) else (if i < 3584 then lit27 else (if i < 3712 then lit28 else lit29)))) else (if i < 4480 then (if i < 4096 then (if i < 3968 then lit30 else lit31) else (if i < 4224 then lit32 else (if i < 4352 then lit33 else lit34))) else (if i < 4736 then (if i < 4608 then lit35 else lit36) else (if i < 4864 then lit37 else (if i < 4992 then lit38 else lit39))))))).getD (i % 128) 0
def reason0 : Array Nat := #[0x88dd948ca2,0x91f594aca2,71046096,71054288,0x8795956ca9,72659921,72668113,0x58d8c5e5512eeaf52b98a630ed07625f965620f48a239a,0x55014c7601b1b0774c13607e65574e8b29e987c59613d25f732a98c599430232909bb993,0x33d420bae2595ec815faae9d46a451,0x13bb133cee6225,0x1bd56658346ca4250b2895f287d,0x22de30d14dd9596b3,0x2c11b5a120194b8a1,0x28bb48f5eae99089f,0x15d686655f2cb3a6489d594ebac5e82c7eb745006374f558c2ca6,0x160a0d7130eca8607b0412e3997,0x67acb8a65424609c04af,0x8cb522044e637b2bb3325151d9970504ca5b9eb97389fec6daddae2d71494f1a5ac0d95050e653a069039998404138080e0551b2b1b994cca328009d15fd4ca49f25501e20ca,0x102a04309c0365,0x513e4995c232a11228962a2b28e7b095b,0x13326e0ab780c5,0x120e6652b7d5bd,0x15d29078d2ecac65290c4d46ca4,0xafd597e4ec,0xdad67b8c7a4c5e289806a7dae022ed16599c1dd18105ac6a325890c465199b5ea330594c2e131232911d55bf250e64d74ea56259e6691737ad,0x2c782cf005cd6eca363832109daabbae0aa84626a58,0x5414a1150725a50aa332,0x4696b2aae126813169aa,0x559aae4568266106651f,67439788,68111532,68684965,68693157,69012650,69029036,69037228,69192866,69201060,69209252,69225641,69233833,69389477,69397669,69405861,69741738,69766316,69807277,69913762,69921956,69930148,69971113,69979305,70192298,70200485,70208677,70216869,70225061,70257836,70528162,70536356,70544548,70585513,70593705,70855855,71027879,71036071,71060650,71068842,71077034,71117995,71126187,71224492,71232684,71240876,71249068,71257260,71429293,71437485,71445677,71453869,71462061,71470253,71478447,71683240,71691432,71765154,71773346,71781538,71789730,71797922,71806114,71814306,71822498,71830690,71838884,71847076,71855268,71863460,71871652,71879844,72002729,72010921,72019113,72027305,72166568,72174760,72264871,72273063,72297635,72305827,72314019,72322211,72330403,72338595,72346787,72354982,72363174,72371374,72379566,72387759,72395951,72494248,72502440,72510632,72527015,72535206,72543406]
def reason1 : Array Nat := #[72674470,72682662,72690862,72748200,72789159,72887464,72961191,72969383,72977575,72985767,73329829,73485477,73567394,73583781,73682085,73690277,73698469,73706661,73755810,73919653,74132642,74247333,74378402,74435749,74443941,74452133,74460325,74517666,74689698,74722469,74902690,75066533,75074725,75082917,75213986,75582626,75705511,75738277,75746469,75754661,75762853,75771045,75877538,14739,76508327,76532901,76541093,76549285,76557477,76565669,76573861,76582053,76590245,76598437,76819618,77180071,77237415,77261986,77270178,77278370,77286562,77294754,77302946,77311138,77319330,77327522,77401255,77573287,77581479,77663399,77712551,78048428,78056621,78146724,78163107,78212271,78384300,78392493,78425251,78507180,78515373,78556324,78572707,78662819,78671020,78679212,78818477,78851235,78908589,78949539,78998691,79006892,79121581,79178915,79187116,79195309,79260836,79309987,79318188,79326380,79334573,79426512,79432872,79637676,79645869,79727780,79744163,79867048,79908012,79916205,79989924,80006307,80080040,80114640,80120995,80129196,80137388,80145580,80153772,80178349,80186541,80293028,80301220,80309412,80317604,80325807,80358568,80407724]
def reason2 : Array Nat := #[80415917,80456867,80483280,80489635,80497836,80563364,80571567,80637091,80645292,80710820,80719023,80743592,80810960,80817315,80825519,80850088,80915625,80932012,80940205,81030308,81046691,81161384,81187792,81194147,81202348,81210540,81218732,81226924,81243309,81317032,81333412,81341604,81349796,81357988,81382568,81390755,81398959,81431720,81441745,81448104,81497251,81505452,81513644,81521836,81538221,81546413,81554605,81562797,81570991,81652904,81693860,81702052,81710244,81718436,81734825,81743017,81751209,81767592,81775779,81783971,81792163,81800367,81833128,81851345,81882280,81957840,81964201,81972393,81980591,81988779,81996968,82005167,82029736,82062504,82138065,82146257,82168995,82177196,82185388,82193580,82201772,82218157,82226349,82234541,82242733,82250927,82316456,82341028,82349220,82357412,82365604,82381993,82390185,82398377,82406569,82414767,82431144,82439331,82447523,82455715,82463919,82504872,82514897,82580432,82586793,82594985,82603183,82611368,82619555,82627747,82635939,82644131,82652335,82676904,82686929,82709672,82777041,82785233,82799782,82824355,82832547,82840739,82848931,82857135,82881704,82930856,83006417,83012771]
def reason3 : Array Nat := #[83022801,83063760,83071952,83080144,83088336,83096528,83104720,0x9e85954ca8,83119274,83127466,83135658,83143850,83152042,83160233,83168425,83176617,83184809,83193001,83201193,83211217,83233963,83242155,83250347,83266723,83274915,83283107,83293137,83340454,83594405,83913892,84069548,84077732,84085932,84094116,84298920,84479144,84487332,84561061,84872356,84937900,84946093,84954276,84962467,84995244,85003437,85011620,85019817,85028003,85036204,85044388,85052585,85060771,85068963,85331112,85445800,85519528,85560488,85585064,85593252,85601449,85970084,85978281,86002860,86011053,86019236,86027427,86035628,86043821,86052004,86060195,86070224,86076579,86477990,86764718,86772904,86871208,86977711,86985896,87026860,87059624,87067812,87084201,87092392,87100591,87108776,87118801,87772324,87780521,88042665,88132772,88140964,88149155,88157347,88386726,88624296,88747183,88755368,88812719,88829096,88837284,88845481,88853679,88870056,88878243,88886447,88894632,88904657,89435305,89672873,89861289,90057894,90205352,90238127,90246312,90254500,90270889,90279080,90287279,90295464,90305489,90311848,90541228,90606756,90623145,90664102,90893481,91049124,91057321]
def reason4 : Array Nat := #[91262120,91270314,91278505,91286703,91294888,91303087,91311272,91321297,91493328,91499690,91507881,91524267,91573414,91622570,91812816,91819178,91827370,91843755,91925670,92146859,92318882,92327080,92359842,92392614,92531878,92566481,92646566,92777638,92810408,93072550,14740,93172689,93179046,93187246,93277350,93385681,93392038,93400238,0x1532aa0d4e896942a8cc4a2b99eae1d335b7999d4aa24f92b24311addeb9d7f4cc68cb76dae44b2ccd35c57a03fb6b856fdabed4c,0x1c51a4609c24b0,0x1bd7b5bf33ec68,0x16404f867c0eab,0x1a67b3e17294ce,0xcf969a18a4,0x33e8adf56f55b6aa69f3a514a3b3e6,0x1c52b9f3340e19,0x50528354d5300d05e5e6,0x1a6897208085c5,0x11993359c326c3ae2147124c77cc53668b34235f02336ddacb3ea6b133fd916150,0x6f60d6367fd7197695c55712b79328926,0x2a6655329a4a3b3e6,0x67d8114a6a27458259a3,0x583ad5dbd8ab694ed4d528e4f986e4030,0x2a27524bb7545651c,0xea31db35c7,0xbb5d36e98b4cd90d583b7b1279a5ca7da42f,0x49954d976bd336b7cbf5c53a62d373a8d19836f1dc0bf25d3945733d4d79f0a54a9ad6b69eb94e8a728f905d5331a32ddb6b825c67db5bf,0x35c8608a5c886642f,0x1c5453769b93f0551d36e9b4c5c,0x4fa6da249ad724fa07da18da3bc5b82d6,0x16f46a385c062525632869bd6b7,0x53169a555e31567ef8a261f12a094ce3c170a1390948511d7b841b5b4dc478cfd8764e43,0x16206a3f142ba5,0x2a27748a8aca393e6,0x299356eb5a953d3e7a7012ce7b49154751474a36031,0xae0b1533d8,0x14b6ea419c5b83,0x34e25060cb4a2a09d,0x9f86b959a0422dae5dd97b276bee11d604026b8a959ace44f662b2318073d7069a0d6d705cc,0xd359976954,0xa94d818c40a6b8ec1b202d6660536174ab37,0xa2e534cabea71ea407683b16c866945accc06afa951aae4b2258cf6923c8bb,0x36b5a71a2ef3384b119466691721f2,0x1615acce9c8c24614e2a89ee4f2,0x56f8c3f5cd5aeab9626c,0x252dcd337f9a78dd9,0x11c715e1de4b382688799de8193a7262a9a823846bc5ecdaacd0067193dc90e1ed,0xd39ad76d4608cb8367f77b3,0x2bb1237372d8f93e05d5ee153793fc32116e4a1464016c17b86085900c9ae000400295bfcfe9c28d4608cb83462ada66ce358d9c6cccc55121e9ce32a,0x12383b348d2160,0x7156807668353129c805,0x161b19069c8c2e61dae5ad7426c,0x51398ac6ffa3114237b5,0x81b471c17e,0x282941a66a315ae70cd3d735528d6a1d38691abf4e939f3518a14b339fedaf4682193,0x1cd337d7352dd1,0x1ae7a6a906a8294165738fdc023,0x1ae71fb15295cf4d3aa3e7fe5d077fb868706efe77e533ce7d9aa2852ccc11e0cd29c864c29f4e40cda52a9acd4127033fe7faa0450193dc83603a,0x27eb4bf359d0864916466a44e5a5e6,0x2e9248a36027ae59b3e4b70141eeaf,0x293f4ba53a928672d,0x49c34d97578e0d608d0427607040ec399,0x53675ca4c5a68d068d3cae80e0d60896d423ea4b52272d2f33c107094eb599cff68001d3,0x10a1b600f92333,0x27b8d47a5c8716918,0x11a132e0a0eea3295dece7fa3e5,0x34c753922c875802e,0x123cd366b7cba7,0x35c86088f85496a49,0x57ed4ec23c39d18216b423d26545b85e71d1bc2f526e9d45d5af9a2450d,0x57a9a94c53a2e85d09dc,0x9389d96e9f67fdee156e99d45bac9c74ea4c1f2ee1aba20d7,0x549885b4602c9c7cbb861d25b011856bf174bc39a983aa,0xdad69c75d245de6b08d57b916e8b60bcef0f5ea35bdaa8ba752b56ed1737ad,0xe2b89eeead,0x2ddb1a0e2a29bb6c1ae9cfc092b7ba0798d506a0038,0x1ae6bb8e7a4ea7290d3c1c78341bdf34f4fad9adbde361c7643af1990280a72f12bddd3bc926571a770f39c86e3071535e1a9ad1e,0x1c571321d318af,0x159e2d12f60d639f034659feb4d4ddcff022a504,0xa89dd233e666db551452516,0x2829663252105f7bf768cfaebaa4e1ae52e769a53e3,0x67b271b76832027c24f9,0x1b6137c190271b,0x36c26e6b204da237a3f1d759e322ec44290d9cb97b3a049c94b5d8b0,0x6d8a9485701ffcbc56c478b5f0554d3e666db552f80517,0xa3ac60c7e81de2a111d28ec30e0b7d3927df3f22392d8cdae6aa0bc4016d3651013de9a34f2a78a38ccf245933b10d8234121,0x6f869ce1a4ad1dac64e767fad12f849bb,0x5d9a4eb5a293856755d7,0x125ebadef8a975a0788d845a54229f83e8a723506c20d0ef887d93e866b9d36deaa7a6e1e816572,0x1cd893c6f90c4bcd808b04561980eb38ac724de76e3948735e5781a1949f1637c70df0621b62571a771189d6d7c6a08af857b4beab6399ecb0057f2ba06780e019c,0x1b653a24994e3e1dcab131675dca0ce2cb36940f9fb02a0a7e0f00548145e3eec4cd98390694ea1aedb0bd864e35b648d0ef88d0ccd906bed91a962b93c803ad7c903e35f5a174f8088d3df52a010,0x173cb4f6f7ae45cda94caf98d8b,0x93c6f90c4b758d3ee82071311615d01a43581040679e3e1982b8923079d6cb71e075b1695de6f8d069a3c050,0x1b6562ca99ae8926538f8772ac461ad3f898b5dbaee62d87640641b9b61ef895dacd73a6f166c99d4bd3f5c6540ba0795cb16b5e0a7cdf35a14cf2aefee21ae0d1e,0x39b725688919eaf20b658c2dc4fb89715b42e9f79b62d35371d684bcbe35040aa97ce,0xdb2b1655db7448ee54bf4190318dcdb0f8b9c59d02c0fe9e74efa7a736940f069bc943baf24280a7cd3c09e3791bc84e224941a5063b1716cb285075a9f37cd679ee28e276ce085837b531b88b66b5c29feceb,0x6842d4b3ef53d15e8527,0x2580038540ef9ec99278b8f2d82d84cdc84481f23541a80d35e4cf27791bc849298b8b65b8af3718ba]
def reason5 : Array Nat := #[0x5d4140b1a4a5e281e0d3,0x4af04b91c90a25e4af291a837c472a7f53f99fe1b1ecf1110bca1bcf9b32809c48e236ce06f62f03ace2bc5dea6352aceb,0x36ca7448ee54bf8b6dc5e2cf1658bdbe694ff374bbfa8088019e59b4aefee21ae14ff,0x1262db329f65541045f3a848f2b715d3ead9a349,0x73799bb75a389f712bb8b639552f9cf29197948735f5e5c58df1c31817d7915416d6eaefaf3541284d423a12b83da3c1c4,0x4984f29a8462d6bc17d17963cb5bd36cec5e53f6a0ad0a20194e6bbcd17280842ebc3b8c,0x2c9c715955285c8caa6e324d9324f1cdc92eeda5422,0x5a7edc73ea8bb9b7c088,0xee3d1bd5e9af427d54337d27986e38411b8d74e0dce86052109fa2b90a0d536a5ba6ea158bda01d74da155e7,0xee25c574fbaf51ad4d3e125,0x14f027d771c9e6dc7a39b71ae0450cdf4865af326e0abd4664521c58d0c9e638bf2113c8aa158bdaf5d0a1be2d1e,0x1719d7837217d1799bcbf17ef2271e57b6a1b41caf63082a197d3,0x17963cb5bd36cec5e62eebc3b8c,0x4a420a67948cb4d4c43b6f3df4027e13c0ea38adc014f3260b4389724a3144d3da822447,0x1d4bd7819377d179a9309e5253fcdd2ef5e6c3b270d33c5e5cf34b6a0bf85f6f2a6f4d3f73665013895b381bd8bc0ea38aebd8d17085e2df718ceb,0x14283cc1aa6d4b,0x1a7aea6d77f5ee17cb6c9e719bd,0xdf553eaa19b69a3786e750ea6e57a5c877d2,0x859ca423c101a3ceaa14e35dc70948411b8d71e62d353941a,0x2aa9558aac0a420b9c613811e76f3979bd42a86bb9228511d9c576d7c60ee46dab50f,0xab355bcc4f568948c78f8c234c92593b29d69fe3cbea14e04a1b57cdc7850a23b62d29dd9b92470a36bcd8bf6f8b3308457d3,0xbcede70ce4751df6184ec26a7e3cf1e7b6d9b6c57b6daf9be6c2342b723b93,0x14c62766bdc2f96d92644cad42e4653399e719bd,0x153c9c9f53c84618eb706db43041818066a14e10679d040e539bf4655370652e4c721b33114e8a8414a0acb72553,0x2a1250cd439430330,0x559aae2568a650a460357a0d4293ad7d9,0x2c4f4eb2b9a8682f972dab7aa2852305c9472874ce40afb37286d7dba09bd0a7f8f4079fea7dd63b94394bcfaa157dadc95b5c9198c1685e6fe9f19c0a0bd431999b93,0xe70edb6d3c5b9838c034d346e90e0af754f32da313d5d09d94eb670a86c4536f8b479998a19,0x157415c718aaa39ff9484a239c466bbd131898c31bcaec69eba9ba13542a85ce6472be2f472f5f56735f7073d4fb59adb06ba75f4280b8ab381417d505b727fa450,0x1a8c27667f805bb6e963c028071a8193df7257deb60e716f755dfa88b7c599842201c00407057d3,0x2dc17a250986656dea1e8de5caecd9bee0e5c4b79b05bbe70c3a00e302100fef98f467a293df1879c6afab39966bb95b6db8f1c217dfce2d7b0a02e2ace053de835506,0x6dbd9c466c91498b84efa6fb28718e9a15bc3d1ea3543bce394c6f98f467a2e30f38cce60d8869c34db95dcbd3befbfb96126631b722350a11d095be94ff,0xb115dc6571245e31588e16929184e075c3a305080c465af489ff9b6de8b8c3700069f72b50a71e5f7f38b440a06db859997d3,0xa7327f8f2fa8f5f873796d0256bad087a289ce46a7a9f751d5dfee64a8220829fbca4a142bb715b42e9f4501af357dabb3b986b834d2db96e2,0x2c3c0873cb29fc4a770254145139c9c5dd78682f51f707b47865e32d,0x1a0334f735ad874a01487396cd7ce528a687ce106a39f769e94f3,0x1622313dd644616e3e6c5e96c4e262d3ee8209e84efa7a82a610e05fbcb2a3b520795d7a4692e0f144e7251596e5196bd31e958c9715ee28a0210b076ea631916e36b834c69ff6e2,0x1a8412ec3781c1af05f45e9b5ed6855b9aa3f6dc,0x2e7969ad03c03e01d,0x57bb7e361bb9fe885406,0x4bcb6e8ce620d9a7a1017a86a89874008,0x1d5390f6fcd7e1cde66edd699c8d53632f54a4431b26a93544ec4b7526bf194f4ea8e67375460087a4bcdda175f8dcd5f68a0210aafbee629fe002,0xb125d784ad32e63349deca0b75d37efce98b4d4b00abf35204b50a208759c6c6632845a2f52d545495a16200a92546ea3edb40455b8e9fe002,0x2eb2627aff08c2bf4a919ddca820a8af4b71f3634361629315c1e4a76726726dca32d7a9ea91d89439b7550e135e7b9c653d38664f4cce6888f550f377086e6efb45010855442a3f4ff,0x251647db8707394dea1d537285542ca1133909de4a7,0x1261b83c65e516a9431709455fa7aa8aaaa354dfb76082ea4097547aa3f4974ca17aa0e99ea60497a4d3bd9e4360b6b5400a99417a8fe73aa4e002,0x39c2d538e5072457825e0aedc577e11a066dda174fbaf512b5d68bfc280d799d634286f3db36db94415dfee64a837ce,0x1082b8f8994f2b2610fb9e537cba07bd5ebcb4fda82b42c79cce35996e29a2e501076842abcdaa9a12b5c1a634ff,0x1d538e52fcd7e11a066dd5d6eb4a130e5c7255f5d4f3003197aa51b26a93544ec4b7526bf194f587ab379ebcb9cd1e7338d665aa30043d26db2d0bafc6e68215510d5053fefb472c,0x5e4e8fcd558d0dbce43a62e104055551ad553898738ca0277d7edeb20497a4d4959e4360b6b5f92a0054c69650aaddb527,0xbaf095b9d0dcedf9f7397e97ad262d352c02afc9506a455fb1689405eb2f56d54342f735aac,0xb8f09dec5c1c8b83875e5161979aa424e1357add41287faaa7078e5abf6393afa92e82c84721463d65eacf4970853eafc9aac,0x5e701a70e0bcd2fb15edaf8574da1410e077d3eaa557d3,0xbce5e67a9fa1c3d7492c0f3b77db63192e2bb6b9a6718352bb70dbbb1917d7,0x5e7faad7af633edaf8c1a925b85999b93,0x14932ac1552ab1290e309c0952d1aead0efd4f3b7afacf169ef3379ed42a86b8cfb6a142898e476715d436dbedeacdf674781f41ac6450ddbe950f,0x179d86b4364f34bec094c21d5e07b03d7de7b8cfa7ee3271699be681b4281decf2e07d06b1917d7,0x5359aaedcfd4502d2945ce90540142034018bd06a149d6becd3f894f7e0b6fe6e127c9536795b5999b6ee,0x6f90c4f56f545124d9d2a1d04f835cce767213c6826c3a4eb2485262ae6a1a5fa9ec53fc7a06a7dd63b94394bd85288f5fa85633e83848ca88e751a1693e4a9e6ff3a3c0fb6ad0ddbe950f,0x5e95ba01b253ec41053f794952aa0a539aef0382bed41518806ee9ecdb4a1bb5c33ab6e2,0x2f4f0831ecebf05b9,0x53169a760057f533c446a8d548ea5253f,0x73988364d7979535498b4cf111a9d2f29aeed03decce2d3d9d7e0a73447,0x5ea00d56722c633ae1acdd0dbc59e6008,0x2c4fa8e9a86a09aafa1b27314299c8bf5d0f46f2867bed910c4b74137b457f89ef52c7b25bcabecd70b78802000ef6365093be9bc488af7d77abff5d9dcc34d2a1f6e2,0x586ee3f58e6e89ed29cad53675f742f64afb35c0010f63155d37b3a8d0bd5857febb39ce69a543e9fd6e2,0x1a21bad03379d9a13110ded5ba27b49a1d063ab119654b1ec99d87b1d375a175e7,0x7376ebca1357e89deca0dce910a9bf441bf3e76aa4096a14410e8d4d8cc7b5e762de7525b5bd7ddb6808a1870bee822002,0x4fbb6011983a2716db8baeedf629fb7c9685503ca7fba3,0x6de8f4c7388cb5c083642a5334494e410,0xd47898ae0f197bd31d6551d252ee6754bba01b26e91c784a3afd3dba826f6da82b638a734ee71835c08356dc,0xdb294e434c4976e973b94f20506e2c6b56e04d3dbd33b75fdd57548ea5253f29cdbceded9d4a7a5fb9a66004,0x27ddb008cc1d134f4,0x6bc75dd3edb841b0f4dc1d9390e81e0a8,0xd0d2fd4f70574088edee5417b957f774daadc695bcb1a96f3a6edfb9a68002,0x23b57a63b8ca2d43a6725fa894f4137b9d0fe7fe5d041620a506b5297b9580b74b6f2c6a3d8edde4e5a6f54bea5c2b1a1554873aa002,0x15edafe1eaa2c82778e6e9bebddb7654812ea8f547e96149744957ba0e99ed80796bee351ec74eeafbe73b3aa002,0x9316f90c4fa09b0e9d64e0f50e371d7f8a1ba858cdedca51605054a09475fa70ebdd68825417b96e9b74a539b79dbdabbd422,0x232f707ea38a2d6ec25d3ddaa517ef25157e9eea3a67b653bebbf506,0xdb2cae55030e0dfc04115e7,0x159754794324536e0cff46645112283c89c214dc5b9a4b6bf943d055a3c2fb8364a7d8d757634f5,0xd4659b251119c54c142e8f0c63a67c3a008f,0x1a8f27588aa453a185b796e6b6c496a4aabf8cd9162df706c99b05bbbdeadcef79751cff4336f22762546a88943bce38708a679a947723c8b4c01c69a3748704f1227beacaa078d56a206b87147d6b7c6e5eded7dfdcb342f18d531a6e37c98416f0b77511684b527,0xdb7b388cd922931709df4dfc63a6d5ef751ace3df30704f12d59069e9db6f8dcbb842807b96c63151a9f0df2a0bdbc374f527,0x5e537c41e73379ef1505a7a62d6bcec3c,0x71a0f7dcef5be4fbd4f4a6e0f3a82b4146a5b47aa64cde,0x5b163ce293d40c078db2a6e3915c875e3,0x1ae029e46700a01995b799b28f0c63a69c82c938b7a088dea151a105d10a80d8d87bfbdfabfc4f7a963df73bc5390045be5943ab3aef57ff553422,0x2b329fea3f0a64527,0x589e9ccaff3d5e86c3926f38d0df02a14c626acaa0951da215beb741aab35315e2fd6364a98b34199c379433df6c88641012dd04df016f2cec14e4010007b7cd37770f527,0x2b8f2ecbd5d5ccd8ba6e2e35d699d9d57d488886364,0x2c374e56a99c7eb1ccebee85efb4fe155be0f3a1b9c2b8b501a6fba4bf4be0b3bc008b7cd379b1cd0ba0254babffa95,0x2f271a1b79c874c5ca1feaa91f9aab7130e719404ef207d7ecd4c585a9892e88304047c214e400ef7ca92d77afd1527,0xbaf09599d0dcedf9f7397e97c2d104a83522afde768d4d53125d1061f08f7cb7c5adefd1527,0x37f1d5a3db95d0f4c715d0ea9b8ce41c6a1a094e25b,0x150c53c5e2633028b5b26bb59ae700677c39cbefd572678692b26a99a3c4746341a8c262d34e2231115bdea52f72afeee9b55af6da7f3e1de4f6f22b8922079c010c62be19eef6ef277902756653967994f43fd4faaffcfd9c874286b83559a3ed1e,0xb83df06397,0xa871d64dc7a08542ceee337198145b750f6dd5abe24febba4a945b231b2e1d7c43c9f170382193545df0cf77b7b3639a177ee,0xd4a09df7ef1c8b838a2d6ec1d30cbdf0ce0f1cb57d5eef4efa6e636abcd506,0x17bc5781e24df2b60b6119983507c53e2f18af86b7c6adaa55502,0x159754787fee25cf154116e64015b66370bea5f3a8ca85d428a127430f0f3c25eebfa110f1b6deacf01a9a9e6e1e162dfcd9cf7eb66db366fb6c33,0x39e45a824c1b386321718015f183822b9540c1cdab7628d7248f3508cf18706fe1ba3,0x1bf1af756305732b88e0965d3fd2d56adec0693049557275715fddca1e4c5a6f8eb7e23c2df65a6171d4d4006f8ccf2dfb99ccc3a,0x24124328ba12704f7761a9fafeab7761bba8aa35438a1de79d65d3fd0e1964c382591a8ce7999b6d471dc2135094e4e6bc17bb3c4f8fc6ee7973c17f043121a4af15d870f33999cac3a,0x12d9aebd758eb877203eedfbab916e3e318a2479a84678da15ba3,0x3aba16e214daa7604a993e433d0f8dc705fdf1bf5e7,0x175954788c37e623ab73db8f8cb16d0b60bd05732b954115d0ae6a13110f1b6deabdd53cefe6c33,0x149391ddd8092149abac85b85e86a730218134100f615c9a80e3c,0x75753f71f8ba805b88536a9ea59f299e87c9b62da9cd4069b9fdadeae3c2065bfdf25534001be32fef8df6c757e2bcf422,0x242271297a2fe93f61ff5125bd54f368f30e49de463,0x1239b73c5b45e86a738f187240bb7fbe5a9b9422,0x73c55047128ff8510ca0bfa13bc8c6396a6fd7d4974f95c706aef5616d1,0xaf6d7fabdd2b99254ae2d4071e3e62a70f97a820e5a9bf5f51689404974f957c633cebbf506,0x4bd1504bfa110d1de464,0x35fd600548d6306993109692f8edb1699d8185f2f991875c01f195036edb6cb70ece6,0x7574d53a993e6f56af9aaf7b4cdf3246d0ad3739b8f6fc47854d05b82d916c3e319433f4a9bd3eabff502,0x6842d53429e37d5e85e8,0x6886eb4310e76684d9ea,0x1d5d4fdf56a444221be7b744f9cb8091cdb9f7ef22fb71c5b82da16c3e76f8edb1699be6689b6fed5db42d9e58ba,0x154b4ffcc2ec53a8f2ff29b74da61c8fa47d0e0e1f5afd2882ae85730820c4261c2d25fec74d539a130fc061c0d8b8023c71c1503a7837aa88f6e6d500b16fe77eb66757cc820c33,0x37f1761aba33b75fda1c548cc462083109872ff63a37cf8b79f19503a6eb801bb77ee,0x39ecbffe7731cb9eba790c0d4314f1dd492af5799db61bdc0aa35441105988eff7539c6ed0e6ded607c71d7aaf8d410,0x1bf1af754f25fb2cc0ec9575708b83a995510925cf3288ea17baa0490b85f444a57d0bac85a8c3cbecdc09b281266a36af4991ab8bfbe38f36d5dfbe350a2e0d410,0xa4c1574c51b04132b1cd4fdcf6d82538c7413230b84c423b23003e8ec08ce47d0d4e1f400d31e737d824cd46d5eb8adbd58ba,0x54e03f4a8d53cadee20b,0x27d83e81f5dafb8e57d28ea8606f9fcee12ad8b38ddb03d0fc4175e753953cadee1ac,0x6c16c775280fd30016f23ebdffec02303744a9c298f4193013e9b753abc61bdc0ac143fa6ccd0e5943ab36dae38ebd55ff758eaa6845410,0x39eeaf4b0014f380155d5c22e0ea655442494c0ea23a85eea81242e17d38b50940fa4252be85d657d9b81365357a4c8d5c5fdf1c79b6aefbac6a05410]
def reason6 : Array Nat := #[0x6c179eb532a9fcc0b60ab00b1ddc5b6b75286002c18e4371feead990693,0x28a7459d82ac02a824551eccd2950567757b14a03eedd5a9954e03f4,0x59364ca744ea5c6067d83e81f5dafcc3c34a01ef1cafaa76230bd864e353d7b43da1ac372573ea6c038031143ea0765802cf7eaf2a70fa0b0553e5b6ad0bd4e57ddaacd1e,0x1c022ae8c323b230002f82a75e916b0245f3e930a9b5c1d8a3608bec678ebd98d1,0x6872e76a1c503cf725b17d60b85f56fa8b023391f4370218954dafef5e7,0x26271f40a219402de47893bc94d8da7d6b83874cf9fc706aef5616d1,0x1a74e7ae98ea50a0c9809f4b5fd71697ee88f410,0x22a01523ea9f52a50c0188a1f5f4fe1f80ea9f3d800c73e7bf1b2faebfdd4e71bae2ca7cd81ed6fbac,0x1759547881d7e6262b7a05c0fb0c659808c01abf50da865424e866c38f0d0c760d2fd8ebc638e3c2066afac15805a7738c2fe6c33,0x525c4c8760248526aeb260430268201ec,0x27b97d657827ee3c4749ea37006fb2cf43ec6a74fb0431e39f57d60ab7b36d6bf14fa,0x11f6d839892ebc772989f3d5a8e53760198059eeb761404974fb32ffd4a1a978d9bf7902f57c3a6b0553bebc5aac,0x6dbc3385106eb46c6e7166ca3c08ccc3fc0424df00eb5fb85d4ec384533b7d54c59a18d87bfe699bec3ce793a3b91e452bc6ab52ca5a1ae1ef9f7af9b5eb6845095be9420,0x2c7bbdc09649ec2c97da30d09e2c33,0x2bae3505412e1baaf,0x3bad2213edea31c102de540efbd9f0685511c6321323535761a78ce6,0xa4b088ac3fb7a7040a80539427b7aa8814fa68ea1290a036d,0x2c3171a584585ec3edd7d0f2c215ec,0x179c57c2ba6d70,0x34d07949115ceb40f7dcd7d9f76fba6a992999c8fb81a4bedf3e0d3c7daeec2be9bac,0x6c0d70c1b1b9c562cabc27709356b0936c75d83f394127a81d112a7744e0b40500a4451ca1d0d0afbcdd209ee78026e136bf866bea634f31d5db91bce3a606e0356d9adf469e34799ccce5,0x2bd9b07b4294360a229cd3ba8a2540,0x38ec61f5ba94ee9f6cf8d0b9186a1b3913332c22c4f38f0d41f7cf72b013d06a16fbaa29d0e28a4c557da38b06e750ed600cf82c74286e70ceae0c330,0x149b92a587f444c75d1382d0522a78636335ad8728e6729f7ea2b5155809f758ed6723ef5f78fb5b07b842bd6d1d,0x130e2ba17b360fafa0f39c874515a8d4ecc625b2,0xe79d24e78628691e287953c627eec5c58d0a1e7168c4155e7,0x17e0a50b56ec54572aba88ccc3f4d2e7d02ee47ab87bf098abbb2d5cd4d5f8160fcf2e7cda1430e313d761a3ace6,0x5356eb962ae7d08f4fb4a2896298a970f,0x5dc8e3128691e287953ca9a37aabd6c4f,0xb9d281e04e7e205dc8f4c3eb755845f8ada2c061f69aa603b6a20c6ea64fc3dd954d2a6afc0a1e5842c0f5eb,0x2a20c773f0375a3c27432194822c3f50f60216bf70ba9d8708b25519cf3336da8e3b8426a129c9c86343121a4af0d336d89089f3b8d56a997b835c430429e37da175eb6845095c3d420,0x171a5845f8afc46d11f5cfa67d03ed354df7004ea1239d8636de81708b81f8cfbadd954d5f8f8db7e038b2c0f5eb,0x1b860fbdd2e26ca8c7040c455031d1b800c383ce6fb342a88e0d8313d761a8cce6,0x39ec6dad3710d6e43bff8ee143c30350c5c147e4a16,0x2a29a1f351ccd0baeb86981543f9f57e53eeb752c549fb92a49504a6bfe3f271defc071eb0fec1ee10685eb01a3b444,0x1cf65ffec02303744e3947dca50285b8d28338f07e5beeb1c84a6bfe3f271defc07166017539bac,0x150d97eddccbd9a28d138b6494230c5c1ea16fba62a63b51e380d7e663bf572fc0b07b7ab581444,0x589fbb15500ecb1e0fcdaf4e03ae0fbaa7dd63b51e380d7e663bea68fc0a27d849a155e7,0x5ce940f0273f102ef8d6a2911e9f6941c17fb6d6bd970f,0x16a9bf1752cfc2dd8bf3e7ee4442210c3df6eda24778b9c5b82d6793b611a9c61c6a423b91e6864b068c45c78df37e76ec2c0f5f4,0xd144c034317442f673eaa16,0x6862a50b09e3c1862c2f61f8fc9fa23aa7cf67bdf92f9d2fdbf41e4ed4e6a460031cefcedd86015a17440a7d343a829420,0xd341e5244573a8d25fa4fb734cb539a90441a26a3cdc798f1b0957d375740f,0x7014fcfa9f3f16c282dc7dcbf4daa6ddb1a48d01fa53f72221109f6e6996a751351e77e96f9e3c6c255f4,0xbdc9f7d602be90b59fa9ac17e76ad867c163a143738675706,0xaeb8a81522b86a4cebf83637dd3f54fe853916b3f52debac1c78b7a9b1d5f4,0x5d18d473eed3d2832516,0x575c601af4dc3543750b,0x57ba602d5faf6d7f99f57430f09f744c97ec54e9fae8632fd80b5facfd2c73e3c700b5f4,0x15ba6b0d8a343b5a854ef3ed44a73f63cabf6360a988fd4a5a1bd25d115083161571e1149c4ad481e73c9e9b9ac2,0x1cf8b1513dcc51c79389c680ddbb6812b1d758f5b6e9a844146a0a82603ca18442a6f90f087436a09963d092b8f3cf8342ebbd5f76f3db35a78d1e,0x77665412a06043583616262383f01e4a4251380094c9ff1978cb5fb6fdaa911432bf753120c63cd3fca00a8737aa9ddac2,0x5888c5156feb0d89a4f071e122dc34aba1d90ebdfae48da8b94468aae93c7b0f090c79f71e31471fb941273f57ef3a2360a9885948e4418b0ab8429b9ac2,0xeeccd40623a82353ab78d4871e67aac2c4746e7e03c8c045f6e3e02c8858db16d54fdfba50ca6fe3cf3718ba,0x2c515ba54e1f2f8f271e0ff9c4ad4e5a828b0844f9da1dd4ecb26592a2aba4c784308cf09120bdcfde2005125fbb4df51328fc37b8ccb0aeadabef706,0x370862a2ad58a36161f4383abf2623105188ab797fb1d33f7dfbdac31f55c011e33f61fe5125fbb503a78339199c4f0253103f1b56156f554bea5d6d1,0x2de81701894958eba2623135889bb330118048b25fba94352f1b380f206902edfefe07efeafc7859e17ef3f74a194df23963cdc20d0ba95d46ea3f706,94556129,95178721,95186913,95195105,94367713,94375905,94859233,94941153,94998497,95064033,95154145,94695394,94703586,0x8a61fc6fe2,0x8a65fc8fe2,95080423,97046504,97120233,93974506,93982698,97300458,94064619,94072811,97538027,94154732,94162924,94736365,0xb8d9ff8ff1,83832818,84774899,93999092,85897206,94089207,88092665,94179322,96817148,0x163e63ddfc95c659c3599768bab5df2dd16e6b6fc08e7e142ea15,0x3ac81e7aea3029006c09eb1dce14e8a2d539837affbb885040337bb5c6e14d3768fead636b17024cf3,0x2bc0b0d2ddd433815,0x37b24cfadde9a83615d40e0f5904f9c0a40231f1456,0xb88079ebd2cfcd176c3893aaa1e059d92ca1a98285f00eb5f,0xd71537d8175a7acf1698503802aed09ce2c5b0f3a933e6fecb0ed17b022cf35bbcff73f1815,0x16342d5a0139fa51013ad43aa12805c01e014f81ddb39c2c3ec63632daf439a1cc0de86e0378ffbb88ba931f41a0d4dd0eb3e6fecb0bd0eea773fdcfb6ed28c1acad64e049a318f9,0x1a30aea0707ac8bdc2d4c708eb553c5886a8b00c8056ed9cd0c63632daf43981bd0dc06f1ff7711c7d068033761819cd85ea76533dda3fa9fcdacad64e049a318f9,0xaefae26183c0c3749acc6e869e139ed999fc104314caa99fb14e1c371f90037ffbff6e24ff0c7dd189c56cf2,0x4688de3a66acea7fa6b5dc8605142e4498070db9bd38fc7ffd51ae21acba8cd85e8c5819,0x5e3a344806a732a2abea5ed2f8d8930050dab59989ec005fe2fe6883714a320640d5d712c7dbf859ec223,0x484cdd90f7b598538ffd5dc3f91756bbe,0x5bb21e66809099770bab5e293a44049c5a8aee42022ff1b0ebf91c56a13,0x73849ccc0d13a55d33f01041a7cd33012808403ea90a14a31dc431f6fe6d662866a1d447,0xdf5202269957440419386b558aac49674ae5578575dbc74cdc0a404e01f548aa35c43597519ddbeb33024cf3,0x102d5f553e39fb,0x6fc6b18b018d15bc75466343acdfe2bdd3509a6484ceb5a081795922c8d6483fb6a06fecce63935fd0fe19f5b75699ae2b69e33cc9f24f7,0x205abeaa7aea8e9c5,0x1358b12dd62b4d600548d63171434ca84e02eb3c5a2d80c40c20250ca85d42943d80b40558a2c4f2818b42028d3cc7e4015fff463b0c6ee2a1ccf3,0x39fc1b737a578c6e85df5c4c3078186e93599a784e7b66155022b9fb14e1c371f90037ffbff4aaa2cf15b5c49fe0fedc7dd18b036a17,0x18091ba1ff99bd,0x58f98f77f22d130315c65d335997f2cf659e2d2d7fabfc,0x163bb78f0357107f35b0a7d2aee,0x180dd19a039523b8a28160346ae80cd522007712b0c5159c5b50e,0x60238e637467f33fa6b558aac4967581c6f181746f4dcca668ced44981480e923b59b003b895c42c31519ddbeb33024c52,0xc05d7d16227f2af173fcfe4,0x538a204274b4043ccdd9c0b942b1fd01f7f8d875c56a13,0x5e3aa1780ad19dfc2a151a227253741b9b1188599ecc00c0be6e977e223,0x3016274aba5fd8aec,0xaf6e0434668112f76e2849f34f1a66040503168407892160e80c6b3440028a802d51aa9212ea2c6ee1fc3447,0x1274c059440a1d509408e03cc4480c4037597617,0x703a9f064295568d146159d0d11bc621d3501099baaa6f3555335d6a349752d0427fa6c735a35bec435458125522009546b0c6b38673457b0ed189c5633270807cda30cf2,0x2dd5aa510997acfe3,0x29c20f4341884cbe25ed2fb09dc20ed0067fe04d817698b28484a6995742f6604aae580e374a8a26f2aa467c459e2b6b893fc6c31bb87f2bf87592cf3,0x955703a9eb5f4409f4026f0812d522c3ae2c]
def reason7 : Array Nat := #[0x2c6b5cd53489ccbe421437683f781e7f6bf99bb33e4c7f2f89fcb624,0x26f2b08dc557a24f927c54c14270285ed40a604f81e812908f59afeda81bfb376f81f,0x1633b78ec4b81a5774fc17b34513501a6605581e812c036a8cfedb0c518b03ecf3,0x2c776fd4f5070abf9,0x2dfa63bd82c70cbfb,0x16fd53347a2eb5,0x5bf56131c2af5ca1b02e816b5aab9e99f55c2f02e2d02c547eed9accd6549d24db00e52d0debfec6bf7117f53f847a0f27716e06dbed8f9,0xa62ddb49b16b52e9b342d66156afe55cf7f15d45c428c42d2,0x14d8d88c42cbc5dcfaf02e278f7573dfc458a2c3,0x15715351329bb95d413e574b031bddbfbdfcd543,0x1a71aaf8768eb52712ea370754581940c1fcd543,0x2aecd01af5daca26b27e32857a59f9c0f2f312758eb819b9b06a382169e40bc7623b07ebba51ce04876fb2a3da8d441c7d63db59e8faa3568082a85220a99484a39820288c0ae0021657fc0d7ee22feda2c6b38640d897f5d3c28c1462a92e07dc20cf3,0x68beac1819d1b1d8f46b5d40c79c2ad88a668ed1d6a4f7,0x231e70ab622a943b45eb2f489f8ca1cfc93804d8c92c75c0d6a3103473634f205eaa3b13bf5dd28487a8bd1071f58f6d67a3ea8d5a020aa14882a652128e6080a2302b8008595ff17117f6d16359c3206c4bfae9e0feab8bd49703f4f9,0x600d813d63e4031b853429902531ff43d,0x1b613891902783,0x2535c11a775902b65c115b09cf990181c66d4f1e5d6299074e99a4f781bb5a054346f7385159cce790167b4bed7b718,0x57809bea8a941606d713c08e7e358f8f75bbe70c3aa53204a01040bd8ffc0ae31058a2c3,0x2632c11ba018d19e45aad8a09f2e8faa71e44128532112874e99b03a81cd1bdce0451733e40b048febd685af6e3002c,0x5730b8c5cf1173776b6db623a79673ad27753b35d41ad1a002596aa25302976097775456,0x4ffc5db81c28f68ea7fa403255b40879a,0xa8f3152a2651ed8b207bad51af51df5a8e6a19da8928d626e766b9c340b3e3,0x13c4eef1ad199f,0xe81a8f294e3cd40fc6c254968e14c039162f766e09a9a8e3a64b325193c4e1b8dc0fa008a1250d1e1c7a362e7fad1e1c842bf7696b5b20771a756b9a1a9f3e3,0x3a044a62dc5ad14e158255509c2ecda3b0d797e347aaa9500039019a29814b68e704081e5506c5d4777f335427c62cf,0x1d0411777763555cf58c1346b7941a4fe0f305e66362ce75a55427753a975a39053889534a6003fddd31a340fad7,0x8d4d3ee4f581fae8dfe2eb04030281471bbc6364f8d3c09e2aaa9e68bba5360ed8b003b01d2,0x151328f5cd4a3cc548cf0290b06b16410dad7ad8d6ad559cd1a05c130af8580c68710b7027c6526,0x5906b76cefa7dd3c09e629ae08d37db8f46e8d4ca740a0,0x6086bc09efc1146eceb051c6ef27c679a,0xd8b54622bc3c8823ca5c197,0x1c13ad4990703f51b1ac946362d,0x1272bc15fcd542,0xc1268ec1c880235ef200d79c832de6aa4a382986824a4c004,0x6aa45304a75ed1aceb79bdbd89b20284722c3232ab0d1113389df41504a41a5ae2090cf91602f027bf04782331dee38eafb0d10908470441e8d8b84c8ffc734640b20746d75833bd8cf3e3,0x1d0587d537aa36103a8d4396a2f,0x2b726b52cad1d96317f5a6769c1a0c,0x12764131a06ba37f8d8b5662c6c,0xd72aba0423582211f5257b24d1ade50696b88270ce609b62a75055627d86556344f7f5a34000e414c038a19729760968e704b6e0410b3f44eb167410699b55627b8d6dd5b71d81deef6c5cff1c816b66ab2d2f,0xae616b9ad2aad2596aa252f01fd5428acb83,0x3bbe4fc3216e3cb75a056b686a6eb0757e836aab828,0x6e38eaf642ad4eab4423b1614bd29d0517384141ace93e4a3aa28f1190605028e0f1d62eb8fe4214f162151b51d7206e68c83d8c9aa0d14,0x1b8e3f9ae36b046b3b2156a6a784b32e6d6bd9076a86425a29621,0xad79aceb044a624f92b246b489a3b2c62339829bb2ac54ea0a3c6b6eaa21c7297e0968e705282855586b7a0fa66b5bec64d14a63551609fbbdb176efe8ef559,0xba7b201400296d542b8f629,0x27e1aa1b9f0fbe7f071258ccf205d8,0x17118f3eab9adc,0x1a254158a681d90c9d1fe0ae45182ad1bf5bafe116a34c6b88526,0xadbb4201b6b1a3aa576d90a49a248525645bddd93f1de7401c82953ac26b5d6b2ba79d3217faa593e1d92ead7504f8eaa5adb29814bc327825aa86b79b87ad7,0x15a014cc1298ff59ead7d42f43d,0x1aaf3891906784,0x777c9fc641ad9b04555e73e64060b79b53c8175ca661d7de0416a0b3058763557cf1cd3182a51bf0496bdb1aeefe8dad4f,0xe836aaa5dc82db9c29d052db91359c80a29e,0x3bc14ab642eab8e709f1d3a305252d,0x742252f4a725329ac36540e206904ee9a6b3d8b20bd05daa0b6288b63cf0a355727c64f8,0x2a36a3ab5b4f10c81,0xe8189c6ece4a72dd60c171cae531c58eba120e7eef9d024237110ce5b92dc52a4346ca5e1c70e358e299b05f76a555aab705c6e041660b0d3182a51be00962e7faeeff784d4f,0xef05fcc94e5b02016c725e1,0xe4356ec7ff2f1e843219062aa5d0049f0a20c126b82ac2539a433a635bed31b09a84942ab5d,0x4672913235e0aac75562,0x158c1c9eac9606d060ce6c74d6c646322a0c8feb7f1d3515fb90e1fc3a61aceb00,0x1d04ad8100b6392f0b5be8eb562,0x3a13ab2adc459f3e8a2faddd6ea1d2,0x6acb3e8d09d17d6937c22f21788ffe7fa40294bb413067517d8b4f79066112d3349eee9d19c84bb04956129cd21a0cb06376451d9d514787533a92c540e27503599acae9eb1ee0aec7940b29514a4a5052729300e410b061dded52ee4d725,0x1177a0320040661beba1dcabbc373b5c9c89813a,0x293f73ea50e99089aab3a2185de55c834c0128bad73c87deac93214a22d83386aaea96f44f618ae709,0x151f0de901763fb9520275c3729,0x2d73c87e0b2990898,0xef153c09ecde20814853a1562c2eeb2143560676b89cfba1421b25d12db3ed835b59c85621c83564428bb4566e7b5c5a7cd32387032411a0c8,0x355e6f3320ce06436099d8fce205bf,0xef153c09ecde20814853a1562c2eeb2143560676b8b428ffb73ed176ad0d7169f25d12da0c9,0x2c832dbd235013ae1aaf3798e0772dd71c1bc89506e6b390ac53c227836e4427a4dd46e99145ba26e0c17babc9dc4e01253f9aa946e727b096a8db636764dcb2918eadc1734d9a633e3,0x140f0bb20d947173ed17503482473c0df5ce8090,0x1176221a81280ab9441c60094716c1a47305813a,0xe8592c55685a70d31cec974,0x45d8884a04a02ac7c121,0x15fb41ce9d9636,0xbb892e6d121a0abb20eb3ed83a2f3f33aaf857bdcb8899072ab5523dd93a03b2134c706147a5ebd23b42e121,0xbb892e6d121a0abb20eb56a22624427ac97e,0x75ca5b7c18e44d109409d71c1dd79ed6722b0a7851f0761a255acd60ed41ba5244932ec9d01af5e7cadc0c8936ec90edbac186b9342e12109041c28cf471b97b4f1a333e3,0x1d0aabeae5c0cfd7139f49c1add7f310a4430dd9645d90da7c426,0x1c575912e6069c,0x1b96953e91307949ed71ec86d3e21360be0f4eafae224892464e03df1cb20f1036c8a5cbda793e3,0xeb99b9a33b5431f8c5e2a80,0x15110de918ca87c04230514e8a82aae077400a6583e6f19be07df3f4b7997d96222133765acab9a22890d82346bc5cb5aeb05cd2527e53458d64e5d7430eee626eb28313905686ea34c9684a7219383d8331a7870c439eb9dffefeec815195fcb46d,0x7212d6d38432057fcbdb5ef96f46366ac8025192e3956bb2360cebaede421b1a9dff6d6b6809eb9fe2b3e59eba9ae4c3396e4d2228c5915a66b4c5a52349,0x291c6c1c1c6ab948fc166ba59c78af,0x121b240322ce6e,0x20664060bb110b64732916d691307f1beba1eadb0721ba3abc269ae9c57ebaa00573224c8635bd3bc7c8a51c68bb48f6e7b38c11a349,0x25afb0e39f0fd78341762172c8b8ad29cd5b28e2436d7325d12d208ab99502d2fc961,0xd144d41464d75af668ccaf0,0xb1fb430703ab4bfec9f0a20178b95b5c07ce,0x13f1d758e3837a3696b972270843e09f0ce4c5afab651c5fc340ba78d024d846a02a708a6c2608a,0x127e53475d026c57616c0b5e7ebc1a644d0b96456f810d9bcc37a6e6b59610b3f039114e6ad9735841d226104d6724b8a7a1024e083f3eddb80487671a8160fbae7801dcd2e66d31,0x2552d7629e13c89e0d0058845e42ef,0xa906e4e37b3f1957210f00410613b84a2bcdd0cd190dcec85ab7138c9c4fe67655cb0e10d6f6a8b4f8a000c8,0x7437aec824686a8c82efaa6d5ba9a84e2a35b75dbac98c4e328b2c5a2f2,0x706c9c25de5cd9012a7138529bec9437b3f19572112bc66464fab4390888026462c878353ef9fa5b020c8a465c76adf467681879dfe354d42f3faf22f48f6b3b4f83e61890c38614188d3cb240d1c68c345,0x550d7f5de4c2257d4ecea4516e306c9cb9f56871adeecab21dcb306b48c5ed2f8378c98121f25df79156fb9bbfae7d64e3270d1ee91ed3e4bb10e084811c,0x2b8c5cfe0a9724500,0x141bdae18d89dd44ba24513445d4e26f2902a2ef2ad90d92e8108775322a118dd14b7a47af564270fe248211708ab21dcb306ad714b68327071467c886bb68da90d48739fb43ad36,0x547d72a1bd60de10ee56de1c23733b08a10760e5795a1963cb75cdcf838b235cdee41919a3135bda7c18a06234f0a00348,0xa906e55bc9843883884add15c99c1211ce56b96dca211b479c1caf2b432c79b961b9f0716467fddcdee41919a31641f43a500,0x550d7f5de4c2244124573834229b8183a6b613b1a061bf9f52e8d6726e663651d291472dd0e16e211ee5621c5cb4a9baee846d90f435835c1c519dff77377f5ebb68dba1d,0x14b6cfb60d7838a2b2e6d88070ec83e0eac97562,0x28a5448a2688ba9c49f620fee6c815177956c86c0111c73c0da66cb7775109d73cb8c5cdb232ae4dd84b6d231ba382fab8d5bdff746d73ed92da6d3edb9c9cb6e702ba,0x2bc1213e87b21e4f95f4af697d4bab5de277538c9c2,0x743ec7063c517caa2550,0x48e02cf62c682945821e216424d764bab5de270b5dfa147fdd5a0432dd96eb35b08549706b0d92d8b2c574ba0a189a496d,0x4ff48095189ff0e1e5b6ab2cfa144ca3a1bc395b5c2d666f356f49e6702b9695369130958493baa1233d26ea5201ba64516e8e0bdd5f090b21d232ab756fa33e442e4b4cdaacb4f9a78d2f,0x4aa742e461a86cdd14647fe5391a9f5474e2a84f2342ef,0x1aa3a70d780711a33b4f0b7282b414a0e14eaa71,0x35474e496e403a7eb3f4e0d06f4a84532c260abb097de316870434647f5d5a29c8df15e2dc4c846dd108d370305cd3c,0xb7643ccef221307b61333e2bd84f827fa7133759410dd2194a72034d458a26743a2b75e191b27011dc741096a323fc68fd493b26353da78d19,0x53a0449810bc55800bfc58c2ba0d3222aa3fbabe8833fc2aa9552dbb714d75ab955e04e0b9e0610d3a2d528287f891f73ba33938eae964dc8d217a8cb5736dd5ceac90344,0xa5f86a4b97274baaac9eee17f6517a7da54f769d23c682ce1756b6ea8f564ec1d9a70d32121,0x4aa76ddb28551d3b35ee,0x53a94cfa8a953c0b1af1b28a1785e212e84e94e41ee49784e55b213791b272906c588ec6aafe88093e69ec1e080091f73bb27d9368cb644,0x1a6796c2ad8b20ae11ca684897421b156dff7732c8e55de817bcb2ac125caae29e,0x46dab47be130012035614eca6eedce82b414a0e50ec6c0d111a669c9441350849aca0ce1a1a0db86d109f84f426b23773cb294011bd34677fe3fb68e2fe4,0x23517706bccd390817500d05d3bbc7ab555712fdaf23dd2be2e5d6429f1cfb707b435,0x8d05dc156a776dcf486cf031a22c871f0bf24bf5911aced3c6465cc2b8591d9f1ebd003000ac1de0f4d38121,83303055,0x1662e474a7956c227d5e0d50ffb1a2ac0aaed653a3dee11ae2835b9ed5a160097e,0x486cde53546f329c30a41a2ac0a80f0a2850bfeeaed73ea47bac1b753e34b0ea4707a5e6,0x2972c1f68935e4341670bab5b756b69f6d59d109a23,0x38b0ab65ccb5e22f10975950cb622657cc2985d8dbca3ed176e5d435,0x2b244b110dd2e834459d51ad7eb5655f9ac456542ae27c91369b2964265b4ad74e1f1]
def reason8 : Array Nat := #[0x91b51362f2d0528b9b54891d12ac75622b175fdb5a93920da,0xe89744e46d4e4247b23f91ed1342a5fc2e7d4e68d116742ec,0x3909c1fbfad1b8b4a59e3c79fccbfbb2aac96c90346,0x723eafed1336f523ad71b9e90e13970abc20d3513aa4e1244c2a939ed67b2b42a28e93ec072c250862247853519eaa2009c1dd9371f13e1a478d243198406b65cc19f347ab5b1a73446121,0x269fd75e48044d48658055ce9ae344,0x1510b79aad2ffbc8d395b5c0e58,0x19ef94e869cead665ae9e7c7bcd4bf4fb41ef56785755b05e6dce04542b485e2ecab564835e4dba,0x3a2ab222ffd7b6bded149a89627a28,0xdb4d1c30026345f553f2727,0x1beaa7bc09e98f4c6273d45e901ab0a1d2162d688584011fff92217ab73c11b5dbb2bba7e81665bb26d1d707f465ab9889b06784269e2c62c07bce,0xcfa2810de69ecd6f4e05569c8b5024e4b8b0,0x94e971cb8d5d3dcf486cb0038def36166fe1,0x1858cfac5eadcf056a56d27c95727c8b3ce4c225,0x28964ef12293abaefd1391b7246727a6a21675edaf1aac3785bbed739f1a47a933a2b13710d068591e27d5cfe16a2a16b43599a430b4ab6022a1644e9218891e15f0ac853b5b214a42fb26ebd6c88d2f,0xbc0706837a4b482287d87b90f886e1ace91dc160dbd654b11593b2328ec9633568db614b0a18025d02c8d48fc204f8e7db83d,0xbab59c2368a38cf8cd32557,0x4f9c7c13e196bb5ee368b2a1a7c44caf985c51c6e5d435,0x1c188dd8d7cc6c2dc53528d78364dd06e6ae6e9fb11ac5ec075d7,0x1c188dd1d5f46b2db55975f13e1a44a58c98cba7,0x4b718364e60db1b7abc05d5aeedad18311bb1af9aceaff85dc2e89d224785c6be46d2dbcd16d23c6da18cc2035b19f347a9efd960d5e69cd11955c242120,0x2af92d76bdef554d7,0x539e98c4c79921684b3c78f31b2c92e9f1a242010e8fff5853fb3213903aede10ac79561,0x1590d4cce4f4d4c929135d313e348e647ee825ae85f10c617a13a2ae401086c55b7fdebe9d4983ea3db60e91eea06dd35b324940bde59568ab2558,0x5e34aff1c736f46d6e9f19dba489f24e1b0f1c9e9349013558db5d40e9da0c958d0ec6c1112e8ba8004a00c89abc6dc3691b442fe1790b96b642de16d0046f4a1ce8f8fed6e05cd2927644,0x11a0a5ca146e9d,0x53c09f0537d88707efeb642d906937adaaedba7d2c6b275ec35bd5f0af2581349ac07bce,0x176793d963783e1a12c79622b244b15cf6ad0bd46b7a5f92e81f1,0x4912e7dd12a60345e91e48ee49b44fa2bc8f11af5f8bd86b3c30e184431860cfb60e9bc7177b35707642fb26d2209c6fe6a47bb2b08157bc186becd366992869426af4121,0x4e49af7d18428f07d644,0x779ec812a1278d3c09f05379c2145e901802538ebb64e2ab5a1d2c8d621a3ae0fe8cb56139255ef067bce,0x5cfa4894c053211364e3235bb290b3af69f6d59dcad4786f035ce7c691ea4ce8ac68591eb9febaa18c431862c312e4d488a3136e9aded2668a1434a12500,0x1a30babef706bf1bb0dd20e94894b1ac9d7b1b83d7c8da5b79a2da47e102af7afb34d9a646da557,0x1518a0246da90180251d75ab740ab0d8e4e485e1,0x90e16034797578d475ed4786f0360e7c7499de5956c6d2342ba0c3248630c5864431dd41659abdd5161810a0243b6ea135086439eb9dffeffb199335707d462,0xa6f08a2df05dbe8c90b234e29cd1fdd58332709b7b49e4c29510a37f2500150350bd9ba147cd6b4f88968c7c9f05af2a2a54f02c00270882f36e76bfa8bb64c05da2b35e03a0d7ee0f05f200d,0xa644b72021a46dd093189bfc948be50c2fecb2e8de80c0dc0243aa3576fa3225a31f1fc965c1b836fd5296c6b5e1b0cb2c562,0x2d751b83ab5432b97b274331b7e504,0x77a165fc229f24b3a56a,0x14c895500b17444c626fecc2860243aa7a99f0ce6a0b851442c29279384eafb0cd865e4a9fe24e93a3d93ecc146205debfe7fe6db4566bc1c1350ba1a8e835fb83c,0x469cead4becfb4a9f48b72a6f46996a116d7e413257a8c361d981fc3846,0x5d161eb6624f5ee8a54fba221510c048770c8cd46670d0a3e3f85a6600d,0xa830960ead5052845b9a3706ba914708fa8c361d981fc2dbf,0x1515c339a82ead704a89d4aad12,0x4fcbbd2b32b734b3aa8cd1a64bc4e626c869cf8cdd774a70cd5f61a50d11c7379b4675c4c97317619f84816155e2cc6d4669e1d1f601747ba351f2c9f733,0xae41fe24f661a2a0f1d9b01d1a9af28acdf06e6d8cda32c3bb98a164d84539,0x5906bf665cbfb28ef74c9eb14f0a76351aae5006e97a37d8125fb46ced49f2cf8ca1a1f1,0xaa0db9b63368ce3b1873bd3,0x14f06f153e8c1cc265d2c4a0d5962c32db46fb024bee8da1ae34ec25c358497a9327b2e42c9d0d5c9535704d074d7fd3fc6c9f5814e3cfb0aa1844b31b808a0ee01d7f518b60634117cb827094d12,0xa50ca9daecd8324fd2d3a38ab89b0aa95b0527e599e1b1660d823b1b08d84a,0x53a24f686bbfc67d85502a76110a0ee01d7f092dfccd581a738505f2e09,0xe4c61b547c745926709a50d,0xd23dcbae59,0xba4a7ae33b4b4e8db60f92faa5605a1b630070d64c801e03301943668f9b04a4bb4ceb0000d,0x1b32c35cfcb65c6f335949ec25ca683464d84596,0x12b4c35c67614775781846e0ead27b2e42c9d0ded7fb82073024b1c60e240e6d7a86c3fc6b03490a2eb718a1a4997636135b7f575,0x238e406b4cdcb374ea451b64b6f74d6e6921db81409d71a5a4da5a38ab89b0aa95b05c27437e8f8ffbb306123609668,0x362570c921daf0c672ce1f24f807c886dd1f1fc3b086a0b85093384d68c9437264032,0x1aaf386590676ba47b38ceea6ea,0x374d70c9b66cd276b,0x27e5b2e5994e066d2,0xd97871cde63f3b737473a188723f84db259c5466125a86d33,0x14a1953ae8893f66221510c10e5243c38f25fbc0870d5f61c10dd86a6123601747ba351f1fcd46d,0x30d1d198af5a6592e62e932751b931a3e553ecc6fecab3ec25a5c2f1,0x49918ae7449145aeb3d72b4439f5b00611b80509d5b66bac159aa9aedbf,0x5422dcdc23bc45acad57645d2849ee4af87459aeb0566a,0x5dc2fec1b30149ae5460a6cd1e8a783514bf535dcf73ed,0xcfb0aa39334e9b06d82ec1a,0x22c02a93b729a84ca875897dab4c574be93cf14384b8753fc546974f62f302d2e366ad85535dd12d129ebdd14a9a0a2,0xa924712e5a6061c6c90ee599eb95a05e2e56a048d440950ec7563fc4144061ac0d98eb0b48875789268c54d76a08dc0284ead7220d05c134d8,0x57b6ed76365d401f10949f5af729c053c42cd9689664b01c5db02e3566bc27d617616fe34bf259aaa21f2,0x2ed1b24babce5b4894b3284326838b72d50261dceb0b35d29345a1f2,0xef2ae849c0c948e3f61a2fa525cf5c2e3b0c6bfec189c237b757d9af26838b72d64d68f6e58,0xd9785f4861b22b5c5dd96603f3b5fd496d6c4e02900720ba927d2929421934,0x15edafed34cd716b52f7137f4e029e216724e4b31c5c3c67bfb0d4ebcfb01f00bc84a64c6acf0f06b628f546b74f2765385a090ef1adc3b61d392ab8d59af26bad96e036fc66392d,0xd597474dcdade9b62938a492799cb6912969368d9b69421aa,0x546d74f4ec31b18bcb98c82d59dcb49bddea0d3d3a5bca7253fb18b2b93b5d12cea85ad725bbb369a8d572580e2c6501b0,0x2a404ef2702ea74d4a46b9270a38506a134e59c4eeaba793ea9c3b0e879b5cc15fb0587a0d4eea3847879355e1db0e9a3e3ac2cd7936b31d292e66e0f6df8cc6dcb748,0xef428138453e4966ca9a0ba,0xbb70aa5b07ab76c2a9b049b24d08c1d1639a52b4f5e1ecff124ed5e2cc6d1b70156168db4d76a08d39c2984d,0x1d7c5021c333d93be9b62cd276a,0xa4fdcfa943ab3b96aea5845781122553f3e7d866141a858521a7a9554978a987c4f8f61f935a3dd9b6cc93d7,0x6c3c6da27c8b3cdb2171,0x76195c154e355c9664b0,0x61f50f987d8a85ad10f8764560709f754d883745ae60e9,0x142164a6cb971fb5c35b14aaa4c,0xb2027d13e487d3599c1b3d93a98e38fcb66536c166e9390fd6a16f4a1e70fba3e3b2309f754d88058acdb664,0x54809de4e05d4e9a948d724e145ae7850b30a181a84d39671247b0a434f7755d3c9f54e1d8743f890f0fc87db55e1ee35370d8cd466957d01943d68f966ca525ccdc1ed3c1988cbecde02e,0x6e860731cc666e81254da44a5f8e3fa94,0xafd99734ecdd7e66e8f4bd4abfcfb67ac54d29e14ec0943518803fb28eeeafc906a527cad6f,0xa7813e8c1c62c32dac82c79a00e13375eee76ae0979ab29d19f625f44c497b9f69542acf0dc1a7612c7351017f8b506ab7b11b31b46eeaae02283d28dfc34d71a0b825aded12,0x117d5d0ae87729,0x8be90c36663f2d9952d7b13542af494964fc138a92b21148e362d5ba8f2d14deab5ff60c4e225f0e3eae3b11baa524dadf4a1,0xb4cee8565c72ca933786969,0x1699dd09cb3729,0xb5dc01ad3365eb9f40ca37d73a6c51d25723a2ed23c0ea398,0x53faa854b5ec537adb07c2881ada84a4b68a2e4b7ab1070518d55d53a3d9ec4416eae4871cd3700da7a3888235cc16171f744a93b4784f6c9b89c5494a49c8435c5dd9479a75ec46ea9493b3686a9c1ed6fa508cc6dcb756,0xb101706dc0d4825994f0a774fc27d90b23531a7bb3d2f9b13277271f5dec85a4727813c86c52a955bb7ab8446952df570365a25912c49604af0390e2c6821b0884355e204e89524570f254eca7585ad8ee66c4ac0eb79c04d1a283d28dfc2d6f1988cc065a02e,0xb9f762766e2592951aaf0a317e8beb08af06525dd61ae60e904e5c7c676e9224cba2c91238352ba94f210ff1271e4e1c054930c0b745adf932,0x2a468463b2497ce926a10e1f26033b,0xb4cd97a81f40d2084165107b91bf99b00398,0x29fd542a5af629bd6ba261440d8d42525b451724a6553e14009acec988668f620b757369c42dae7a3c27b12cb26e27152a02c325f102d1f5d2a214e8b5298cd866a332884a93da4aa4ea3cdc7dd12a48ae1b5bca0f0ff873028ab03754700b519a79b00a37d1f2eb3462,0x1c2aaa12eb6c77a6397630a8516,0x14d8e405c4a98b4cc20cd05282d012977b4834cf56ba3ec76710ea3253914ad8aa27bb22f7af001c9c9e4d459a40d8ae471a9eae4c2b68fca2250f,0xb22f7ae4f774e8e8f630d65d8be4e9a8d858a541464a2c515,0x30321d84442060a8f547351874710fa20d4502ab9d2bae68828213ff3bb9b6eca554366ab285456a29,0x5068d3c414e69d33096eb38c447351a429f4d3a6b9c7ec39f66aa21f93b3afd949fc2a28,0x12e820b105283b43bbfff396ae8,0xa0a50699a8c56bc01404e84c24669eb9aa9488939b9df8d6aa68d3a4e7c571889d392c4f110b28351b635859886ef60ebfb19a313355456a28,0x298243a3bfdad567130b17433962a33bb23ee22110fbae6880eefb197ffbff1fc2223,0x2492888cfa69d3a4439f0123042ae888ab9b1a6800288a53907663b0d21ec6b0b393bb293355456a29,0x8d11cdc5271e7b8695dae19707046622d650d22ec6ab1310ddec5949fcca2b,0x345bd8dcf90eea5c8,0xb863639adc,0x93dea30a5a7fe516dd22a45,0x341288c148c2e95c427bc45d44f11a9f21dd42a147f88cd89f4863a3887cf9b2762d5282ec66c7ecd5,0x5916ef2671d23f272e8e,0x1b3abbd9dead3c0016c7ab1349c88e616f0b448709a84648a311b1d8690f63b4aa1e04f9b823002800bfe35a0cd5,0x2341a3738249eec8bac169191da12ab3564e6ceca56,0x2f0077ed52cae22f901ed1ddfc2341,0x385563bac82b845c8c2e149c7a511faa5ec7dfc2341,0xb525e233e3293125e241675706e403568341,0xe91ddb0539a3fc465dbee191afa4eab8f75e3be1dc49eee09670c485cdb5895159dde86311ea505608ebe13009544751f7110d8ee4f27cdc11d903fe28fafe1,0xb5784f0ad476f59dd4ed4d528fe4f5a924aa5298ec2239110887d6230b4130c9e561dfe3582a3ed531ae16b37f0d25ece628f,0x367577b3bc869ce6f7040f79cdad3c735d6269391236b85d2a9cf122ac1616826111dd8ee4f0a35c11800bfe1fd9725,0x9e469a8a79b2513846f75712eb5191fcc423,0x1d2053a94707bc,0xa5609e6aa6d8aa4f9e36fe1c2c5f00a32517,0x1dcfd89900e804b1c979295949474f8e9dd08aff893889745cd6c893595304050f093048624b55874b3a52b117607faef69b15858be052a30a851928b9458a2a000]
def reason9 : Array Nat := #[0x2eafc2f6176e5558b,0x149f3c5e8d98f84ae550f48e845d90cf4f5253e3,0x295eae50ecdc3054968e59e0a3e16cb17c4aa0053e33b9d1b1feae397f8e4fb7b62ba,0xd755328361403a012aaa5dd538d92aab0e9657131a1d29588b248deeae2aa4a365d81febbdac2f615b49158b28a1448a20000,0x1b04a7759025240bb64ce7d145f,0x1d0fcf827c8ad7d24ab033da524,0x38a5896e680ed4aff73755970344f9270d879d0176189755328c4aec,0x1cfd3a758d0e80a05dd877b8abf06994fd0e89823b9519a25efff14e3ff5ff87cd1e96c7ea98d66d8dd9c68d55d43bb1dd0e7860f2e314842a62260a888942a014f,0x2ae1d249492c12e804a462aca8ed1ad1568a432db23a363b6dff0ff5aa66f768c5556757cf4d4881f2,0x1570e924a496097405533455a291e8b7ec32db239fcb19ecf346b,0x33d4d7c38599025cdccc2018ed40ccca06b52264e70c2fd272263a4589644ae8d971a,0x154a8f981b2d733f669286c37b24c9d29db0aadd5de2a395f0ad5b3bcf9ca3e51d,0x761a5cfccc58dcfd8d85d250f44a4c03e,0x2af873634f13b0353403269d00a99fbb0d9e8c325cf0baa6537731351f339ba8d5134c8c13968d7542,0xa762ec25240b705ae004af81a994f01983d16feb3ed8e8c72,0x33dd7371476b82aa11a2149b280183,0x275e89b31a1d009c3bb0ef7157aaf873651aa269918ac644dea99917,0x626c7763af31a1bf63d189cb1c626faed,0x67bae6e28ed70553e3452930f406ea18589d3abe27158c89bb5a5ad0d67b2b2bfe266d76d90bab5d553e357cc4c15efa45a64a3eb04112cc2144aec4f128800d1ed9aa000,0x6d8a9485701ff8bb7565be0a4f92aa4d25531e6b0c0eeadebb5996f6b7a5be3a4762a353c25ec930ada48d1f9448a22510,0x598da081aaae7a23958ad2634f27fa52bd231d7c26a16177555e349758e521dd8e279751a738dc46e192b89ddd8ab10ffbbb055328dae9368cb3577b6000,0x5daad6677424f929a4c676dd8fecee4d0521e93727a0c7,0x1d279d70b9b6c477b5f0749c753bb344fa27aeea756e16f0c376347d44f06a6d70ba5539c6e2370c9587b6277765bb05d919aa000,0x55e513057f35b22563421a09f347a5b1fbb3d1aaba873c3079718a2a150,0x2af9899b8255e4afc1ef0d05cdb7bc6c3617ecd24f33b56502ae3140270d36625767bac2d179beacd3,0xaaf934cd71774d3809673dabb435a953c8eab3de13eb7efec7f1ef7a7ce342525e9374a051c,0x430b13a757c4e068ae6e57fabde992342bb4c50825aff71da1456cc1b0bb1dbac1bead696b4359d9a6526,0x11d9b6197a238f6bde1707f00e22964fec009142802383c2575887fdd238a2a152ac0aa56cd812a7f66f6a7cfa50,0x2b21a999dda9a99411d9b61b0b852b1370f886857698a23a62e831437fd8ed2cf79351adeb66c774eb,0x299fddcc4d77be75e2e7d352b82a95270e505a783d31e7831628b6568a0d3ae280747c2144ac25aff7b3dd9b294812a7f651edbeacd3,0x2c1d6aedec54a69a41d80d39de4eac5cf0d5535098b6632b6acee51fac535c30c2ce3b18290ed67146b3de931a7852bd2353a991757862f598d9a74743af04b425513f4865da1ff7939ac3bfdeeb346d749b4677b62ba,0x1df044f89e6edbb9bbf867af93d,0x61f637177558ee2913dabb4017eec167bc27ec41d26342525cf5f27ad951a9b5c2d6639ad9235b19a6000,0x749e75c2e6db11ded7c1d271d4ddd4ead6a53526ecd1498a3e186e944518a356099a612d09544fe24910da37bfedfef66a,0x28041e42b86c725e3c1959515663a3287d19364c5d7114d87362f577c2c57730a851928c1168a2a29e,0x1b875138a4510dcd0d8ce8df543d221ba8091821,0x1292a7853c09fcae71fba1c4c83d28ab5d8ef55e76b59c4eea5c729105cf7815188a61dc6cfb859a54dd1a8da150,0x1c85b9c28d567a2e70f221c6c833b5ec71da94019f293e2ab6405,0x23a38a6c53ac4e0828a5ef86002cd5,0x3625748dd6d8ceac0c315538a26511,0x4fbe7ec706e29527563339ee6ab00e75a47d4543352193ca1030e29f8590a8453ac4f14bdf0c005fc2cd5,0x1b12b19d5dc5c7c2e4fec68314d9f84531ce17693b8947361fbe2a2451bdff766a,0x1a2db8367c873dca1030e2a5859d87b34c255be2a2451be00366a,0x1a660d04a4cd4928e59a4766cec670c53892f153b3dc5477c2fec,0xb595ded4d039eb5191f5150800bf85a78e6b671d6242a0cd7,0x55b9ae55db5c849f8b1d,0xe94d822a55df06f462ac35773c126743d768588aca680013d47d40067da54eb0e3ba364cff1aba3f87607bde521cf5f4a5863ac5557c10e082,0x12881128bb974d7746c9aed758f08cdd3b7c7864,0xd579d22c835635d6d5c3856c3168fca26511,0x3a4f3ae973ae9aef63aa5d8d1f51591e445609f0eadaa513f1722d49bb3455ec9d155ba8914708f154b3e8f00a3593bb9ddd95ff146d,0x1aa5a9307503420d2bbad57d4e3ac313889c0eafbb65ae4a2aa382886182b0efecb97e6967c6a56,0x2d14ba08e90a1e12121303241374a7ac35b01d6167e6c8cf8eada515,0x1413361b638e8b40d2070932365,0x35ca6b9836963e0c858b8ecd578b16,0xb618766bd21f42938750b23c2e14ac684b1e588c578a135868aed23957c15247d8ed010515c48c13f09642714ac8d6ec76e73c1ca57927c9465652b1d5862af6b3c56f286917bb102d6955b27bb2d2027cc1667fc5532e5ee936e8b5be7c758f,0x5d5e3bda530f3db153e3520d5b70a8515,0x46c33fe3f6293b283a546c2a57927c946565359c3e4a446a31442253160295b4f07a315fca1946f64effba533f9a9d65e1c14563eeda7ffdf19534a3d863,0x158fba1158f9445ace0aeb743a71d28e90a1e128a323a7f4ab479ac351e3650cbc739a562cf0accaee14628d9587b1bec628c540ba5458e4f1c7733789785ade226,0x1631c5718c8e9505ad620747b180a5bac1b233e3aee52a0a30515,0xa931e1146c1d42c8ca12ec9aae9521feb5c20ce17249ec4f4130a562a9819f2e551a35b45c43f7692aa8614cd90babcef4d6f9e9a5703e4162,0x92fd2bc3612a43fd593efee0d9bf85928c97721383322b945,0x39437032c047cc52b1d20d095fd1657fd8f7a8bcd6f,0x2eee1395db9c2e3491a15ef1b0cd711d9eb500ce0657494598750b02c32b59e2c89591f00d6e14715da364001ad7ad8bb3a5637843b4c893ac1d26e7373939c1cd8d6f9eba52ecf146a,0x2956de0e42eab93e3,0xbb262d0500775d1e1d029f84f02784a4ba515703204ef5587c8cbabc6a7a0d4ab62aec6f54cb97d9c6cf46162e635be7c6172,0x14f03a06c709e1292e9455c194557f6195acf1698b459e86857bc01117322ce8fb1da458ca1f5708b139c1cdae6ca3545860037607f66b434ac000,0x1ac83b289c71607f3363720d854,0x3829894a01f4ab943d945299febbc2757e17acf0accc31562ca26510,0x67fc7ec5274f5f4ab678,0x1d0325386c2807def97322db479ca0d1e1bf9a546c2b518eb68fa8b645aeaacd3c9f19e391f80c38b539c28d5161800bfd5fccd6f,0x1d29b0454abbe0de8c559fe2b1158fab19498161b1a3aa46aee785638ab0a1a499,0xab257314c60b0e0e869e91b6abbb9eeb116fd0f5da1acaee85218ef010e0970465299fe2ecadef4f5eaa3a52c31d62b5bcdd36b868699c7659065b3334b0cc70625acf653a57,0x3758b3f2e0a7b0a3e,0xeb7dd12123d95619aeaf3d854a29334b2510ac6c5c5a940e12965d9a2e1004a3c02d4a37b277fdd61e91ee9373f60a27cf76ddf195374a1863,0x1764e199a95170babab1eb0ecbcb1bd18aaab828c3128c4a26510,0x75bee89091ecab0cd7579ec2930eada598b9a89a2e2e73070b9c89ed9374aca562cf00b78b90d6dd5ad4a6a494b2ecd1708023feeb0e16f7f755334b0cc7243eca70553d7,0x6d01b28aa6144da8cdfc,0x6cfeb829ec3be5d92cbc739a4f929c75b47d144ed00acc403ef7cb99174a3c45d5a94d3c1e8c5c03db16e8ad35be29510da37c005feb462,0x14e4d33cdd62df30e51927f9946d9651fde23b2bc33da068af56808d3701a9f4ad,0xda091b49395d350437cbbe421b27267f8694ca301f7658ffb4952c8c9d26ccb27d33cc85948ca3abb2b924f723becaed03457a3113c85b953f,0x2d9b4982e5eb924e923bc1e8d9964fca4651d9c2f11763619eaeb8fdb27125c5b953f,0xe529088b1a4692365630b118bc1a64d2807d8bcecb15d5948217e51f151b2bb40b71e91153f,0x45c8df06b2990ab88c6b8bd4f927e09d99fe1c98d339468bc812eac8d1916ae0f1b8e80016c52c1ffcfeb,0xacadad53fd2ef009c036d34a74990ad061940c323b22ef47f788b53c87e11a8bdbb1b297867b408a3db8edc0b18d2b62ecfeb,0xb595bcd4d03750b7cc39464ab451fee3611a,0x2c67320d59365b62557755a329031a,0x2c8332a52ba8024f86f1651d8cfb2db12b7c199594c38e0b905c753f,0x4fc0da6ac91f7cfda31758ea6c33e84fc23d6ba37a64f658dd4ccc866418bfc5fa1073f03479434a0f17cba383dc0975646e46129b8e42f6de2000d33535a583ff9fd9af5,0xcfb62fee7822d8515b9d45d6e00b985b22d7,0x14b3bfaf32b3ed32a53b2b90478493a48525ebcc,0x39e75e9a49c9d4478,0x5e193d74c5a6dd2e73eda4a9b64ca858da76460c867182a57a05062ee9d68961ae7acd9b6cd46068006b076a3abe7cb74c9f1e85c2404978c014362f9bd822b0a3db8edc0217b6f10006cc16e0b6eb26ffeb27bfb296345e,0x317dd96b745b814ad,0x361c71215eed09722476461630850d8be5d1c081771c25371ec6280016c45d9ffd465,0x74374d44c6272c5bf94d27090e2ae356fa573f9884611a,0x23176f1332b2982e3,0x6b7c4eb5dad716ea065a78a4f85260d9b9f19902310655329d2ba9afaee73a57249ee477,0x6964d655c01c91a62c8b,0x13664626315564c33bfada4945d,0x5ad0f193905dca310ec767bd17ce4e7251728b90c80225,0x2ec778c3f9ab7a65332952252fc71b,0x2bc05d5aeeccb4af9d7c99575dc9736b635a29c318d8c452b99953e318c65305c82e3,0x2bdb601af7163560634e52195fa46d236244eb774eb8c610c5e1b3ecd7a1954ca54aea38bb234b55641635262b23686b42d2c5fc68b9a4a9a585802ba,0xaed52615c978513aeb7d5c5ba81954ca6113,0x57eaf0a73a13b12cf3ed8c8653a8f53df34e19683e2121,0xcfac89ae986341c9d71cb8d5d3ee10c7bbcd8c8c63db3718eb8d4f8e3186cd14a462e95d726764559365d686b42ebd5b761f2,0xe28e8d794f,0x1c20e54295ee4846d588d62f606236d262b2394e7f1dee7147594,0x146a5655c908d246d66b1fd7623bdcd6ecc7a21a,0x121c9fb6ee68db4aeaea5642b1158ba3630dc814c3693eb5f89548ca92263293df393e540863471ab235b32a2c8cd97653a8f7687a3d1a705bb53f,0x146a23491b759540aef992baba9590a472d1246dc91e1b49f573f8cb4f7e7da727b44654321cd6c4ade5469c31926cdc63a7c718c6ddc61e95cffbb26bb22ac9b2eb43653a8f6dd16e00b76a6b952,0xd1d0e23950756acbd2a4d9bca893b29c2d4968258b0b4ed349f19902d068ec8cbe52f0cf685b18bfac5ba2d8,0x487097616fe536e36dd1,0x1aad16a6adcb514d2d7488f8ec923561ae7acd9b277341f65e5a869a5a0d60a8ec8ccd1e6ee3686283b722c63465756b5bda9e11a,0x1bac1265cf09736650c6329968a,0x74b957f32255934b6dc9608259dfd76b4d49d1e8c3f48674c0b85ced86b22624427ad55ca00cf95b373e323d11e03e2177,0x348e2d168c0618972851ba757a98a7,0x70df4af7243fad1776b5642b20e7f246abdce28eb28bcf,0x6b2ee48453a2ef358feb,0x13fd2050630eebdf422e4c7c91db448c8633f6b5c8cc679b37a5edf3d66295cfeda38d3ace49564b435194f71a56a471a6c3e4085,0xd66517291dc93162e95e81521b2c030db73f8d010c633ad14ae961c1d9319cd2f0216334eb073a59612cf3ed3925dd1adf198df3d2bb229726ca5da1ae4adc016ed4d69677ad,0x19eb5571226468,0xef991789b25e9247324d68b40a0c628e2b0127e138c4e2eca9f19c92ac9686a32abfb5f8dbb5ec55ee91d5d234de1c05bb53f,0x514e8bcacba0577cc9b25e9247324da5ac2993f3246b01c3693eee7f1a368a574b0e0ec98d16439acf1a16cd990f4bd19aa3cecc4e497746b7941e331186ca5da19b90dc06de6f9d001b307ff6451fd9465,0x1542531d0828294156fa402658fb413c71ff8db8c8e533ccf257142f9e4c79e192,0x19f015f2d09670595c697666d196d1500860d872acd6cc8bf6193,0x6f86b302132ee09cebb4ae2a4c91b28d8ace87d34161ca50a97b6348933b46ecd56654647f5ddd5fccfe45bbecd2b388e7df52100b278ffacd874702b43d,0x6ee0840d20963f0e96c66d1199c5e6562b5f8ba02b20ab8d3a3ec77995404d4699d0ad9200f0071a6958bc39e97c06c02ba5c2ccac6b001a58ddada7d3fd4a11c4d282940]
def reason10 : Array Nat := #[0x6b8cb386b3655d7694f5d9a2d21678b4f9fe97d433a5f3cab285e87a3b8055b64b4c23cf30e06548965eea5ce556d1bb35b1abfedfd6da27f5517ac98e206a334fb4c02bb,0x1a6799e5a66a84a638ef1021639015004804c0248d32009ffcff81835a3a7fbb323c99a1cbf6192,0x505458fc3a0bcc2b31a7414a1034834cfd3123ec77995404d46a96653fd9fe1a1f0d007803becced7f6be68cb9e527f1a88d4ba16b17a5fcaaecdac6b0017ff52c6ed6d3e,0x23bc748d8cdb73b372be34ccf202d56995538cf25f50ecd7109f04f70400e7e3571a4b1abfe1fcf76b,0x56ef4d475229c6c944e11deaea28218dc2fa866cbe7956bddcfa5c503cf710181f0ed1acc3ae97e973955b8c5191ff6ff87f7bfac85efe7a313519a7ccd3,0x2d9682bbb1a919448c5246b72ab82e,0x6d8ca9ec071411bb68eaadfbfb348873e16f1870bf6121,0x5ad4b20ad053a4b11beb09751c6b8469403eece6b3db38bb23e76ca85e8,0x569ab3c5a20e9dd088d7496da35ca57b09f05bdf32d5a14746fa908222a311849aca1a22b390c063602de8bb3feeeef59a7f359329505fb,0x1c3a6f950247e2ad18f955294cfd31e98ad7e30cacf54615468fbcac826a362a9ad9d016766d0017ff3feeb44fe19ffa50cc2c940,0x1be1aa60754b47273ad12f84c00a8e988ea068d7df539374c9a22b3938034c23e5b80376d25bbec68cc6c9535b3ad9add96b44fe87f3593301c940,0x70e9be54091f8ab463e554a533f4c630ca8c2a8f4c48fbcac826a363acf33901a00fc871bbc5afed7cd1973ca4fe367b3a8bb5d96b44fe1,0x256adf6b9b6b44aec572ab995404e9b3ab409c3347670c51a8c22c7770ab6b30aaa9e,0xb94ad7d671b2f81a4ce4616ae6c6d42a0cd78da52e1fd4df5,0xdf0d7f84e75da57b83083a71d1be7574cd66a20aee6d8e623310d40dc14e0049936805c6deb1f2dc01bb6ddadf6134da63a608db46bf2b4ffb7f8d68a8bb64c,0x2c71b3aabbab40fe16393aa2c7a5eb,0x1b3ab836c3e755,0x38716db8ef14455c7180a9b47c8273abc53c8d26588c3becf29e2667dc10b7aecf46dab0990a96ecd6,0x367570cd1d9c311ba,0xc6ec7cb1b91d3c6e1ace7ba698d7115e13f03dd8adc9ee1abb33c6de35f1aead25223238cf7,0xb7f83ccff11e8aee1fc8d015d5af149d2202,0x701d41273daa4125152d,0x2a6654a5b19b44a6a33901890ba85ba010ba237cfea,0x2ab25f4639ae1264630c82f41f8942a78588978cbbecff6999251becd3046fe37ae1ab4193de9a273e39d996429e121ca10f4079e0c58de37d72b5b207f55175fcb64c,0xd879800b188d7938575173a0c1e992ef4ffb759bfc6f76fefa91988cc4350316f6cf68c4f9d9f4b9070ecdf5,0x29285592fa2a5a4f9c7353f6e12793323186417a0fca21c0bac44bbecff1ced1f83d18e0d40d2854f06fd0b8dbd768fc3b47032b5b20d6b5689fcafe4,0x160c305d83aa491f20f79b2f490d79a9b76042e1048a861424a1930897f813e3b3,0x6cbe671ae0c6d59682debb49846cd31c35cb93a5d5564f264322eb04fec1e7d2468c4ed37634f96ef6ead151b5aaabe29d67c2e52c9c45a,0x2cfb2ff44675b8d578e26ad31485e7cadc709beb95a,0x96040860560884003046e8063467916aac67,0x4beea675332a99ad02a268832056cb8229ea1e42ee42661374fbe38c2eb05b3a4dacce91747e3b85cee5243e0ef366e57a699a97ea9c7913c799dcbe619bb8c5192004ffc7fc3fdf2b959abb5b4c0f79878,0x16466815aceb04,0x154355614caa755bcd5483905f1c300ef477995d8e44011fcd46da0023211621f2,0x11de9827798c8c520dc9cf32d678e4dc6e3915a57fc64fa918d46a005254f34696,0x8ecd0f4a3851328eb67ce85ace15ead0958b2df5c889e6783,0x767e57aa5b5dd72bca80a791e469a826e1ddddf2ada3ba,0xa899d0e3cab0f28d97775c5,0x241654029954f078a6b522545d377e4a92cbf65e6868e6a24b67e57aa5b21e8bf91cc6b4595a397960ab9388dc43bef1e7e5372bfb40a326fba97546d6c8d69b4cf77d,0x482ca80532a9bd6e4d6aaa92256d26b3a174ddf92a4b2fd9797c4abca035013a145dedac1d9c73acad1cbcb0415eae4e23df78f3f29b95fda056977dd4baa36d69b4cf77d,0x70dc8107fc2394fc977f1df2a1b26cda55d4cf7e9e4791d34368daf3b417f551ec60f77c6b613e947756d,0x2c835bb28c4bde1c5802677d6a4b3d5a097dcbeca675333a528ea3b805652e92a97806d1d181b42d1a,0x5544954728e92076887aace1a18b801da,0xe1b901c3046c8c1211b01f4d05d5492a8b31a3a17c54e21d28e9072d45f5a5532aa2528ad9351ed1d41594bad02595b33e2c0,0xda30fc88e51df23830835a71838bd02b7048a5d2ea49f4a3b51328d9b222c0,0x51a88d24712ef2b2a80e5389a094df64a1de8c101351d4c8c0748d0db33c9b3694018d7933a81bb6822e98e9e0998d11d18e86f748703fd8e7e5829183ba756dc7638f5a5a3217b1ff795cb4a566a8f75a669f5df484811d,0xd3ca3a77815430ef766e68658a2c4965b558711c75704cc688e8cfe727e3fd8e7e582ae11c7a323fe32b9694acd51eda8d77d,0x359fbba961b7d7872,0x359f43ca8c60ce691640e84d6e2a2fad2d6828ea3bbb4735b059ed309ea1ef09f226e,0x293e4adb94d2b578159cb1b34d54d48ec3a3e3ae2ea06ec201acce9ea059886c415a07520f785bd767a5d5181fc2d6cc925064f7873c30069a70f0084,0xa174ccb660a013fa874759e,0x19ec99b05e6e92a043a4700746c0076d0c9f3961df49a44b0d8773143fec60349dab9abff684226,0x19ea68e9d3cc813a9a56dca745f705d97c7ca2ea06ea162cba7742b40bc0cca1508edbf8474ee9f,0x732d916da15684eec693,0x23a457f2bca3b7b44,0x31dca64d54c1afa6bb2e99963bd1dd74ec76874f1d974fd02cc43620bc15689c355613200b91be2db86b61ef0e79878,0xd26a3b264001cd880e7802d,0x7274600a363a74747b44,0x4ad1bedb2a18845bd769332983c2a11e1b105688e78226,0x34086dbcf64d171de27cc78b2c31dd57f9a470ee6281f2ba129923a71d247803071dfad43fef7e168e6b652a0f78225,0x276a6b45594ede2cfd1d38668bee163bb1dd2d725fb8f1c78a3c01ee0c1c77eb50fe169833dcf78225,0x2a86d7d5fd56ee3bd43da1e74d4c6875204b2b4aff8d9f645f249a69,0xaad9906bff5edaf78ac8a685332a5d2982ec32f18b2009783a5d67b6c12e7fbc0368dfd4d1a,0x3553bc0a5315337c043fe9a8cd222b634479a0083aa75064e8c0146cda1efc2b354a8,0x360973fb4698d1bdc5601dda3cefea,0x63d11e5deec7923ad95c7f335b0f79878,0xe1ed7533df21cac872bd923349d353672d7ccb10c1c5d212fc3d35b09f4c8cd7d3a9089a13a09656955fb90e6b3ac02b414711dc6ce2e2e18c7583a61b773e3c92501f4d25e7,0x2afe1d2527680f784,0x400bbd0cb1d35d9c355b,0x54577857f6289dd1380d,0x5b567c71d8027b0f949c524ed16ef2ce1,0x15ee2f6d7eb56526547b4bfd3d32766d1af0ad978f73fb2ef64f3ba810185741f1,0x8c31cda7ca3e069b28d587cb348eccbf91efcb265869474d7757cf86ef755b,0x16c1bb41fcc00618039745bc87d,0x4b195a71d9c3e0602a487f6566516d57327613017eb74e4a419bd90293e4ac6891ad0bfa57c36595ef4c96b651e8c3e3e21e78e9c5bc183,0xa89dd16911018b66dda0a2bbc2d2663e54bb8f889bd762d579ea5dc896010420a47c23d71ea24d0f3c304eaf6978ae05393e1df8bff5fd945e6b633e72c2cf4ae2cf7c9302ba,0x11f139b6e8346a376984f2664f91375879c2c3b32fe05463e71f08f5c7aaaa93e1df8bfb1ad82ba,0x1bd8c7b983a3e46cbc7b4990f0d536de1a91d4c74596594b1d5a72cb8c19d1ec8baa7b696d7cc03d79d000bfdb489ebcfb27da1d23af05c77e51f4cb247ad1f51eada3d56ed2b001a573fb2b35a6d,0x24ca8f6b65e3dd4d965928994604f3276131a3eaa48bc322ef2ca58ead38c19d1fb49a3d5d428005feda45db4eec1d23af05c77e51f4cb247ad1f43aa8f50f3c368183757d56ed2b001a575d66d1da6d,0x28cda755256f0e8931fc9efcd2cd6c8f5d53f678feedf855cd4643ac74c3a1074e1836fad01eadb784,0x3780bbaa56f2c6e53,0x5e123fa62e4f4b678b2a588ac9116d573788dcc323a5fed37efccf721f1,0x11d9b860bfccfb,0x18fcd3aa8ed1fa9ebd254efa696,0x58e11f2d180f78208fe76405dc882826ea6ccf874493e3,0x6c4621a6b3aa515feaf8,0xb5decdba6cc3f6579527934b480e9061b87d,0x57b8bdb8fe987f45d1fe8fe2a9ed2d4bb8fc35b23f6f11ab947eaf5f1f76ab8f823ecec5da4d201c5f3edb440b023e83a78f536589163cf0c1d5c6d2b4ae7f8d2e9fc62de,0x2cb125bbb35da0cd6a3d2f3cbfd3d3259a4627ac97e25aa4a524293918023351774ea645d5ca3f53d7bc2a5c6e66eb09f2dce6e702d4,0x5d8eed07f33189da297e,0x2d6a46d61b9c94bfb53c36468f45fe1d9b30d2a4d9b532aa2528a2e348d8ca27b58806b428f52b7201ac261fdac04ec9003a4a91d58f9f3cf5c2a46143095e141262e26cba5c63ff7af8fbb55e3edb499f6da205811f48f53abf7911e98eb52baeb34ba,0x283e22c3232a9e6097fc1f9aeff85dd38224c9c63f9b298c05d0749375828c8758e9866c62beadb784,0x27e641f69c11263fa784acaaefe3bd543531c6036c04590ed1185b821f32c849cb45daa15cc2b8591d,0xa1607ccb01a03d97518461f1da17fa409203c9f22d720ca44,0xac06994dfd1f318ab7994e10f94815ff6a5746764f8912df59ebdce4efb738,0x34c91d238155f261dd91c7aeaacd6c39cb1b27c61f2,0x1d35bfaaefc94cc40a3711ad841ad38c0952b61b0dd35a9802bfb11a2be8768aa210d2be15323aac89365ad2cc6867c8fb57ef47aa5da1f4c3e61d,0x1bc05dd52a8e51,0x3a6bc40aa56efc94a548da5a977209aac37f58d0dfb6d49ce47a32088f5bfab22eeb01f336627c6aff57c882040eaf7,0x14692380fc4d7642eaa7d1a9595409568c7cea95b4b5de2ab0e075d4debd8d0e051deb64c750b02508a8429434021d26fd09f4afd579482acad2078f5b5b18d9206b2492247c024990147a9d61bc8b4abfedfe2fea1ef5c5f4e22de,0xa54127c95b46d35a9ac0cc2601afef5c85fe0a956054fa10d46dd659165965acab9294f15c0cce12cc6516c06c8cf7d1d4a9f9f3ed18e4e8f930a184af0a2e44eae4d9bbda5b6eecfb0caba686ee0b89b2f5bf044c82e7f33ebb2b93809123ba124c80ae35bf18e2b64a349b367ff3fb28cb46d,0x72ccfea322d10dd6228e,0xda30fc8db31de288ab259679f23465b446782b8ed0460d8726c952e69714647fdd2c5fc2ba5ad34f7f664223,0x1747e2134e58ee42d5a44cf520ead25192962d46,0x6d00ac66419e4186ce8c7f597e16cd82274855794443bc7f0b0b9873419300dc557a43bf,0x2678633b4674e6856303c8428d39685400ee9b251a4a363fe1fd6fe371293e17513dfa7928929e2223,0x15094841d24a1b3c61436c6d88674662134e595d33d484641f885283c8377eb464a363fadc4b59b,0x2b402fa5155d22b3d5afa85d424a22,0xa4e1243a618025a3dfd4d19b09ad76a761d7,0x369133c319dd2085ac393a3f109214b12c84e2ec5eeb1ad669a8da67,0x72cd96b322d10d74a50d90ae5a8bf7212b4bda52b494b17f0b895a9ecd4,0x25945b35c668c8d4663bda01580c67,0x2a24c046cd0beb9561dfaf4a8a2647a1239e993ae4090bd57a427469286e5a32d4d9b1dc56746085fb2f752e2c6afeb0823f9e8db59ba9f13e082626c,0x72cd96b322e7f64312169096fd6962cd4,0x22e849c13e20b7b4a72935bede959c3c81904af76133c6659f2d3635a58bb19acae24a243882d08cd4,0x2b532133aee8a2647ad532637ec5006493fb6a765f4cab36807714b7a5d65985d2da2a30538ec48e40c3b595e8bb59b,0x242390cc86e435698,0x23b343d5670d0b05b76a3a16b165eeb91108dd5e4f8756e2199e7866b27116a43921bda56fd5fd7b4b,0x12c3d871d3d5a0df584ba8e3b39acf6ce2ec850dc433e76ca85e8,0x370dcb3ae968211e15d7188af075a4041d1b2ca0ae8b393a0e8fb784,0x155715bb4031be6b7aaa9568bec4ccd3832d00378d25049cf62e88bb2169fd56227f2ec071022ed706d5cc7a2dfe062b7d43df592,0x1a7013f17ad4514ccaad289c74230c680637d4f05f6588b4cd68f68cd172440d6fb4c3fa9fcafe339e9964c38192,0x1d3a36bcfd43e557758cdc086662b15afc74630cacf54624423de16f5db0bf74b87f65181fc2771,0x6864e9ca669d06886ba5286c8887bd76ccb517ee43f21e90eb5bed314907f0b869be2cec,0x28792252ddab42692a765871d3cb5bad05d90a1a4f8c433e76c7b82ba0597acbd45e8,0x68ccaf0d325de9ff751dda63a3767d764,0x1aaf3a4590666ddf49a485e600e2c3e1dc7cae841d3ba7dd2540ba0c9888c02229633c8945bd176041d1b3686ffb180ddded1d784,0xaeb17ada66aa53f8d75c74264e9cf4c38192,0x1bbd6459c14d19]
def reason11 : Array Nat := #[0x1aaf38359067541f2a162cba775333319e451a639f8489c5bd76c3b897ee44d46928693f2d30feca36d4f89f026c,0x3503cb59d073fb229912488e43bb4ab4bc6905c91767f63869be2db8,0xddee43fb44,0x2569df6b9b6a3146a3751842c26771d81b595c3344870ab6b07665fb0a848ac79f22a90f65b2d315a2,0x229e6b3c891a32f9d,0x6abcdb76419a4999068c,0x61c522991348ba8d39688d23f8c9f026c,0xc8a5c2adb6633c8be45b469c0b48b079f22acb656a5c722b7cb3c691fe2fe3,0x45bd228a66b76f2d72301d3c8b645818391565b2d30fec,0x556e99d315c012e115aa64c5744a00c927f68ea9d4b3fd3180b7b67a941a780ba5b44fea7ced38ec48e40c3b138a8bad6f,0x16d59f1c76009ed3ad271e17b45bbcb386aff96d,0x34ecba5afd98216b4ba66d3710f3d3da3184299953a6cbc8cf2c8fec76a4f95ab177b756b59da2429ec5214372b6405,0x2e891d6ad3b42c3f7df9a2db0df96eccc8ece1c63e5ba70f20ce14bbcb1afda9d93e55e7e4319f147ad7d987cc3d95b,0x541f0e3a6652841122de91ae13a468ed41e78e9c306eafc8633e0a1b8862478a3d9e73e32f3925e463232cb64832b4947d,0x1ab69e3a8c880f184ed3947c3bc43dd8fdd2785eaa71ad1a8d58bace5554eb66832ed074ee44423,0x2af6cb7ed395e6e9a44f22451240b4,0xa80d404e851d9b644be2b635b0adc146d8887438f264707886b3c8deb4b48c69913e341f4646d85698846407,0x144addf082aa3b,0x1d08e9db11123ad9fe5be41375891c9e21acf237ad2bb2a9194787116fbc84795fd07d191cfc0ec73ed66295dbeeb4735bda9f59b,13635,14147,14197,14691,84922363,84930564,15182,84897784,80515068,72765421,15069,68562933,79761400,13478,84021240,15105,81268732,96931825,82276348,13436,98529249,84979707,71094257,93294564,13422,80031739,84037627,93835260,15145,74665953,13455,13486,80064508,79015932,80211964,13633,74526695,98684897,70840324,13419,70610919,93589487,79794178,13479,84029442,78589948,78442492,79212540,88674284,88764401,98701281,98439137,13851,84840447,98447340,79343612,96956401,14607,13469,75886567,0x9bf1ff8ffa,13425,81121276,79532027,77606917,13415,84045828,13733,79810556,78860284,98375231,13498,13399,97333227,85815275,13856,13412,13916,13683,13672,13420,13398,77361126,72454149,77385702,77615109,84848639,72577021,13634,83898366,15165,85831660,14183,81727468,68849644,95612908,96194540,93802470,96186348,98496481,91361265,91434979,93581294,13405,74944481,70127612,15140,15127,97882097]
def reason12 : Array Nat := #[93114365,75460577,96309233,69545963,80662524,81596412,78688252,96620529,14624,98432857,98365425,13933,77352934,71897062,78221308,15173,71110641,96612337,96628721,89354225,84684780,89280492,96325628,80474108,72445957,72568829,15131,85938177,93286371,93761505,87076842,93245437,97079276,84062203,87699441,96940017,96301041,13400,98299873,15078,74911719,13684,95719402,13907,84660203,84627434,0xa17d19168b9250c1e50762ccb7c90d0a8856c2eb4814781f2,0x1b402afb7ed97072897e2e3cb755188ed10f4879,0xa29d191a7396b52d2b4e307b49414f69f971,0x22e996b26b93169a6b48a32117368b4070c165b2b53aad58b14afa769eb9a0d0e066ea5dcb61470a2696bb215903972da78ff5b3769a93fc8ef4f0d4669034519a81f2,0xadd70c12a4d0916506132662f8498a491b50c8ab87ca012da968b2072e52a3941c8ef4f0d46,0x1453a32cfc8d79d39cb5ab2f24a582ddff0bb28ec9c4b4c60f77c,0x1d08e9db1112dc941c9fc87127ba0065be412788,0xe22148328e951325192f2745b86848b283099330ef6491b50c8ab87f28b2dd6b3cb6e5a32a3da78ff5b3769a93fc8edadf59b,0x1b3fa8f01592837648f24169242cb83a1ee54879,0x9f09af978791d0eea147776183a8f2eb0eafd74dc9d6bcd679f190e1602b00c909a42b3f2df9475db9d4c13a7502d8305740b2f517a0bcf2de945ca0e4ff27b93bc9e5cfd971,0x64802de94c4a2b685561ad09dcce48690,0x22de783c98247f23d,0xc9b2f0d8a7,0x3599dc3162eb4e3a4180a8307c02de,0x1acbcb2514f272bc58b8a53632848c4b925c728a5ea5239414a0f2fee9bed3b2e2cbacf5b6a3bf8dfbd5ef2e61f1,0x52e62fa91e8b7800b1f8,0x5758bd851b364575a5fd,0x2d77c3f225482b76e70be9b2d21bf457ee196d732e76cb359d47a2de,0x699468ed3848e95fc3a45168f8c4e4c43a404b4eef8a3b5134ba07752836cb359c7c02de,0x2aad2b60bbdb58aaa55e0ece5ce4ee95f696d4a84b2621d20253d3f94d2b66c5c691b258cf6b100a3dac25e2c1262e294de22b6a4089974ba4ad3b2e66abc28daced05972e5d76a3bf8941d652d37a57691b4519d5973,0x1264c7b6536c7ed0c2fd982126c8f73046e99887da45a765cd786a0056b2d371eb9f2bab74a8d14ae44f8c4da1f1,0x1acbc92a54830193b229d19ba7ab3f28faadb4a8,0x16086972e998879765ad09981dc8f6ca6e8024b61f0cbae5d526c9e9a92ed3b1ecda3b562ab778a74fde1a801889aca65c5a241f1,0x17448eb569da1645b4a2b4b974c1fbefceb5d96eccce21f4df69d91f8b7a53b401c274bb65d9b479f1efe37f21f1,0x325516f4a7a514e0cb1c30c185ec42,0x6d172687312081034822180c9d9af9a7a05a59faadb4a8,0x5d303f7070c90680e87d,0x8fddd3188b44cb6b30cb6b9,0xa29dcc48206be69e9034822b3f52d32dca2d5134b9e5e4e8bb4ecbc65e0d961f18b7a53ad15136d8edacf2ee6cd8b99cf0499977cba9d61bfa0c0e5d1cfd971,0x1764d1e1d2b2d12804984755bfb453a2a8b13295564d772832603300ca32507bcf6409ee0ee6690114e95844c161,0x15553a56c70aac301ef3f28b77e4a61d65acf2f4cb96d4c1132ac9208b7c26208b9708eab7f72e0968ca32507970ad09dccd20d6f,0x77ed9707289ce87a287d,0x1453c9bb4f8c7967d5238c3dbfc97b52d2b4e09fcbadad8e7eaf997aed565632f3dfd8e8c6042df045ed501132acbd54a2e507bf7d2bd5888f81f2,0x2aad5552af8ad82f03318ed25eec7967d2c5cc3dbfc97b53ad5f32f5daacbcec063a816f822e5c011996f5eaa5162e4dfc9424a001f2,0xcb24ff5be89390ca2d8178cd2d55ba56b2b1979b46e53cd91ccf4f5d1f35af94c6d581132831726fe6f1788c,0x32e49588f9941b4e26c8af5291c5fd,0x1943cbda47f4eb,0x378d186bbaf2a68c2331a1754ad7ac1f3293b7f92fb1da4bea5372f997c47aef19b55979ed537efa786903452af57ad,0xac02515255a03e5b653c3d16fe346d9f563897e5e336a72de,0x2a574754b9e51d93894f4f5eb5f298dab561012788c,0x57b0af808f364691c5fd,0x14cce5da5acab410660e657358f2b631e5bf9881176b6a5b2c73a57c1db87692ffa5dcbdb4e329bcbad5ed90b3e3c1986247523a8,0x2eca24e07f65f418b08f36470605fd,0x6b328c53f135db11b2d62c5de36b463e6580a95e51d76e7034ae0749bf4,0xbb2a51d47870629387ccd9857fabca60569d9049db877a3b404c4c06600d9bd38ca6e5fcd6797ec7aef18d6b95b65c89132f3bc4d5ed9d557a,0x8ea1c1928a92aac0a80f96d94f0f45bf8d1b67d58e260778c6b5cadb6a7b54,0xcc1246d698,0x746446e929cf81a33b856e09b0d9ae9bcdac61cd061b57d58b72c9ee32c,0x2de694583119927edbb98b8c08ada693ad71ed1246d5c8e8d58bb30694a3b1aa9f6a0b40eff711f25a92ccc1711d593,0x542f29f934da89a32d9cdacda864b4db350928789e4c295be52f6b964f7,0x12be65ddacb5c4645cc225a328b7635a8aa9ed9fabad5f2892cca0444a0e4f6d4f0426d6a555790,0x32526ff0f4654cef26fb338e4b4d49,0x51a48da49cb0a49e52bbb2de525c936a369c0ec17624b4929d33d757b85308ebfc0b348973b5629bc5608c06b65538330ac2d25129ad8734186ac686a41b1966bf4a09517984ed6a51b978,0xeff8c2256a,0x15f6af697ca3db536535548f3d798652ee480eccc2de9f87acd95,0xd9f14aad12257d32e568e919eb9846b14d3c0448b7a61b28a8dce8ce7c673eae264b8406c5d985bb1aa9f58ec2537d99da733d2ccc26507b5ab52530311d176,0x48deb92b18641524892149ca2ee92a6963294c3b6b8c5eb504a35aa1b5b,0x290c48cba7e4c794f,0xe8a18d8b14388d35262130f756ba7acb06c13174c3b6b2eeaddd681f2f75b16cc65eab26cca,0xae474196a6987d8c12cb5989874a52a9ec5eb504a35a9fb5b,0x4ca7565a44a5a09f246976393e9a575bd,0x52a88d8dea3be1663474acb1c44b1d4d4234a44e98264e,0x1b53359b29ed2a,0xb166628286989cc572a3312bc6ca2a623bffdac909a54ceeaaa8553ed41a07cbdb6e9a68d95ad865eb660cca,0x1dafbc0e535316bb9cc4a61d629946b4dab63b5e,0x16b34c4dbcc702,0x331398a993aedf28b98c4c5e535275a4ccc58863bff77558a72f6d36ad8c9e64b7593,0xc9d6d1246892339f1acb598698b22e633bffb14da95a9fb5b,0x56c2b79c2ba9e88132945b197c6b1aa3920422511228a241e5a851921b7945ed7076cb9ed25e9fd17197c6c822c66344f7756ba82cb17393de1e6ae71791c494b522edb4b,0x2d9598547b5b75474cbecc6e6342ba987335ef204c8,0x283a3f123136c15a394534d113b7b6204291af6a3d46caa9302374c0cbd45d9d26cca,0x3b60a50a2d122b499044cc74966b916abcac973d31c94a53aaa9fa4bac751d148797d98dca0e634e93a4038be7bf3d7b9c9e44efb7381600aea61ccd7b5253025a9176,0x28a745c13416db552455963295e80e2f8a8c4d096a2,78600567,0xcf6663ec80be0a89946e4d2,0x3a1f63831e0afad33a2f9a19629a2803619fa642d669906d86d44d1a6cee5f36803b4c49f00297eb83a5ed8c9ad9b4b,0xa632597a1b92dd3518259a324d3a2c14968a,0x3696a6a2a7582d9a3,0x67ce613c99aa75836c1760d132a6489516cd4c8c4bf2a862b93ce4dbb0aa6c13223dad5abca183eb154bb72ce1fc5c58956a0b382cf958ec4a36eb0c33226b66d8f803b62,0x1306ed809e726d48aba4e7af5af737d5fb0a4095,0x1b623834cdfa4e,0x6d50a449eb99bf8053054b94fb4ca797f]
def reason13 : Array Nat := #[0x77fda7ec3e52714896a848c5a99acd5be9944a2a64f6a7b54cc982373226c870031252648bb13e4960ec76abd6f49e64d2,0x9fab4e866c9526c7a8d587c515982d454287,0x6d2d4d454762597824f964008cc7b02191ebdaa380589492d2460962ecb,0x15332a457d4bda5f48f6843ca441ebdaa14d256be013162b1c2ec6d449694963e248c5dc896026e,0x5756bc15de2a387a83d1,0x3bd425ba5ce58c8d84aa61fc5c4d95996e1ba4943b11822839416a0a95a4a91d9aaa65514f9e7dbbf2a6a4cb18f0c70995ba2948ea279954a2a982c5962b9d4cc9c286994da9ed533266abcc96a9f58ec4a046e644d6c6b0ed8c768d90e004a372f0d2f,0x1554620256949987dcf9cc26c789fca5751b7841a6a562a95ee49c3fe231b2a2706ade141a95a80abf0ec5dd44fa5c0b55ec773d89976d930b78949916d8ef2b790,0x2c5d9e9363049ed5969c2956cf8d12,0xb1c6ceae9ea001e69a6332f945d1c9b3f97c98d5e4697b59b,0x548ecfd98e8f5a58c089879c91e5482e34d235744e729488e6d713169b4101b176b1d474cbeccc5ab2d5725789b44d933096a4b1d17b5944c0b4925472467505962edb7393de1e68efa6963291799a622b7997cb46507795715de46d4b978,0xacf56a6c8559f95faadc46a489d305a669a646422e6d16e4708399417316a94be8c7d2cc965acc53357379a5c1d345174b4c69efd748d8850d283e1c29844269530102aa0d1ba40370db84d196e0e5ef123b30,0x13c735be664c2b6ce4aab6ca2e3dabb53c12ccd4,0xa8aed552b3513c9b6cf8c0cbaab7e347c5076fbcf8eb305e1615b7da6692836c84ccdadf788a6c143698597ecc04ac72ff4d7,0x514e8b85cc2d72ab559740717c2b1aa375cd9e5f6c2683b515259b3997c1da624f50383a68a531aa8b797946d2f5aa159b,0x71308bbd4025f6b3198293ae14b6cd3deabdd516665978,0x2aad55549bcc2956e258a46258d4c1ac56262f162e26ca841cca0b981e88c9d488a43cc1daa666f9385cddd55bf1a3e283b7df305335d40e5cef2fb62,0x28bb93ad26658d8986a534e4964a541d8ae49719338cc1daa666f4a5ad9660b6ccd90d40d516985790,0x5364ac8c404ad34f958a45e6262f17499c46365747ad4ad4055f8762b82d1e12c84e3b0e99cca3a94b5b2cc16d99b21981abde5ce665790,0x69884fc77d4cea665b67633999ad4b305171ed5dbded19,0x1dafb79aee6da6,0x76bf773381993ee9b33c93a9952b67689a4291a04d933bbcc6612e79bfd4dbea0b8060c4a60623a4b784616c654a2eccc9,0x14ba4a2e594919ab5cfb4ff47fb3881950b1b74d6d3566517664fb54ccf64eb5b3b44d2148d026c99de6169852a37635542aebbfdb4fd6c711d25bc230b632a5176,78608759,0x40d6d3333fb20cd0a57b,0x174d101d12969374f8f55786bab5db2db91928b8c37b20eaa4b5bd6dd2bd01c5f12d491287ed340a4dd20a67f2a394593e2ab6641d41bbe9d8d6a268db67aaead9c31cda6887f27b00b0c1010f986bcc0a41c5d984db3d2fe4b3305c4745dab4d77d,0x16d358cd361bd33086c209338999a093da5780a404af01330928db51d302f33a08db434e093cce0,0x2610a4e3a465695b3d1c93e1c284fc54e55fa6858999a08257809984c494b16f33b6a,0xb64e5689147495ed6f56499745cf5cc22c776384d0ed5d79a9a0829330d33ac495e65993b68,0x3a8377d4d1313273d399cd06675332db3ed9711d4e4,0xb0d985cc344d8369808f3446fb18415196da048b6ea6824f695e0ec3809592b55a62f1454c2946d6285c2d95a60492e2ecd49,0x225d63f5d2dab3794308517268d2bbac554eb12a3b09a2e265b75341cc34ceaf20d12,0x77fda75,0x88d4464cfd1ee29b29aaa479ebcd207ac2186ff69fad5128a48c5306b66e0d6d368e709d347b53811e68989908dcd0667d33abcbd30258aecb,0x2c5860e2ae74f949b9a4b0464db84cba5e94ef28610a2e4d1ab1553ac4a8ec268aec9ac75e69b74d5c13433c0e7f341cc366176c4d12,0x13f569d0cdb2a4945491f63c754641d1a8ce1a75,0xb64e5694a1044ca0d229499,0x515658d641a29d17664f,0x8f564a0bc35d5aee98b186f,0x15f3af697d63d6523935669d78d69a2acd4883d9b544d32514e92ac7dd38c283c89a5d6cf09d34aa4dcd26d4f344b573b22b1d79a1141cfc23734199f6616f2fb65,0x359796504d1d3e8a772fa06d03482522639da8013edbba4d3e5469b8764edb2aa1b6bd413549a6d8910673326d15b5e,0x29b84c5a66c970bb35d5af098b64ff4b9cb19cbe04c9a85a2e594433136bab4268e9f4b7834024844c73b6cc6ee85e1e034cea51d82a9993b22aa16a0db5f00c5c2d95e02c9e64b7b5e,0x1238aecd756bc457de89a69a9924c5a6e1cbf68b92b10a4098407118ba69b04d3448b4d466a155e99e49d52336892343ab5d3f59423c39d36637742f08ae780db6c76455436d7c03e02c96c5b9593,0x334c7494f5cc1f35266f9265cf1598e036db28f12ab92dde65995b68,0xaaa9572d5c60e3161822262936aab4c2982dc261325d935c8127b566f296aad3fd576eab79b8f68ec0104d909a9340655158ac4ad56cbc3987a5fde5a97ba6d,0x3a40952492946280e,0x2b6e5db5c84850e9aaa917c6b1ae87d08556880e8941e4a24ad2657e17e232517168b9aab1e68036369aa3596640e9fb575000d076a2e0386db6db8939a9661f12559b,0x9fea4d00b4b3f6fa1cc206f699b5eee4e6814512287159b2a6b3cf626ad2c69a612be6a8e9f7494a8c898ec975004e5d274009eb9a0d0e16aae03ca2e4ff27bc49cd49cfd598cc3ed632ff59b,0xaab4ad982d5552acf7882ec52588147aca4727f935669d78d94536a14983d910da91023735769a5aa07c334c31d52149dc4af12689b44d93547495ab9d91983d3fd576eab79b9a93406551a5815ce26af2fc05,0x6b32e601e482cdb2681d6bbcad0b174af93f20690460e11fbba26f6a89cc560f502443b6754cf626b135769a4b1a6984af9aa3a4ad5d983e03b6426a4e7eacc661f6b197f,94745433,0x648b359,0x64f9359,0x6523359,0x6583359,0x651f359,0x6585359,0x6527359,0x65a535a,0x8a7e6c135a,0x654735b,94778204,95204193,95220579,94671716,0x49f924ba74cf90a9e54e,0x307983c4fb41ef36911010b53359da95bd22f310de66e091501884240f84d9842f361bce37671fd2a1d42f022b4cd3e,0x34c199e246c5c736a06210903e13666ec909a542b8ce0449c6d3e039,0x70ab5cf4d0ade26b92c85b3dac29a5b64,0x54f324cb5867fd7a54d2,0x15ba662f3152709b6ad58a0f36cb0fd146876b5aa9d8734a681a0299d12b31235102437c251a338942b99e9d03f5296abdb6de5316748fcc7e525f92a34f2d0736b9b34d8e6c335e9acca20664cd4,0x76e42eccc43736e6ab2159062736e35d66f866326cc7289ae70264bbb70c4ddac25212c5938ae317293e2,0x195bdd11a829b5d410d397224b3a65cad1b9a09795535744c72a0d1ade3c65adba92d4dbe6dd7a29ac8b1e58ac86,0x16e6cb43252566006b4cdcb37a194082e1516a87d1a098c4b92bb944c96a372e1908cd5f40b80339b86dcef47361bce4d6649ec86,0x22ecdb96621bccdcdb9aac87139b71e04edd36e0728c4de29b34598c9b34d726b3271,0x1926d6da4cb5b39384dc8e4d5b59b30b526cb271,0x30d1869316ad40c7768cb705ab224f676de3c65adba6d4496a6e6c709b8edcef473649b14d7c5a37a4,0x9f977a56656e6cad0b3aa8cd1a59904e626c869c345ab225d95dcf8ce7cc7795d4a528ed2b0944b38e4b51b970cb35423357d02e00ce6e8c709b8cdbaf473629b0de926b524f,0x6dbb29293d15557d66a0bced901650b19b9d60626cd7a5,0x2b115911aa6516b1d17c9f96513376c0ea7e8a0f375db9a9e54cb07c9b34d7e6bd2d595ede824e34a8,0x76e42eccc4373411528a9bb03f6e2abd227e4dde6ebb71e04edd36e00f6adae26f14d645cd16632b6f271,0x27e31764946f43b741be373887408ab99502cd417155e731fce4789b24a9a66b6adf09b34d926b379fbcf49e6989270,0x61c10dd9ad4b38661756,0xcde66f125a6dd4deb6eb271,0xa1821cac6795d5999b9b2b40614aaa4b54c4b32605a1c2e1970833542459329bdedd6f4735d9adcd6a49e039,0xc96a302dba9b74d9ef482d6,0x405cd3c042cdf26fb36e,0x1a60ccf26cc91816f8b79b2cd71064909a542432d42f022d3ecd3,0x49f936cdbbaa00671286298b3a6c3e1cd1f98fca4bf8065b4d0ed6a953bcfb34f11d28ec9bfd12b3135d0939863f0215b5211b8925540a5e0500ca6fdb769b0cd7ef4b288,0x2641ad9d3908db86bdbc38911d88e99432e46d6325ea4d4a15a3328416c4e026ff37e9b34d6e6b2d4f,0x389c6014d71643b64,0x2a714f960266ec5079af49e965135993edcea4e19ff,0x1cc5aff75133839c1587f6f221f3509a83038527068831810d381db78ce250b080bd052a2ac240405014e6b6b2aa20135c78140329bf6dda6bf359,0x269924ac97a935285adac969b7553f9c24e066fd5b7,0x6507385,0x2d6adbe2b5a59f5cf4cb148254b28cb0fab8ea2816d291d04b31204672eedec791b7a1e2c99c062000adc4d8e6b998f,0xcabad614d29382c62c0c4fc,0x1cc5ab7f513388560941e70eac59520d065314510aa053a5198f6cfbd04b31204672eedec766e1992d39ae8d43c8dbd4924062000adc4d7b31e039,0x98418cf2cdd8407af3212bfa62246f4996a6b51b4e94f4a76dbec96af32df00520b985c8095171ce240636b2,0x8f46542dfe0f7ca36d6324ebb1944713ae0d9454a1e4a924969e5a0e7156b2,0xedf09f9b776b52c771395cf4d4ab615ad51455fd13b3ef412961c8f348e341bde49af02189e955034781538b0a6ca3254f298a356deb8177a5,0x97ee93d276044ce1a70b5b547538666cdb56,0xb12add62546aea9d8c2349c52a8ec1df4639955364251ad12259e65f6f138d9c5edf670a24e94cde8af499909acca52a9f29c47ced4a52d278,0x476155bbca1904c215b32664e39b2128d689665f6f138d9c5a9cb6fa091016d6e26b79909aca3e76a4d1994b49e05c22de,0x55e6e9edb6abd0bd15b8,0x39ee9c2d0c5d253646014d714f764a,0x1957d6f2b6a7e66dbde9ef4d38bacfc90ed6577f,0x1a74c8a074f3826b5587d509806601510445421fda66e0381dc0d248b658c405ffe064e176ed79c,0x14c5a67d5705079c9dc217d6601053d0c77009ad17448fb6f62ec96004ee58925cb202ca16336061d1f03b81a620e06702e6bd7a5,0x19484b158e0c7f5fecaa57a41831d3c8a35073949c9ede4c04229300d0c7701c0eade70375176b2,0x2beb2cfaab9554ac19c426629c050727e4e085d12d61d1cab2c3f4412b6a2a514e8b510f988cc4579db202c66e743a7706ca2a4af65d17849125199549cace42b7989ebd39245b2c620e0656d26cb3639afcd7af4b270,0x7316bfdd44ce5b6f26233116dbe4af28c1d9ce56b7989ebd3e27e7175b7,94802839,94868375,94974871,0x650f397,0x1dc0ce6f02114e9cd4aa9ae138b953944713b2499c2de8ef4998f,0x15b3d0ecabe2f39c8cb228aae916d7e1555092a4caecab64e1b77c031e48f1a18f9cdb4f810d39722ce281c4928d2ff87fc8a8d90e058b466b9359,0x16b56df1508a65539ade16cf43b2fae274be5b81c530ecc13539d9cd87007d40c39cbce166d0e196f84d9af39359,0x4891269b514e2cbdd977db6daca55525a,0x39793f149a951660a543a9954d83db106daf261b5a394546e6ec739f9ccce6272f6a76ce080c4026399c5ce166d17a3bce663e5554bf,0x324dadb4996b672709cf1e42b6b3a09cdcd985a9365,0x941e74335e,0xe9ca7449a7a700ba27385f4c4ec90e47d59c934b4ce55bb810c84e6e4bcb9cb5d4e6a7176b2,0x93f27473a1,0x64973a4,93082533,0x65533a6,0x1c42620d6a93a7adce57655b39b041ce5c8b38a07124a35b216b2]
def reason14 : Array Nat := #[0x658b29063831fd7a54515ba50ed6b553b2fa8680be989d1d9826a7513a79d21120bdd7189cdca281873979c2e279be15b7,0xca86d6324e1e8b7f9a8d3a99cdce5c3df5b7,0x654d3aa,0x65553aa,0x651b3aa,0x673f3aa,0x8f46757397,95655848,97130408,0x98e6f51368,95672232,95680424,94950318,94581680,84784049,0x880e76535f,92672947,92853172,0x846676b3ad,0xb19e76d3a6,84800439,0x8f5a771397,92664761,92844986,0xb836777366,0xbb1677f364,0x65153c1,0x9faa787398,0xc95a787398,83620804,83841989,0x33489e34ef67795b8,83850183,88437704,88404938,0xba4a797364,0x1523cf2e77d3b5,0x15224f2e76b3af,0x935679b3c2,0x334e9e7cf3a7993c99e04ef276b3a49cbce2e6cf35b]
def reasonRead (i : Nat) : Nat := ((if i < 896 then (if i < 384 then (if i < 128 then reason0 else (if i < 256 then reason1 else reason2)) else (if i < 640 then (if i < 512 then reason3 else reason4) else (if i < 768 then reason5 else reason6))) else (if i < 1408 then (if i < 1152 then (if i < 1024 then reason7 else reason8) else (if i < 1280 then reason9 else reason10)) else (if i < 1664 then (if i < 1536 then reason11 else reason12) else (if i < 1792 then reason13 else reason14))))).getD (i % 128) 0
def pair0 : Array Nat := #[0x15c6ae398beec647ba3d990ac703f01f7d23090c63832056fab83513a8ad21891c630317d8e0c801d9a95988ac466543299954ca4,0x1763b189808ebe49fa50d3189906313b1c9cac8a64a32549f2ec753329a477851a6b2bab98c4c675bf2e01ad4c866b33ab98e0c77,0x153329a8fc27df5892c553189911f294ad6fcead6383b2d05282f62231211dc8f461230a9940c94650b25192ae2d610bb095caae8,0x149fa508fa4d8e6113085d84e43579abd1902c70436a1b9900d665792be527ee79716b8419e6c223e81f650a885a63831f95e6af6,0x1649b271938e33646b24469adea67930886a0e43513a8a5d84e2a696308183cec1721b439a10e30619b0b928093f714b47971ab8f,0x149fb9dd1508a771534b1d82d0964db24d840c1e760b90da12e30579ba815cae9771838a528493f721b425c60d1e579ba6da3cd1d,0x1622b11d44ee8c5092881d86c255b0ad9065ae002643b0d84ac2717db8a5888c4e27b93215caaec68530895e8af3514a89db82332,0x16b7bed1554aae477a3b85c6f8c47a367128293f6ce0b8d8bec60679b3c984e7b9684b42185ec315c7ae34a829425edaf75a14cf3,0x163131a1fcefe62703f998cec62635b59486c6a674d8cb5c00fec6e3bfac8a2fe1514289d8c4c6b286bb0dc64d6f5d62eb984ee32,0x168cc0d8a56ffb7f1bf851f7001270bf991ec8f763131a9906c70439bffd5d0ae57f5bf9940b0033533fedfccfe17659389fd4fe7,0x15c02df99aadbc7f63fad0e4fff7f33f8d7b6bdc271bb298c6c646b93fa98e2c7251328f1624b1447c23d98e4d1c6de3fb06b4d72,0x1243bf85758bad3fe1fe884ceb043721b4ff47fc4a1a4fdfd6fe747b39a55f2af227e13e1acec5f6300a798fcd65632346d85ec30,0x114f3465408a02741bfb1456a2763cb1c11f28f64862461914c71763359d8c0d19453a2add8e4e17f63f991ed0807579381fd8fe7,0x13fd9fe9000ffe16c0b5d8d0c6247b39ac15451b886bb19404a0428dc008a34ff8765318da34e01700bfb1a38e035052831404e83,0x1946c9690dae50982c5d945666e437a1b5b24feb21b17b234917617182590e086d4a1994915658b16b8b596fceae7f5bfa85ad176,0x19f14f81718b9d6304f7a7bae6d50628295e4af85792bf912c891532a9f5718b9264331c18c524b33721be6652aa48649d64b5305,0x16144fd67e93f29f9cfc98453f161530918504ef9f7bb4580ec0d75ecfb927ce73532aa318d13eb64a3285718b95650cfa58d73e4,0x19f4d0168093f16a21f599074017584f8dacec8c6434f811ec8f82288fec11e52d57b2bcd7013fa642cfe5414a10646359d3169ad,0x1691508185cc33648507584aec3a09b0f28373f1715b84281b418a0bd059a134145d5af18fa340ea06d0314caa79509286d281406,0x1699b47a860e10425213e82cdf1509286128142fa16d0aa85741ea1550a685141128538ad5e942757a508684742207a94f8212e2a,0x1a0b50a189f4365fe51051df3f6a0c505d8b343f51450f95d93f06fb351a82d4239fe155159aad161230a09dee3c144122dc55417,0x1679d06e7e342d490a4e2879446679d035841416105950475ee3c6fa34785f0e2764a4fc99e540da20d042848e7ea14d0a0a83424,0x116c0b59926c9a286d0f28a144f59ead001222e116b3e7d86ac2e9f937a9b3944c16e0b627ed449588ac60358ce40299519440a12,0x1638d1c944ea2866ad1c68e14601f2d1b98cf469a195165a7900d4c8a63086d4632869401cc6fe91afbf85914fe329640128b3458,0x1a42520d8e1482631d205d5f45d756cf8d67ab3f6a8353e7d5476680bab07a2eb03fd1ff879eeaf49f25696c2b639f695368e6e67,0x1374d1918f33f951328e11f349274fd001b7949021b221486cfe12a6d22cb6a54d640cf511f34876023af5a2850047b23e58c6ec9,0x15e7d239414a0e1998cc9848c2b6b7b450a004ce46a163a931472a4bd121a4a4e362fd258566fee1f2bf85915476757cf8e9193e3,0x15552ab67a4df9518a8989cb498501280d1ef4aba3514701554a71de5298a00ec968d528d44ca339f19b068ed4a2502528289149f,0x1438a1b45d00d6a5bb6490da8706a33351b254b1455a29d27f4b5a5a52bd1a48d42c752bc5d4e7da56d2c1acac6ba3937298c8c63,0x1307cf7514f4b4a5e52eceb72c4a5ac96d93ac936b38a7dbeb1d6a57a03da9ed462f6c011b254b83ef9fa9fd8fea436a1c6972ffb,0x1474a3b59013d963131b092a61c4862475622b1e748ca9270b3669b34d6592ac945c052ca6d1366633d312902df86dd530298125b,0x14d8a62c6bf3fe5352999888c4a5bd2dec6c2eaf490a49d81ec156b2b22d8e0c7d5d5af0192b4d39eb9b5d622b1a534a9994caa80,0x1a7c53dd9e74fa69eb9e5554aac1a4ba80fb67d0a0ad3da9e6e291a28d10fbe7eb4c5a6ccf827c46f536113169974c5a6ba7fc7f0,0x121136c55d1434a7eb8ae8673f168553cc4114faa18ba253cc9e067953cdc554f71a1bc9e9ef5023e81f504014faa80044584f4fc,0x1158d4aa7f8f6561bbac5242e711b1d37db655265fed1059dcd0aa84d48488351c03a15e1a154ee278929d855513a89537aa1b403,0x1a9ed4f18acc4443121a90c486b638321aa72f8c4c6a63124292e6f536d5622b1d173b7ce7ee4a8588ac8e862f716a3ba310d6d7d,0x1638b1cdd8f45fa1755128b945b272bf99756bb564f3fb686554019c515d888c4d1463f65b442e7633d151c58dea64ed4faa78e2c,0x163931c4a4d464a3ab5b160940019cb9a521891aaa7b7118cf3eb47d8ec1366361631516d91cc8f6b52fed7b4be2532aa051f9001,0x17fc3f869155665b0ad89624b1375f558c25eafe3fd1ffd8c9560403bfd690a26c0c9d191706b7d6b2d3416fab82474a3ad718b98,0x1abb55d299d3e317651c5fc8fe16a834f94caa8663152510a8857a04d228e1d46742a216691edbaa3b3761b76dba4f215497b4be7,0x1436a1bcfbe7e542a217471cfe146a963d0a8861a001c3a7c740027113849d8d0458bac45d3b40b3dfbfb8a0903642ca152864e9d,0x11970cb69908a0508bf867d5582ac1d605fd8fe1a4e295a92f58025789b10a88553ef9f9eafcd579e9380c65a02f42aa15293d49d,0x12803450792e87286c528760ead28ad604ff47fd9f5938927c948566ab411d28ea645b59621b497ac014128683a349fa50190cd6a,0x1174368a974fe1a968ba0fd07df453d65c5cc2e3486244c22665575836eeabadc968d3721a66db0171b3251aa8d2aba9411556aaa,0x16a7b4d92fc93f513d6b65c0df549fd6ae96f283ad5b5be4194b86b7c8327ce6718f4d6a1b374b7448a2845d20ac42a217cf807ca,0x199d35be546ec9631d6c9a32df615bccea9874be0238b8c7a32c6437d2fa982da666bca3651ace39ed9fc50e14be69981b27a4dc4,0x142ed0085d0e7ba7453998ad5cca72ba79718b911da0ece7f05e6685d3727bf3e34d82f4181ec142438fee70b5b75c62e71739359,0x11e73c881ce0df1a1b8a593341f1c13c88fba3301d9361caecd44a7ad04299ed193fd20128154089f7b1b18e1408a76d00d4194e2,0x11a68110a23519a1722fda62d1e4a0d0bd4caa729febcdebe55f1af85070a8d4dca0d50a114c8af469a34aa1342ca83d419aa66a4,0x17ae328599941aa165096862a4d622315a888e34087b45e886eb29fe16e681b51b1980cbc37742818750dc008002a8dd43135898b,0x16d1581689744ca1239d27ee465477512d2834067be3dddeeef5c60051059434ef3f99fdd2429337b1bd710c560006614e6a18ccd,0x161f511124cacb5d62f649f8c3eb07d111a114225552abe89c618a0939d9c3cd1e4312191b5a851425213985cfa0650d7c8c4e2de,0x119eba4d6ccb61aabcf8d8e1461757908dd613e15b0ada0326192a2f51b6c344eb5d72eb0d4269f5d5aed1ff95462a33fd49c3619,0x1a313ac15e4e98ab4d0268f0dd7622314144ca31a04d8fac7d48951328bc85f471a443f868ef45ea6b32f29cab045d5af0e8fd47d,0x157ed01eca6fe6b28a171d8d575147c0d9622b21a4acfe0d2c5e67fc3fc4b7148d0450d1066547ea49d1b4688e9f61730da8eccfb,0x1ac235814993d7a34520a8f557f264ba259c64871980cbacc402e2703b1aabf46f9f682ea916e5972d3fb101affb57f501dd41400,0x11ad51dd2429263e09f3695355fac3bf84f827cc7f8bfb1a295865c62e4c65d6626205202abae029f616e2cdc2fa6b8121d74f3df,0x19ed9fb5d954789ebcfb51db6767f0b51acfb4a9736d1a922b4a7736bfb27f6d3c800bfedfc2d1908cb5192189154c62635aef587,0x13ef9fa12b493e69b3352d24a3c1d1b3847ca627b480c32976e52044d274f827cf7293fa8e1c6523ef9f8059e4f947c521d054829,0x135e4a3651d2d2a57c95a9d72f54c5a68a5c23a7b4e4b79848c2c451a244746e9d307d33295012116f02245bce6d174b94aaa62e9,0x16384b16553290a193a7a6bf35c6cf4d4ed5b6ac9eeb9beb532cca614a9998f2586c84c694ab3d798d4c3a5552a69874aaa97f4bd,0x19ef9dd981ac070f907c50a8858486245d5e4b005d5aeca75938b9634a6e71f38c9aecd666b935b9b3cd9ab6935fa04cadc65b276,0x13be9799bb6d443ea1f40f9b5d4272b280ae2cf3190a44d8e0c854d1a62d122894505282d27c95c673357d36698b60bb0609cec7c,0x164e324ca7e04da7a342da78dd22a25774882978a7cd3d189cc442110f39d62e435d62ebcfbcd4bae331f1678b4d27cdb0d4cca68]
def pair1 : Array Nat := #[0x1a018d38682ddba1e30989e2464af991913169b661d30dc995508a1bd43ebded842ab57a1926c9b1a8540aa163302651322bcb6cf,0x16500a2288f4f361ab8aabc8c3c67333905f286871e389ea136ed22026717e82c52a094fdae96e95edb002dc8db4278b89c6b4e3c,0x13e81f60765704b81b52c7555321e7545ddc8646b7e91dea582d39f9d4dd098db5532a9c45b08f061c3478744e27a1a13dc34ed0a,0x1a9c30e67fe616a9d0b78fae7d0231a3c193ae344f02795424a17490a4b54caa7b70836d555eaaaa0c9802e097032fd8ec87dc864,0x1b1238b09c0c924f2a78030634471638ac688af0a92b8ac688de69fe154c9f826c0e8285c9ef5300475505c5750e1a894e4808539,0x1062108da9ed3e6265cad21891059eacf9d94d6faaa9768bb4d6f59facf67be79129680fc670e694c72632e32c7729c83307483a3,0x1179217885f56a3de1cb4a0a504a45a211707632277341aae156f405a02532098c6343758fbe7e3a432c0a9d84f8a46a02a8f0cfa,0x1645560a90b66766fb82582ec196b80fedacf580532a9d8688e0e04b8fec5dedbf3e41f02916e5a9fcb1b1adcd6c46955e5d61642,0x1a35183c766e851dea904f8975daa7b7e67fa75f738562559aacf53aa99559aace63859c0f8b75aa4db20921891bba935e04dcd5a,0x1a4a9636b2d59518c2bf9292d55234244cf807c63e01f2ccac057638d644a00b92a651db8a3c51c28e00d5554aab9f19cf2b1aa3e,0x149f2541138891174835cc1e568448a28c1aeafe61730dc44c225acfa1f9a334cd1dc364ad048df9fe19585d00abb461f98a0047c,0x1b4fb6e9a4b78e42ea1505c42de449a2467ce612ad65e2545ea262ff17f585957cad4b46aa9c5f45a02cf461a2e942a216d228d93,0x16cade9ab6ae19a2ad6e5622b1907a03ca69f6af764de6ad16e49a4b37d9778bab6cab525a34df7182364251b4c06dd56c2d42db3,0x19f1d01d9173e51af8122f6c407bda0d7d6f95cb6b653855d84f7605d3617394d23f08d7d9f13e39eb3abd3404cc4bd8d38bf75b5,0x114492309504a728553e41b77d0a6e042e9f15e43edd78cae23ce08557868320a829f8821c5741c082df2d1df7ca09f8494a9a0f7,0x1650db606863406a9d7e89744725fe548cf662d4b6a131c5fd7e2233db81a143601c1545e87a4f7beeba8ca3832da88df5adac109,0x1425dfda7ec3121fe54da8773fd477d4d29be4ba7005fc9a7a35aafb0ff1d87438673069ede200726454b1edef6cbf6dfb0692f67,0x116b3f201562e8b02129adb44cc490dc389921dca288828d32422b06d4a193741f435dc16ffd7fd679d0e2ff57f9bfc3e451dd6fe,0x1a2aba3dbaa4266e3d1950e700db0c58768a34106798012c37542273bf9aa2944eafcd144d4c4bab0abed2c2c4f07e7583cc0220a,0x148f3f8486363b3fd3be5ace29e4030d46e42357517d1d6b8747c6b7d3187a34eb4b2cfb5ae14e7b15d19466554d1afd742a96fe1,0x1a4c8d085e563a601d1e89c146228693de87a2f19ee5186e2cecdb24d1edff6fe168dd8e1ff6fed1b40bb031818b73b1131ff754d,0x1508d99191624fba4dd209644af02f8e6814547c3f3d9791a565b42ad96921906421c3abec7b63c58ed4cf08762857e501c492fe6,0x1b14595c9c773e28e56282b83c0886d9a28161266b2ba4694b48113009c89cb578b36561541f4a163c4f5066b57d9eb82e90c1666,0x148991a6d0afeb6cb5230f9786a47cddc6cb777000ad2bcf8d86918bd1c70d007e6b6d9fc9ec260a3cd1e11f83e51f33abc79e3b3,0x17578ee912a41642b5a45c6eff124b916a35d4b8bb60ef2eec30663e139e8aae8d015c6907663052c5d66696600149f61b29a9193,0x1341d2dab4e30130f0b79beb21d615de20778098a5bd6909f920c286c831285406a4a82069771ec65a3f84f8577661c61e5ad91ca,0x192dc5dad4925a3af047ed3527bb52d5645c62de6d7ca92b61176b5de242ba22e98f5bac2ad7889286d5ea7f32b549fda645d323e,0x19ad4d66d4c0450ff90019f81ef63fde7ef3d4c473e48f24a328bc4d5309b2133ebcc5aaed573329ebdaab12f336999cf7af2d305,0x15d3b1b11d4a566b3af627b67f2bd7302e7b491da65a83cffa7fa257a4607ca87e6082fd98d2ca622f32883fe48d9bfce2dab2265,0x1a0925d4facd44bde9f6e7b67ef45b2c90b76d46296b4f2f6e9b1416174011ed4662035be9aec0c607b04c6a2df0490a4e8fbe7ee,0x107733caa22db134cb3cc5f0db2b682bad78cbaba09b0d5bd4cf3bdf15d8410cf249fa5049769752851c4ebb47d619bb876826c37,0x1793b52061ce29076b5c105c829ae6aa8c764516251b8008766a60e194d06d46a6a0e3610664dc1a1d94d2a2ac53a081ee681254c,0x15b0ad971aed70a081ddc770a7e111b0013169b5a822baea38d70588ac9926693069a3478910db14ca2b88a4651c431219ad90ddb,0x1312b52e882602b849865afa7d71fa29c05c0de8c716385874c2e490a4c0610607a81b7a9682b3daf6b7a88445e8057181c35cd0b,0x1ae013f1756bb8a21aea140a65baa3a7427d64f91b124ec140a1b2919488a6853350da8493169951c4b6c9934c93c0495571d0dd2,0x1aad9e393c49e01a8a0188da9136b52dc9478a26047a8c53169a868d370927c95ea3b388eaa6d6c572ab9c2aa523b08af993daa6b,0x19f4320122e90cb25b4f03a47114c819567be6eca471bb98e0c8334e1a6d678b464b833fa91688559cb5a16c2b66c13ad79906b5b,0x142cb5c690cafea49b701ae291d42a2179906bcfbe29bcd624b39448a26d5e4aff44b35cc9e6ba734d1a64446ae83e09f3853ad19,0x1aa714527be73fc29b59c9f84fb532a9d27d0d666b2b1f8132a0f26629cae8a54e5c62e5b092d5d6b2b565756bb15edaffa90cafc,0x1c869ff6938a4c9eb947c93a917b183178fbe7e1566ab494cca679ff1fb87caa4c6fab51a82496e88835183e8d6ac2baa1144ca3e,0x130e17ba33691f487b69d7ecc8363cb46e91c64408db51a7c65e115d35bc572d6f1b0a57879edf5ae43564a3e51e569ab34a3c51d,0x19e9a9330f68cda6bb448f8edac174a16ab426932f597a58d0d1a015b4f87a2dfabbc1f1c74ee0a1d3abc0cce56249598aca14504,0x19e9367eb46d349239f8ab1e6141e8a912f0e89217225f8f70d6fab81e38be0a3130815a4fbe7e242fa153106b56171b329148891,0x1cd253609874df2643a25d5d3e3c4fe6454caa8bcc52f4a882bce925b18b31ad705c8ae32abadc3ad993f13169a4cc0b5bed46d39,0x127bd0e4978eb1a885431a154fa0cdd40ea113f761e53fb16f4f7649d079d3740baecd0443e34d76ac3ab43e54ea9f6cfe17374c6,0x1574509895751aa1ad4b2fd14ff47ab99aa53522a0ad116a02f494e654795df426bf2d48a826f51111d406dcef4fa76bd0ea2d425,0x1a18ba4edfefaea9cd4daff8fa164a54dedd19e9c6f51248eeec3a2539d1bd54dc61d53f9d8d44865053bf1acf78414392d84552e,0x154d4ffd4535196e955228ad525196d1628acf27a92b8b1c414cd7c0c005fcd456793d4958a2eb8a9c3edabef5271a6b8f28814f3,0x11fbbb26abb4803df3fb6c5ef11aad50028c2fe6a3bd1eeaaeff1c823f85fe2fedb15bfac6a2eafb15550436d54baa951d2a98fe1,0x19f642502274899f5d1ae916e55a193a7ce4956c2263a618d53e483451bc6f4fe1c193a768f548e2a7522722306c177b951fd6fe1,0x1a4e3a2724efecb9e55f15fb4caa474f8eab0ea857c53249f34d9ab642b7458eb0a4451ed2c33ed5f951ea91f4d7a45b95914ce5e,0x10a856057033d854acf9cdb54d41add1dd8b2ebf72b3fae938e8ba45c371420eb0508d2868bb46d286bb1a9ab3d76353f8f25b0ca,0x170e3fb5a68e6b47d443c76755c76b3f86ce510fb29400693b54c78b3f85d2d588ac3d5327db1069f6c40eaf4ec93b9d606b0afe3,0x1595d1d2b1959168cd15c0974ae76355907a8ea91953f85d2b5880b5400958d587b3bd63c3dafe167cbb467af3f81da3ac2002ffc,0x1b49d5af0eb4886edbfb0c54ffbbbcd6791f51b0acfb94811159a43dd6710011768bb40116e743ba5b39494414f1b2c4fb45bb593,0x1d3bca210f9002d1bd354c05431aacd66f10b20daca38e41413d3aaa4f954913d71ef3f9e93b4a843b3ffdd094a842fd00aab71c7,0x13f6ca2c5af4b0ac1cc39dd554fc48d64db21307023caaa51b3058bb53911d3297a71cad65c12de951cbce7bb2981e7d5c6d00e95,0x1bceca2a55d288945c9eed5f332d424a345c7176c454cfad151766664aa9aaf335671d3024e12946b04c7b2fd4bd0db4a2c2c52b4,0x1180ce424ed4a8d454a0298b2c8b2fc9a878d282d44514731d259d43caa6b693639bacdbabad25d9b74da0fc72d034f4dba95124c,0x12ab5b4d8a3a9ad4ce2f9a596d1b64e2e6a035e2278db327ed5d9679d7633575ba5dbdaf12215bb58bd6e90bb7ac6a3493ab73392,0x14c5e74edcd6f0624dbaf19d9cfafc578abc57e45dadb1db696e3b6ddf82dbf5d3d50db668719c1b6adf5ce596d8c606a759397d4,0x126663aae178e91365c3282b70a6875c292616082fde392c058d36665b573bb602c69e348fe96f5af56344d498cdc6857fb3ad5fc,0x11995c80a6da0ea37e04d46d62d4896b4eaa16294c5d89ac2f61d19c63f4ae3620b0c585ca656fad6263d6df980bcf9602aa7b610,0x15efe8c6c915d7279e485a3962f3e1e8867d97361bde0ddad771da0059190bd645b20e0b57d7640a04dca06b5724b91d8dea95636]
def pair2 : Array Nat := #[0x1402d9e9d27b25c21e4fcc33804d915efeebf717b39dcec9c1668a3b6c593c1641d1dec497797a961a5cc5a67930689e4b05f3743,0x16bdda12b41694d32eceea5b68f3e165611a594a1de61c4ff7953486e976edf9252c7e52502b76f3ff5b162a376abb55d194a767c,0x1756ed772f3a7d6e0de3f4f769dba056b36a378ab4f5a66f15974d3cda6d34d5d1b4be5a710587a449e9b8ce36889f1da545bd777,0x12a36e7b6ffb7ec505e9f325a8b9c2de88a7da86bd0de82d61b6eaaede6e69f6ae92d6601b21b696a9623ed4f7926c85e4ef27792,0x1b3a6f657b3bae]
def pairRead (i : Nat) : Nat := ((if i < 64 then pair0 else (if i < 128 then pair1 else pair2))).getD (i % 64) 0
def unroll (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x <= 1 then [] else (x % (2^w)) :: unroll w n (x / (2^w))
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n+1, t, tail =>
    if t < 5072 then t :: tail else
    let k := t - 5072
    let p := pairRead (k / 16) >>> (26 * (k % 16))
    expand n (p % 8192) (expand n ((p >>> 13) % 8192) tail)
def db (i : Nat) := unroll 11 22 (litRead i)
def hints (i : Nat) := (unroll 13 71 (reasonRead (i - 3241))).foldr (expand 6) []
def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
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
def slice3241 : PLift (Slice 3241 3265) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3265 : PLift (Slice 3265 3289) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3289 : PLift (Slice 3289 3313) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3313 : PLift (Slice 3313 3337) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3337 : PLift (Slice 3337 3361) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3361 : PLift (Slice 3361 3385) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3385 : PLift (Slice 3385 3409) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3409 : PLift (Slice 3409 3433) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3433 : PLift (Slice 3433 3457) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3457 : PLift (Slice 3457 3481) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3481 : PLift (Slice 3481 3505) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3505 : PLift (Slice 3505 3529) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3529 : PLift (Slice 3529 3553) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3553 : PLift (Slice 3553 3577) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3577 : PLift (Slice 3577 3601) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3601 : PLift (Slice 3601 3625) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3625 : PLift (Slice 3625 3649) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3649 : PLift (Slice 3649 3673) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3673 : PLift (Slice 3673 3697) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3697 : PLift (Slice 3697 3721) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3721 : PLift (Slice 3721 3745) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3745 : PLift (Slice 3745 3769) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3769 : PLift (Slice 3769 3793) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3793 : PLift (Slice 3793 3817) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3817 : PLift (Slice 3817 3841) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3841 : PLift (Slice 3841 3865) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3865 : PLift (Slice 3865 3889) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3889 : PLift (Slice 3889 3913) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3913 : PLift (Slice 3913 3937) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3937 : PLift (Slice 3937 3961) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3961 : PLift (Slice 3961 3985) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3985 : PLift (Slice 3985 4009) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4009 : PLift (Slice 4009 4033) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4033 : PLift (Slice 4033 4057) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4057 : PLift (Slice 4057 4081) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4081 : PLift (Slice 4081 4105) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4105 : PLift (Slice 4105 4129) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4129 : PLift (Slice 4129 4153) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4153 : PLift (Slice 4153 4177) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4177 : PLift (Slice 4177 4201) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4201 : PLift (Slice 4201 4225) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4225 : PLift (Slice 4225 4249) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4249 : PLift (Slice 4249 4273) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4273 : PLift (Slice 4273 4297) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4297 : PLift (Slice 4297 4321) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4321 : PLift (Slice 4321 4345) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4345 : PLift (Slice 4345 4369) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4369 : PLift (Slice 4369 4393) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4393 : PLift (Slice 4393 4417) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4417 : PLift (Slice 4417 4441) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4441 : PLift (Slice 4441 4465) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4465 : PLift (Slice 4465 4489) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4489 : PLift (Slice 4489 4513) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4513 : PLift (Slice 4513 4537) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4537 : PLift (Slice 4537 4561) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4561 : PLift (Slice 4561 4585) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4585 : PLift (Slice 4585 4609) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4609 : PLift (Slice 4609 4633) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4633 : PLift (Slice 4633 4657) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4657 : PLift (Slice 4657 4681) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4681 : PLift (Slice 4681 4705) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4705 : PLift (Slice 4705 4729) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4729 : PLift (Slice 4729 4753) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4753 : PLift (Slice 4753 4777) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4777 : PLift (Slice 4777 4801) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4801 : PLift (Slice 4801 4825) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4825 : PLift (Slice 4825 4849) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4849 : PLift (Slice 4849 4873) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4873 : PLift (Slice 4873 4897) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4897 : PLift (Slice 4897 4921) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4921 : PLift (Slice 4921 4945) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4945 : PLift (Slice 4945 4969) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4969 : PLift (Slice 4969 4993) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4993 : PLift (Slice 4993 5017) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5017 : PLift (Slice 5017 5041) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5041 : PLift (Slice 5041 5065) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5065 : PLift (Slice 5065 5073) := ⟨sliceOfCheck (n := 8) (by decide +kernel)⟩
theorem span3241to3289 : Slice 3241 3289 := joinSlices slice3241.down slice3265.down
theorem span3289to3337 : Slice 3289 3337 := joinSlices slice3289.down slice3313.down
theorem span3337to3385 : Slice 3337 3385 := joinSlices slice3337.down slice3361.down
theorem span3385to3433 : Slice 3385 3433 := joinSlices slice3385.down slice3409.down
theorem span3433to3481 : Slice 3433 3481 := joinSlices slice3433.down slice3457.down
theorem span3481to3529 : Slice 3481 3529 := joinSlices slice3481.down slice3505.down
theorem span3529to3577 : Slice 3529 3577 := joinSlices slice3529.down slice3553.down
theorem span3577to3625 : Slice 3577 3625 := joinSlices slice3577.down slice3601.down
theorem span3625to3673 : Slice 3625 3673 := joinSlices slice3625.down slice3649.down
theorem span3673to3721 : Slice 3673 3721 := joinSlices slice3673.down slice3697.down
theorem span3721to3769 : Slice 3721 3769 := joinSlices slice3721.down slice3745.down
theorem span3769to3817 : Slice 3769 3817 := joinSlices slice3769.down slice3793.down
theorem span3817to3865 : Slice 3817 3865 := joinSlices slice3817.down slice3841.down
theorem span3865to3913 : Slice 3865 3913 := joinSlices slice3865.down slice3889.down
theorem span3913to3961 : Slice 3913 3961 := joinSlices slice3913.down slice3937.down
theorem span3961to4009 : Slice 3961 4009 := joinSlices slice3961.down slice3985.down
theorem span4009to4057 : Slice 4009 4057 := joinSlices slice4009.down slice4033.down
theorem span4057to4105 : Slice 4057 4105 := joinSlices slice4057.down slice4081.down
theorem span4105to4153 : Slice 4105 4153 := joinSlices slice4105.down slice4129.down
theorem span4153to4201 : Slice 4153 4201 := joinSlices slice4153.down slice4177.down
theorem span4201to4249 : Slice 4201 4249 := joinSlices slice4201.down slice4225.down
theorem span4249to4297 : Slice 4249 4297 := joinSlices slice4249.down slice4273.down
theorem span4297to4345 : Slice 4297 4345 := joinSlices slice4297.down slice4321.down
theorem span4345to4393 : Slice 4345 4393 := joinSlices slice4345.down slice4369.down
theorem span4393to4441 : Slice 4393 4441 := joinSlices slice4393.down slice4417.down
theorem span4441to4489 : Slice 4441 4489 := joinSlices slice4441.down slice4465.down
theorem span4489to4537 : Slice 4489 4537 := joinSlices slice4489.down slice4513.down
theorem span4537to4585 : Slice 4537 4585 := joinSlices slice4537.down slice4561.down
theorem span4585to4633 : Slice 4585 4633 := joinSlices slice4585.down slice4609.down
theorem span4633to4681 : Slice 4633 4681 := joinSlices slice4633.down slice4657.down
theorem span4681to4729 : Slice 4681 4729 := joinSlices slice4681.down slice4705.down
theorem span4729to4777 : Slice 4729 4777 := joinSlices slice4729.down slice4753.down
theorem span4777to4825 : Slice 4777 4825 := joinSlices slice4777.down slice4801.down
theorem span4825to4873 : Slice 4825 4873 := joinSlices slice4825.down slice4849.down
theorem span4873to4921 : Slice 4873 4921 := joinSlices slice4873.down slice4897.down
theorem span4921to4969 : Slice 4921 4969 := joinSlices slice4921.down slice4945.down
theorem span4969to5017 : Slice 4969 5017 := joinSlices slice4969.down slice4993.down
theorem span5017to5065 : Slice 5017 5065 := joinSlices slice5017.down slice5041.down
theorem span3241to3337 : Slice 3241 3337 := joinSlices span3241to3289 span3289to3337
theorem span3337to3433 : Slice 3337 3433 := joinSlices span3337to3385 span3385to3433
theorem span3433to3529 : Slice 3433 3529 := joinSlices span3433to3481 span3481to3529
theorem span3529to3625 : Slice 3529 3625 := joinSlices span3529to3577 span3577to3625
theorem span3625to3721 : Slice 3625 3721 := joinSlices span3625to3673 span3673to3721
theorem span3721to3817 : Slice 3721 3817 := joinSlices span3721to3769 span3769to3817
theorem span3817to3913 : Slice 3817 3913 := joinSlices span3817to3865 span3865to3913
theorem span3913to4009 : Slice 3913 4009 := joinSlices span3913to3961 span3961to4009
theorem span4009to4105 : Slice 4009 4105 := joinSlices span4009to4057 span4057to4105
theorem span4105to4201 : Slice 4105 4201 := joinSlices span4105to4153 span4153to4201
theorem span4201to4297 : Slice 4201 4297 := joinSlices span4201to4249 span4249to4297
theorem span4297to4393 : Slice 4297 4393 := joinSlices span4297to4345 span4345to4393
theorem span4393to4489 : Slice 4393 4489 := joinSlices span4393to4441 span4441to4489
theorem span4489to4585 : Slice 4489 4585 := joinSlices span4489to4537 span4537to4585
theorem span4585to4681 : Slice 4585 4681 := joinSlices span4585to4633 span4633to4681
theorem span4681to4777 : Slice 4681 4777 := joinSlices span4681to4729 span4729to4777
theorem span4777to4873 : Slice 4777 4873 := joinSlices span4777to4825 span4825to4873
theorem span4873to4969 : Slice 4873 4969 := joinSlices span4873to4921 span4921to4969
theorem span4969to5065 : Slice 4969 5065 := joinSlices span4969to5017 span5017to5065
theorem span3241to3433 : Slice 3241 3433 := joinSlices span3241to3337 span3337to3433
theorem span3433to3625 : Slice 3433 3625 := joinSlices span3433to3529 span3529to3625
theorem span3625to3817 : Slice 3625 3817 := joinSlices span3625to3721 span3721to3817
theorem span3817to4009 : Slice 3817 4009 := joinSlices span3817to3913 span3913to4009
theorem span4009to4201 : Slice 4009 4201 := joinSlices span4009to4105 span4105to4201
theorem span4201to4393 : Slice 4201 4393 := joinSlices span4201to4297 span4297to4393
theorem span4393to4585 : Slice 4393 4585 := joinSlices span4393to4489 span4489to4585
theorem span4585to4777 : Slice 4585 4777 := joinSlices span4585to4681 span4681to4777
theorem span4777to4969 : Slice 4777 4969 := joinSlices span4777to4873 span4873to4969
theorem span4969to5073 : Slice 4969 5073 := joinSlices span4969to5065 slice5065.down
theorem span3241to3625 : Slice 3241 3625 := joinSlices span3241to3433 span3433to3625
theorem span3625to4009 : Slice 3625 4009 := joinSlices span3625to3817 span3817to4009
theorem span4009to4393 : Slice 4009 4393 := joinSlices span4009to4201 span4201to4393
theorem span4393to4777 : Slice 4393 4777 := joinSlices span4393to4585 span4585to4777
theorem span4777to5073 : Slice 4777 5073 := joinSlices span4777to4969 span4969to5073
theorem span3241to4009 : Slice 3241 4009 := joinSlices span3241to3625 span3625to4009
theorem span4009to4777 : Slice 4009 4777 := joinSlices span4009to4393 span4393to4777
theorem span3241to4777 : Slice 3241 4777 := joinSlices span3241to4009 span4009to4777
theorem span3241to5073 : Slice 3241 5073 := joinSlices span3241to4777 span4777to5073
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 3241 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 5072) hop inputs (fun i lo hi => span3241to5073 i lo (by omega)) 5072 (by decide)
  have he : db 5072 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof

namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,23,25,28,35,36,37,38,39,41,44,52,53,54,57,60,69,70,73,74,76,86,87,89,92,103,124,156,171,291,292,293,294,295,296,297,298,300,301,308,309,310,311,312,313,314,316,325,326,327,328,329,330,332,333,342,343,344,345,346,348,350,359,360,362,376,394,412,413,427,461,564,565,566,567,568,569,570,571,572,573,574,581,582,583,584,585,586,587,588,589,590,598,599,600,601,602,603,604,605,606,615,616,617,618,619,620,632,633,634,635,636,649,650,651,652,653,666,667,668,669,670,683,717,718,734,837,838,839,840,841,842,843,844,845,846,847,854,855,856,857,858,859,860,861,862,863,871,872,873,874,875,876,877,888,889,890,891,892,893,905,906,908,909,911,922,923,924,925,926,927,939,941,956,957,973,974,975,990,991,1007,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1127,1128,1129,1130,1131,1132,1133,1144,1145,1146,1147,1148,1149,1150,1161,1162,1163,1164,1165,1166,1178,1179,1180,1181,1182,1183,1195,1196,1197,1212,1213,1229,1230,1231,1246,1247,1263,1383,1384,1385,1386,1387,1388,1389,1390,1400,1401,1402,1403,1404,1405,1406,1417,1418,1419,1420,1421,1434,1435,1436,1437,1438,1439,1451,1452,1453,1455,1468,1469,1470,1471,1485,1486,1487,1502,1503,1519,1656,1657,1658,1659,1660,1661,1662,1673,1674,1675,1676,1677,1690,1691,1692,1693,1694,1695,1707,1708,1709,1710,1724,1725,1726,1727,1741,1742,1758,1759,1775,1929,1930,1931,1932,1933,1934,1946,1947,1948,1949,1950,1951,1963,1964,1965,1966,1980,1981,1982,1983,1997,1998,1999,2014,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2223,2236,2237,2238,2253,2254,2255,2270,2271,2287,2475,2476,2477,2478,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4357,4358,4361,4364,4374,4377,4380,4381,4393,4394,4395,4396,4397,4398,4409,4412,4413,4414,4415,4428,4429,4430,4431,4444,4445,4446,4447,4461,4476,4477,4478,4479,4494,4495,4510,4511,4613,4614,4615,4616,4617,4618,4620,4630,4631,4632,4633,4634,4636,4647,4648,4649,4650,4651,4652,4653,4654,4664,4665,4666,4667,4668,4669,4670,4683,4684,4685,4686,4699,4700,4701,4702,4703,4716,4717,4718,4719,4731,4733,4734,4735,4749,4750,4751,4766,4767,4869,4870,4871,4872,4873,4874,4876,4886,4887,4888,4889,4890,4892,4903,4904,4905,4906,4907,4908,4909,4910,4920,4921,4922,4923,4924,4925,4926,4939,4940,4941,4942,4955,4956,4957,4958,4959,4972,4973,4974,4975,4987,4989,4990,4991,5005,5006,5007,5022,5023,5125,5126,5129,5132,5142,5145,5148,5149,5161,5162,5163,5164,5165,5166,5177,5180,5181,5182,5183,5196,5197,5198,5199,5212,5213,5214,5215,5229,5244,5245,5246,5247,5262,5263,5278,5279]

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
  by_cases a : v % 2 = 1 <;> by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),false),((6,7,9),false),((6,8,9),false),((4,5,6),true),((8,10,11),false),((11,12,13),true),((10,11,12),false)]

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
def ck0 : PLift (SourceSlice 0 96) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck96 : PLift (SourceSlice 96 192) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck192 : PLift (SourceSlice 192 288) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck288 : PLift (SourceSlice 288 384) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck384 : PLift (SourceSlice 384 480) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck480 : PLift (SourceSlice 480 576) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck576 : PLift (SourceSlice 576 672) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck672 : PLift (SourceSlice 672 768) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck768 : PLift (SourceSlice 768 864) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck864 : PLift (SourceSlice 864 960) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck960 : PLift (SourceSlice 960 1056) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1056 : PLift (SourceSlice 1056 1152) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1152 : PLift (SourceSlice 1152 1248) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1248 : PLift (SourceSlice 1248 1344) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1344 : PLift (SourceSlice 1344 1440) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1440 : PLift (SourceSlice 1440 1536) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1536 : PLift (SourceSlice 1536 1632) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1632 : PLift (SourceSlice 1632 1728) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1728 : PLift (SourceSlice 1728 1824) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1824 : PLift (SourceSlice 1824 1920) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck1920 : PLift (SourceSlice 1920 2016) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2016 : PLift (SourceSlice 2016 2112) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2112 : PLift (SourceSlice 2112 2208) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2208 : PLift (SourceSlice 2208 2304) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2304 : PLift (SourceSlice 2304 2400) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2400 : PLift (SourceSlice 2400 2496) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2496 : PLift (SourceSlice 2496 2592) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2592 : PLift (SourceSlice 2592 2688) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2688 : PLift (SourceSlice 2688 2784) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2784 : PLift (SourceSlice 2784 2880) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2880 : PLift (SourceSlice 2880 2976) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck2976 : PLift (SourceSlice 2976 3072) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck3072 : PLift (SourceSlice 3072 3168) := ⟨sourceChecked (n := 96) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck3168 : PLift (SourceSlice 3168 3241) := ⟨sourceChecked (n := 73) (by decide +kernel)⟩
theorem src0to192 : SourceSlice 0 192 := sourceJoin ck0.down ck96.down
theorem src192to384 : SourceSlice 192 384 := sourceJoin ck192.down ck288.down
theorem src384to576 : SourceSlice 384 576 := sourceJoin ck384.down ck480.down
theorem src576to768 : SourceSlice 576 768 := sourceJoin ck576.down ck672.down
theorem src768to960 : SourceSlice 768 960 := sourceJoin ck768.down ck864.down
theorem src960to1152 : SourceSlice 960 1152 := sourceJoin ck960.down ck1056.down
theorem src1152to1344 : SourceSlice 1152 1344 := sourceJoin ck1152.down ck1248.down
theorem src1344to1536 : SourceSlice 1344 1536 := sourceJoin ck1344.down ck1440.down
theorem src1536to1728 : SourceSlice 1536 1728 := sourceJoin ck1536.down ck1632.down
theorem src1728to1920 : SourceSlice 1728 1920 := sourceJoin ck1728.down ck1824.down
theorem src1920to2112 : SourceSlice 1920 2112 := sourceJoin ck1920.down ck2016.down
theorem src2112to2304 : SourceSlice 2112 2304 := sourceJoin ck2112.down ck2208.down
theorem src2304to2496 : SourceSlice 2304 2496 := sourceJoin ck2304.down ck2400.down
theorem src2496to2688 : SourceSlice 2496 2688 := sourceJoin ck2496.down ck2592.down
theorem src2688to2880 : SourceSlice 2688 2880 := sourceJoin ck2688.down ck2784.down
theorem src2880to3072 : SourceSlice 2880 3072 := sourceJoin ck2880.down ck2976.down
theorem src3072to3241 : SourceSlice 3072 3241 := sourceJoin ck3072.down ck3168.down
theorem src0to384 : SourceSlice 0 384 := sourceJoin src0to192 src192to384
theorem src384to768 : SourceSlice 384 768 := sourceJoin src384to576 src576to768
theorem src768to1152 : SourceSlice 768 1152 := sourceJoin src768to960 src960to1152
theorem src1152to1536 : SourceSlice 1152 1536 := sourceJoin src1152to1344 src1344to1536
theorem src1536to1920 : SourceSlice 1536 1920 := sourceJoin src1536to1728 src1728to1920
theorem src1920to2304 : SourceSlice 1920 2304 := sourceJoin src1920to2112 src2112to2304
theorem src2304to2688 : SourceSlice 2304 2688 := sourceJoin src2304to2496 src2496to2688
theorem src2688to3072 : SourceSlice 2688 3072 := sourceJoin src2688to2880 src2880to3072
theorem src0to768 : SourceSlice 0 768 := sourceJoin src0to384 src384to768
theorem src768to1536 : SourceSlice 768 1536 := sourceJoin src768to1152 src1152to1536
theorem src1536to2304 : SourceSlice 1536 2304 := sourceJoin src1536to1920 src1920to2304
theorem src2304to3072 : SourceSlice 2304 3072 := sourceJoin src2304to2688 src2688to3072
theorem src0to1536 : SourceSlice 0 1536 := sourceJoin src0to768 src768to1536
theorem src1536to3072 : SourceSlice 1536 3072 := sourceJoin src1536to2304 src2304to3072
theorem src0to3072 : SourceSlice 0 3072 := sourceJoin src0to1536 src1536to3072
theorem src0to3241 : SourceSlice 0 3241 := sourceJoin src0to3072 src3072to3241
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h) (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun j hj => sourceSound hp hn hu (src0to3241 j (Nat.zero_le j) hj)
end W93Geom

namespace W250Bridge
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

abbrev Mono (g : Coloring) (t : Bool) (n : Nat) : Prop :=
  ∃ S : Finset Point, S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t

abbrev Chain (g : Coloring) (S : Finset Point) (t : Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
    (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t

abbrev Joined (g : Coloring) (n m : Nat) : Prop :=
  ∃ lo hi : Point, ∃ A B : Finset Point,
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    Chain g A false ∧ Chain g B true ∧ A.card = n ∧ B.card = m

theorem outcomeToJoined (g : Coloring) (hp : Packet g)
    (no5 : ¬ Mono g true 5) (no6 : ¬ Mono g false 6) (outcome : Outcome g) :
    Joined g 4 4 ∨ Joined g 5 3 := by
  rcases outcome with h | h | h | h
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

end W250Bridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch h7
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbase
  obtain ⟨h5, h6⟩ := hbranch
  apply W250Bridge.outcomeToJoined g hp no5 no6
  apply W93Geom.finiteOutcome g hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
