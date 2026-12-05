import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Credit: @tharunekam. Finite H1 of @paulogeyer's reduction (upstream PR 168678).
   The abstract 17-point theorem is due to Szekeres and Peters (2006). This is a kernel
   certificate for the specified 16-point step. The geometric clause rules are reused
   from W40. The W93 H3 replay and adapter are reused with the H1 signs and independent trace. -/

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
def lit0 : Array Nat := #[413452,265996,1350697,1051468,1087372,4289065,288652,1126953,486668,273676,1392169,1084492,147327180,1572940,1179724,1283625,1180492,1481548,1547452,329628,404668,1285404,306460,1215836,1441884,419260,4669532,501180,5657180,6904412,2071858,1138590,1744178,1187742,34551198,4800626,1758622,138345310,4640477662,34747828,7225470,7361150,146135678,4713876694,147444310,4491579606,140499542,592398829,5456228,20777261,20794669,5131364,5721188,7501357,5721444,1442660,149741613,1448356,1448352,7554148,23408905,975204101,604441865,5267461]
def lit1 : Array Nat := #[673249029,604990729,605491465,19400822533,1704822,152290166,152231985,7685238,7692662,4890043126,154393440,617312525,5522528,7750752,140500320,621220209,622818673,20064411791,21312845,21304633,630976889,7890509,7821433,138991669,7956025,159045685,32079161,139716337,658943762603,5158481624,161152358,161341272,5164774374,5171066072,5175260888,161735768,649035253,21162422037,21187589113,21179201301,21229537045,664502549,21380532221,669221373,692498555135,693304942843,21800952067,5531781864,173007208,5535980264,5544365800,173269864,5548560616,173401192,22262358319,23234440073,23234446161,727158153,727683465,730303825,23402228561,578682970503,769272275351,327936]
def lit2 : Array Nat := #[401810,1855744,1298834,1857664,1299474,1857670,1299460,304384,458898,1430784,1872018,1432576,1872530,149603922,4787309010,1168256,500242,1446784,37433874,1449600,1694336,37485184,1415936,1891072,7563328,37583744,4810379968,37617152,4814574784,150595136,1742086,1183876,1463558,37695620,5851206,150792772,5851202,4831343814,7620164,31210725843,1201030,1757700,37778310,1315332,5261636,5261646,36174470,36157060,37812870,37795460,37845766,151315780,4846035908,36273030,37911430,4850230724,1777158,151710788,152094292,1807234,1790484,38073218,38056468,1825410]
def lit3 : Array Nat := #[36386452,38107778,38090388,1841922,1923842,152495444,38206338,36535810,38239746,153085506,4902664386,146525721,146663961,36812430,38581902,36862728,1940232,248039624,4946689486,36928392,38697864,4953001160,38731272,4955079118,155051592,38828826,4741168618,37092250,38927898,148631189,5016322559,1334288,5326928,5326922,1203856,1973904,7817058,7891792,7817570,144692560,158061904,158127714,4638413008,145156450,158526562,20298505125,1810058,7161712,1990282,159041392,31831325,7296330,145549168,159180656,636730709,7366730,8022090,159307376,256421578,5103980746,5108175562,5108183754,5112370378,5112378570]
def lit4 : Array Nat := #[841884199,20517364263,149458132,149472980,5397844,4742484,4739412,1042433905,6708820,5856852,8216404,4734883540,1060020791,20869751359,883925583,21004001871,4803414,153659862,501804,4869206,2002796,8011057,1220512,36388630,189308652,41402134,5305311468,165733206,5988694,5313704684,41547948,41531670,6578221,167043438,5345165806,146984302,167169390,6644269,36780334,167371309,41826606,41926432,167960928,21523239729,168086880,168288817,42055968,168943740,21615564673,42301628,5412520571,5431378567,170321025,170779189,5462852243,18796955449,22034958137,22051753785,689673529,5531806974,691209533,173002878,173003134,692012429]
def lit5 : Array Nat := #[5544391422,692781373,695681417,22261484425,22295042953,699072833,22387283777,22412450701,22513111809,22513156865,22529891073,722835661523,711434641,23025853187,23093093139,726091013,23234562821,23268111109,727686405,23368774473,730832201,731357513,735026585,735551897,769276076903,771960497007,24459316133,1889026,1888642,1888644,1365506,4352592,39450114,157794882,157733712,157733720,475778,466960,1921666,1904656,1924226,1907984,1924224,1907978,1382018,1102992,39515778,158057282,37844738,158199362,158199374,1121282,158330690,158254160,158254192,37910914,1398672,158455106,39647746,5074651842,5072554960,39664272,158909772,158909784]
def lit6 : Array Nat := #[1413764,483340,1938052,39759884,1940868,1940864,1431172,492684,1955460,39793804,1957380,159176524,1957394,1971972,7886916,7886926,5104015556,159434316,159434352,1841540,39909764,5108210372,159576140,39942660,5112405188,7957572,39959180,254353092,254353130,5120794820,5118697932,153340585,153475753,38384536,8022872,256453080,256453104,5148061144,1856650,1169024,2020490,4682048,258552778,4682066,258552794,38631168,1185536,151598272,151598286,154594122,5166937792,260650954,260650992,38697344,1464704,187250880,5169035722,187250910,38730240,2054656,262748864,5173230538,161868864,40450698]
def lit7 : Array Nat := #[5179522240,155184448,162000192,5183717056,38827794,2070290,264847566,162327386,5194204144,5200495826,5200495838,38992270,40761742,39025166,1874588,163312206,163312234,8351054,266948814,5227762140,34169447407,39189022,41024030,5250832094,164228190,5255026910,673180378095,674254250975,5280195306,4538952,165397064,4805446,4801862,19207433,1416328,486662,502920,1219846,503176,4871750,503220,4871794,5718856,1971270,5915464,165598278,1482248,5929041,662396173,152563272,165795912,5303244742,21221876759,4616008,152618054,5981254,5981766,23927229,7361864,166057288,5313731272,5317921480,5315824582,5315829190]
def lit8 : Array Nat := #[166126676,933569527,235897847,1659956,1433012,7424884,7424844,4478578,4479090,17916185,1676468,41809076,38483378,41841972,1578418,6311282,5361971698,4543824,1595908,1135504,6383701,1135542,371076,1874308,1874564,1874572,41957030,7558736,5376652996,7556688,30226713,377988,1905796,168085328,1906692,42022672,7626781,1299716,42071300,42055056,42072836,168218448,216599748,42104964,5393419972,42205068,6837878,7689846,7688566,30754073,4215381,169202773,42284470,5414405846,169405977,287884,42398860,7751526,42398348,1937830,1937810,1070348,42431756,42415526]
def lit9 : Array Nat := #[169732428,169656678,5435362508,170317337,6968349,170775581,42677650,21876057143,171170646,21909840951,21927142463,183436359,688611721,22035571811,5515232327,172279945,689649033,1973762,31270177,1972738,7818785,7890981,1954744,372354,1990274,1989250,1989272,378754,2004866,173197345,2004994,173202465,2005000,5202754,173400898,43350786,205815585,173525570,43382914,43417346,5557010114,8092197,8093221,2023320,5567486456,173986168,4218405,43528760,174184776,288664,2054040,2036282,2052760,2036154,2052744,2036126,175098456,175100504,43810584,5605237242,175233624,175891272,175887176,176015944]
def lit10 : Array Nat := #[176018504,39255816,44039944,5638807006,705636753,706194833,22598231175,5647196668,22631818367,20525461,709572913,22781672341,21311837,19929543517,179105329,4888877,716937517,5737366687,717436205,23000327359,719533361,23092176043,2071182,2072462,2072474,181587560,181659726,181588328,45447182,181715048,45480718,45512846,45595562,5836227803,2086938,2085530,45625770,2085532,45625760,45677338,45709466,182833754,45939484,183751516,735006013,45971612,183822176,183882844,5882075618,184279613,5898846188,5898854892,738701725,185003681,4613441,740779329,185122942,185190977,185190913,23721220929,741320001,23863828325,746016001,46953134]
def lit11 : Array Nat := #[188076654,188475718,188399946,188470086,188600902,188601414,6039362246,755976453,755985669,756508933,24241841471,24242431295,764367273,764374441,785386464623,39745792,41351424,159105600,165528128,5296978624,159236928,165659456,5301173440,159378752,165801280,5305368256,159505728,165928256,5309563072,159637056,166059584,5313757888,159768384,166190912,5317952704,233403584,233408192,5120816832,235501248,235505856,5330537152,160285296,160416624,30413448631,5139689444,167107952,143224804,143234020,572936053,160816752,167239280,160948080,5148079076,167370608,201946084,201955300,28904817,20625862409,25496945,581283593,816212849,18200841,18200845,645379441]
def lit12 : Array Nat := #[7101508,1775620,1775632,167821937,168021572,28699957,168022340,7174709,7174713,1147972,1413685,7226436,168088117,1807748,1807762,1185028,42071300,168225845,42072196,6585412,42105092,161996100,168682820,675226989,168806736,168885305,676270445,169005673,676026729,169069138,169202797,169143401,169410105,1442896,169591888,42401040,1234192,42431760,169667697,42432940,169659220,4226128,42464912,169991504,170382573,170323001,427282,42693906,170716177,170770770,42728082,170912337,171040082,171164524,684658001,5791316,171300972,685203833,685715793,686271825,686771577,4672533,641669397,22035189749]
def lit13 : Array Nat := #[6516757,5200917,160888565,172481557,691010837,7358016,1825676,7360576,1824652,7360622,7298585,271232,393740,1856384,1857536,1857544,43233422,170492364,173134144,43269772,289792,352908,43318272,43299468,43316608,43299212,1185536,43349760,43350144,413196,43367948,43383040,173659456,694637953,173794624,467886,43479982,173918536,174057070,173997081,173997305,1416238,4868633,43547694,174115353,174118512,43579182,174653177,363528,43711496,43692686,43711752,43693582,421262,43742984,43728270,43743624,372238,7495496,1873544,175030350,1873592,175243080,175231560]
def lit14 : Array Nat := #[175368008,427786,1890058,7553354,7553398,7626570,1907338,1907384,176144970,704579969,5640932554,176414582,176407414,187272156,176675190,176802936,176941944,708267393,177259141,8030493,147215133,177591837,711939357,712480029,22924382085,716934533,734922499655,5741790791,719281549,719535497,719561097,23033482045,23092242003,23150879549,1923102,7686494,7686466,7764545,7765057,7765061,4867649,45446558,181783134,45480094,45512990,182179166,45596576,182386245,1955202,45625760,1957122,45626912,1957126,1235074,1972354,1972610,7890465,1054978,1988866,1988226,7953041,182964802,183101250,45807034]
def lit15 : Array Nat := #[183228230,45840570,428166,45938822,183746886,45922850,45971718,183821398,45972102,184009286,23553189535,6972449,184280097,737086753,185007769,185191026,46300466,46332338,5934527218,46364338,185586290,185722738,23763287845,185846396,743678361,5955498748,745997657,23871923911,23989724879,24007517903,46955838,47019710,47118744,188465496,47102502,2004632,188530804,2005656,8022529,188731992,188727896,6037294068,188996141,755961133,757032237,757549313,757543169,24275166967,758882653,24300164957,779215890187,1743528,47774376,191087464,191355240,660015525,765921701,765931941,24543602479,24551835405,767504809,24585391969,24593934151,682848315247]
def lit16 : Array Nat := #[1807449,6512729,688340313,4722957,27332877,172214361,6844429,6844465,6114905,1869325,8209933,689651981,172553741,1972036,6903620,6904132,172882013,6904148,1595404,6374732,6374742,2001996,5325892,8275012,2072196,369548,360836,1610636,1741188,1611276,1742468,1611270,510724,43351820,173331012,4618308,8343116,8341068,173462340,210365380,173663308,5561257164,517524,173924445,43483030,6243412,7029844,7028820,28115249,4673117,43528596,43546886,174114638,1989396,174389332,174377300,169395296,698570033,377750,418208,43709334,1773984,43710870,1775392]
def lit17 : Array Nat := #[1775374,330528,174968150,175099478,175030624,175241814,5611594454,702220593,702220597,702754097,338702,175885638,43957006,175826997,176016966,44003974,43989646,1052268,176410220,44101804,176341045,176341049,176479797,5647353771,177267261,2000993,44351112,1487457,177592417,5403745,711399777,712724797,1053230,1170606,44628270,1187118,4808302,178773614,178774126,179105853,179098952,716928317,179425421,179500605,718219661,2022576,44956848,179821424,6639688,179884104,179880520,1514888,180084336,45006216,180083824,180013896,1717365,1347698,180474485,45103668,306610,45136562,273844,1793460]
def lit18 : Array Nat := #[180863553,1790004,45215926,7159929,724016449,45234100,28906853,7241317,1810338,1826488,7291000,29163845,45430456,181789797,45447450,181716824,181848184,181982072,181979512,729502997,729503045,1840674,182508053,1841570,1841562,45627160,45678370,45675554,4277858,182830690,731073813,182831714,731055381,45807162,1089338,45842234,733153605,24202565,733687109,183685720,45937818,183751241,45922876,45970074,45955736,183880269,184018522,4200777,184271433,46051388,184271437,184205337,46086076,184344209,184991870,185197649,185198161,185256062,185323601,185323553,741835089,185387390,741812561,185385342]
def lit19 : Array Nat := #[7431169,29715713,29715741,743645565,743639421,744172925,186435684,186503709,7489892,186632733,1874596,186632741,7498369,187023905,186958053,187023909,186957953,187819605,187945045,752316677,427036,1350246,1889308,1889436,7557737,47102480,7686748,7618918,1921692,1907366,7686661,7629353,171047516,4204905,188990057,47230992,188989957,188923945,756522345,47265680,758843757,759377261,189909741,31010197,190300681,7749781,190300717,7749745,262824,1954472,1953960,47755282,1953962,47755274,47789970,191159961,191489642,191883072,47953794,6140081856,6148471518,22690179331,25818609,710388209]
def lit20 : Array Nat := #[8140081,4422193,4488753,22781977393,22798756657,39930115,6968657,178317909,5925969,16856401,23928145,22924142851,1054326,1742006,1412470,1758518,47335670,1775158,44923190,28662037,7171605,7171713,719795477,24216917,24185173,925442837,925491989,721651033,180479617,7293057,180542553,233376039,180870789,180805685,1842740,7358068,7358018,181653364,29711673,7432761,7432765,322100,1770553,1874484,181716025,1874740,1874692,45429672,181913460,727384377,45511732,6113656,24454461,264706,336184,45644290,1364280,45642882,1364024,1364008,355970,347960,45678210,45675778]
def lit21 : Array Nat := #[1889720,372610,45711234,45708802,5854877890,45742338,183095362,6187101,6188637,1547140,183368285,30476605,7619194,183431229,290436,421672,1941124,1939844,1921448,1939900,380804,1957764,1954308,7817353,184011332,397244,1974204,1972156,7888521,184677001,5909662055,185002521,264970,2005770,7949849,2004106,2004110,8144714,2037002,8082969,8147969,369674,2069514,32842009,2070026,8280097,5938767562,46397706,185716810,1563434,1563562,1563534,743639437,459818,46527530,33366413,8351885,2087952,186500942,46627214,46608812,186508801,186435101,377870]
def lit22 : Array Nat := #[46658574,46658062,46642988,186632225,46642960,186763854,187027457,187031041,186966045,187031073,46741520,23956138399,749181185,187429409,5997742495,187814437,46955392,187946021,188078117,188212261,288000,419218,47117568,47101330,47118720,47100308,47150592,47149568,47134482,47149594,47134488,1644800,4866386,47184128,188662098,188729920,188862528,6043631808,394774,47248918,47232660,47249302,47233044,47249306,47233048,47282454,189123414,756493573,189064548,24225458639,1693978,47347994,189317464,47348890,189395461,189517914,189524058,758595845,758596869,189710958,6070782427,777879579095,47463470,6077090263]
def lit23 : Array Nat := #[47477296,6087903707,190307849,47577008,761736457,47676592,393734,47772166,47757094,47773574,47757350,191220294,191220550,191358534,191482460,47873180,191424328,191492753,191621212,766985617,24543537671,191875936,191817054,192014432,768558485,769082781,713778597,714280357,714805669,195728354,195735010,179231074,5462370,5466722,179356514,7553890,7564130,179487842,182764642,182774882,791337829,24186209,975890273,720048481,733722977,721620297,30739785,984287049,722145609,735296841,23142214235,5919908300,179231308,7952972,7957068,179362636,8084300,8088396,5743749068,262842316,8219724,5747943884,799726441,774744707]
def lit24 : Array Nat := #[30520645,30521669,22118725,30758213,1059759941,23830656837,22656329,19772745,4939337,4939441,26313033,7242057,1812553,1812721,8319413,6324657,5931441,1490609,992717475,23658993,757082787,187824885,65473203,46989112,752308621,5666949,4491765,5142661,5136005,1119864,5136009,6049269,5148037,1288325,1288269,6327689,1053560,5279113,1326729,1326669,1617784,147510157,21037389,1001076557,1355386,337850,337852,6575482,774515423,7951738,775039711,1989178,6079299066,1578364,6574521,6116732,1646777,1531836,1646677,6127185,190371708,761486841,762511697,762511865]
def lit25 : Array Nat := #[1188958,1681497,296990,1687129,297000,1879902,24730969,240626455,62049000,7602577,6248288,6242400,1026243421,24585650109,5922021058,1224770,1454146,46325954,4407618,1769794,56812226,4538946,4866626,4867138,185591362,5942995138,732938645,733414805,743900565,733940117,744425877,5506401,4982113,4987233,4987389,4936709,5638497,19990881,19996001,866873281,6949373,20259325,648293223,23989627751,950184827,44229322,589409155,35840714,1115722,4462861,1410122,1508426,1509194,6036757,1283601,7497290,1844810,1845066,6043662538,6951181,4198669,4202765,4202773,1321489]
def lit26 : Array Nat := #[6461709,4626709,4597013,147106719,883690261,767142815,43158451,181971887,774089647,223914935,209988543,6122181,891595711,1738580,1181524,1676825,1181780,1681945,1181782,1877844,59964628,6123355860,184674134,1943382,7653661,1935702,7742921,6131745494,767020489,7031146,1027189751,33109928967,1035578375,40045272,158174243,35850968,1117016,1117036,5003608,231025699,1513816,379800,5124453,58925272,6043673304,5069164,189082667,1055084,263852,1055273,5256549,1619564,207301695,4614441,883733289,161098831,1346769,641379407,649768023,52644951,52644959,24458709,892152927,1268620]
def lit27 : Array Nat := #[297868,296588,1186353,1881676,6123366604,7760177,61025262,248327303,199960538,32842935455,193580231,24326188231,52563151,24375700687,891825367,295812,1678393,295940,1671225,295964,417806,1878084,6189113,1871684,6185529,1871728,6185633,478222,1937500,475534,1937520,1902241,191625052,191555918,24519159043,191756400,766733729,24544816391,1150784,7032640,1562768,7032896,1560976,7032930,6243901,6144345792,191949136,8026210,768306493,24585809179,8091462,8091718,768830785,768830941,6118482,1678418,420114,197874642,197876178,6121282514,7645669,244657483,24518688741,225138916]
def lit28 : Array Nat := #[218982261,223292767,218986357,223292775,7007563107,24569020277,786745584995,786745585003,825067385,816819599,25865416075,223325583,223358351,223358359,6849917,24535474045,787014380951,833465221,833467269,825079681,26402549163,208367850,208368362,206271464,311298,335874,450562,401410,458754,37531650,1773570,37597186,37629954,327938,409858,352514,467202,516354,1790210,37925122,1808386,1824770,38090754,38123522,38156290,38189058,38221826,153675330,153937474,154199618,7360578,154587202,154718274,154849346,4971854018,4980242626,4984437442,4988631746,1056390,1072774,1367686,1384070,1859206,1400582]
def lit29 : Array Nat := #[1089286,1105670,39862022,39894790,4482886,5662534,7563078,183012038,185109190,145263814,243830470,4608334,4673870,7754062,5853518,1681486,4745294,7956558,1911118,5925198,8022350,191405774,193503438,5429043406,4811354,8088154,172681818,4877146,8153946,173206362,264810202,631438225,247661457,1067649937,639835029,648225685,23528158101,764175671347,782429610051,1053448,1069832,1364744,1381128,1856264,1397896,1086600,1102984,1121160,1891208,1431688,1448072,4543048,1907720,1152010,1168394,1938442,1463306,420106,1186058,476554,1480074,42022282,2004362,1498250]
def lit30 : Array Nat := #[1515402,170323274,170585418,4812396,8089196,4878188,8154988,262739180,5617817836,20209426539,7928569963,20037945,727433529,648336185,23461157689,1671260,4735068,1900892,5914972,5985116,193555676,170316892,4805982,4866654,8143454,8209246,174113630,174649950,8286814,157913336,1934456,180012152,8345208,180541048,20012349,648442685,733176125,23528375101,23796555963,23813333179,777068241099,6994485467,4802132,8078932,4867924,173197140,262790868,174650708,8287572,175830868,175961940,176347476,157938392,485784,45005208,45037976,8353880,180549720,180799576,181074264,160334067,5815304435,25318154499,6997762323]
def lit31 : Array Nat := #[20218667291,247767323,639967523,20755996963,757746000171,20758159691,757748162899,196002139,1053440,1069824,1364736,39531264,1381120,39596800,1856256,39662336,1397888,1086592,1102976,1873024,39859328,39892096,39924864,1121152,1416064,1891200,1431680,1448064,40384640,40417408,4543040,162452032,162583104,1907712,40745984,40778752,40811520,5240320704,164031552,164293696,1152004,1168388,41399300,1922052,1938436,1954820,1463300,41595908,420100,1972484,1186052,1988868,476548,1480068,42022276,2004356,42087812,1498244,42253444,42286212,42318980,1515396,42385284,42418052]
def lit32 : Array Nat := #[21733053213,665066269,925113117,21850497821,933505821,1817924,1850692,5340484,1876548,5399108,5464644,7365188,4350788,4416324,7430980,174383940,7489860,7555396,174901572,175032644,175163716,176756932,5622012100,5626206916,243866308,178857718,1916534,4488822,180158070,180955894,183053046,5858384,5923920,7693392,7758928,145306832,250164944,5869483728,252262608,191445200,147407082,6055274,7955818,186180970,186312042,195642602,197739754,771695665643,25579577843,1269642,41828234,1071882,41990922,1284106,1792010,42285066,42317834,169396810,169527882,5203530,7235146,5466845386,7300938,171239242]
def lit33 : Array Nat := #[1802310,5259334,1835078,468358,1348998,1365382,1840518,1087622,1104006,1857670,43595910,1874182,1890566,43792646,5531718,175695942,7634758,178884856,1903480,4475768,5663096,5728632,185177848,1464722,1481106,1923474,1939858,145333458,250191570,7883858,5983314,5894677202,147434234,6056570,7957114,6122362,6187898,5982761210,25583182403,452104,1316360,460296,1332744,43169288,469512,1350152,1366536,4353096,4418632,7433288,239722696,241819848,176808648,243918024,5643036360,178909914,1903962,4476250,180145498,181008090,183105242,185202906,5794036442,5849436]
def lit34 : Array Nat := #[5914972,7684444,7749980,145359068,250217180,252314844,191497436,147459836,6049404,7949948,186175100,6122876,6188412,799576961,760954241,761478529,762558849,24552907419,178929876,478100,1121172,5656660,5722196,1448980,45235220,181064020,5802445524,5862121,5927657,581516265,589919109,24185221,24448389,24710533,25589080771,24350696131,782443045579,18610676459,18879570675,190248173,190379245,762515949,24552153875,24501920563,785133822827,1269634,41795458,41828226,41860994,1071874,41990914,42023682,42056450,42089218,1284098,1792002,42285058,42317826,169396802,169527874,169658946,5203522,7235138,5462651074]
def lit35 : Array Nat := #[7300930,171239234,1802304,1835072,5324864,468352,1348992,1365376,1840512,43365760,1087616,1104000,1857664,43595904,1874176,1890560,43727104,43759872,43792640,5531712,175695936,175832896,7634752,5643011264,178884830,1903454,4475742,180144990,5663070,5728606,185177822,5789816542,1464716,1481100,1923468,1939852,145333452,250191564,5869510348,7883852,5983308,183946316,5894677196,589736737,24226081,31828257,24489249,24751393,24182711281,24199488497,24233044977,25583182795,782437147603,782974018515,452110,1316366,460302,1332750,469518,1350158,1366542,1841678,43366926,4353102]
def lit36 : Array Nat := #[1233280,43561344,43594112,43626880,43660928,43693696,1365632,1824384,1843072,1859456,4343872,5523520,5643036352,5647230656,5655619776,5587026,271250,451474,45036434,45069202,1583186,5007442,1845586,7498066,181009106,1431436,1890188,1906572,1447820,45528972,59900108,7694924,183429708,183560780,1616716,4418380,60952314,5853306,5918842,5991546,6057082,250221818,5995370234,573076461,248019949,24249924589,168334209,210279297,1017682817,581477249,4765061,4896133,143178629,24518376325,253174827,792142891,178929894,1085798,1806694,1575270,4999526,1839718,7492198,181029094]
def lit37 : Array Nat := #[1431356,1890108,1447740,59920124,1608316,4409980,248141052,243888953,23397689,23659833,23932217,24194361,573154395,249013339,168416241,6603249,18204145,4721141,4852213,4477429,7671932043,7806608531,168483609,1638937,5063193,7946777,4550169,8023577,1188089,1220857,4469241,63308979,1188605,1221373,4460029,786743649563,4748681,4879753,4514185,24535432073,24585348435,5587028,271252,451476,45036436,1583188,5007444,1845588,7498068,181009108,5798230740,1431464,1890216,1906600,1447848,59900136,7694952,1616744,4418408,60952298,5853290,5918826,186175594,5991530]
def lit38 : Array Nat := #[6057066,250221802,5995370218,18338440627,7936632243,168334221,210279309,581477261,1026073485,152479171,156673475,4581713347,253175243,792143307,715719569,6301073,7358865,724116369,1431340,1906476,1447724,59920108,246042860,1608300,4409964,248141036,243888957,23397693,23659837,24194365,1000966973,573154811,249013755,5389313539,151070219,155264523,143271435,7671932467,7806608955,7941482051,168483613,1638941,5063197,7946781,4550173,8023581,1187989,1220757,4469141,24535307157,63309403,198051419,1188505,1221273,4459929,24535358361,253437579,156083899,151955163,144451291,251799267,200197867,1183901,1216669]
def lit39 : Array Nat := #[191287453,143475613,63211275,197953291,24585348875,799188755,199788323,200214331,178929878,1085782,1806678,180146518,1575254,4999510,180668758,1839702,7492182,181029078,1431320,1890072,1906456,1447704,59920088,246042840,5869555928,1608280,4409944,248141016,60972230,5849414,5914950,186171718,5983046,6048582,250241734,5995390150,195717850,252340954,4477786,189059930,1945434,6066696410,42104062,1650814,5075070,4551038,8024446,4720929,4852001,4477217,766202145,25321105307,25589737379,7671932859,7806609347,782940929,1009433345,573227777,24199742209,248171265,42120910,409742,1265806,1986702]
def lit40 : Array Nat := #[7757193,763059593,31324553,5136781,5529997,4898189,4744593,5793169,197862289,4721043435,1289877,1388181,4856213,4726253,5774829,148482083,1287321,1385625,1224857,38160467,1287837,1386141,1225885,1190049,1452193,6191521,147073147,1282617,1380921,5460537,4859193,7873849,1186981,1449125,6171045,37144739,36784315,36767947,145361139,5919918331,608086275,1354757,6033669,19468549,31002885,7757061,31324421,5136809,5530025,4898217,151824667,1289789,1388093,4856125,7870781,256629565,151234899,148482395,1287253,1385557,1224789,1978453,1192689,1454833]
def lit41 : Array Nat := #[1287769,1386073,1225817,8025433,38078899,147073467,1282625,1380929,5460545,4859201,256723777,1186989,1449133,6171053,37145059,36784627,36768267,6058074,7696474,186314842,1651034,1847642,186708314,1883994,187105114,5995419866,5999614170,187745616,187876688,188007760,188138832,188269904,1677904,1907280,6117968,188799568,54715088,197845712,151708880,6062531792,6066726608,172731205,6080837,19515717,31050053,248232773,1289737,1388041,5467657,4856073,7870729,256629513,4726193,5774769,197915569,148482659,1678166,1907542,6118230,188799830,1717334,6190166,189199446,151719126]
def lit42 : Array Nat := #[6062542038,6066736854,43193066,1514602,4873322,7756906,1946986,190772586,250288362,1287181,1385485,5465101,1224717,1978381,256672525,1192629,1454773,197958581,4724189851,1287753,1386057,1225801,1979465,8025417,1190073,1452217,6191545,4596213,320684,345260,1365164,1214828,1968492,64180972,1186833,1448977,6170897,1160797,1149629,1149029,1149465,1148957,287408,287282,287412,287272,295826,361362,386322,1149477,287260,322898096256,2545811584,2547908736,2550005888,2554200192,2556297344,2558394496,2560491648,2562588800,328266870912,2581577856,2585772160,2587869312]
def lit43 : Array Nat := #[2589966464,2592063616,2594160768,10384969856,10401747072,10434564224,10442952832,10451341440,10459730048,10468118656,335246323840,10501820544,10510209152,10518597760,10526986368,10535555200,10543943808,10552332416,10561147008,10569535616,338467680384,2648580352,2650677504,2652774656,2656968960,2659066112,2661163264,2663260416,2665357568,341420536064,2686443776,2690638080,2692735232,2694832384,2696929536,2699026688,10804433152,10821210368,10854011136,10862399744,10870788352,10879176960,10887565568,348668424448,10929836288,10938224896,10946613504,350547538176,11071918848,11088696064,11097084672,11105473280,11113861888,11122250496,11131179776,11147956992,11156345600,11189572352,11197960960,11206349568,11214738176,11223126784,359406138112,360211477248]
def lit44 : Array Nat := #[12252018946,12386236674,361016785154,15339059458,361553688834,361822124290,12520519938,362359027970,15473342722,47000447382978,3226268546,324408194,487986050,328602498,332796802,492180354,375244321666,278565762,337286018,496669570,11785638786,377391870850,16010638210,377928741762,12655227778,378465645442,378734113666,341498754,11861154690,400219010,345693058,380613229442,12923796354,16279239554,382492310402,44716246338,1548223366466,1549297108290,45253379394,1552518464834,52232832322,14249608770,16128656962,52770096706,14518175298,45790905922,53307229762,421644501442,1156088103362,524732105666,106960384,319821312,10627323392,10635712000,10652489216,10660877824,344375064064,344643499520,346254145024,347327919616,351891518208,3495883520,355649647360,8763962112]
def lit45 : Array Nat := #[117818112,2799551232,118866688,93700864,2805842688,94839552,95888128,96936704,2820612864,11299132160,11307520768,391860992,11324314368,15475045120,3227972736,81126528,122020992,82175104,83223680,123069568,69682304,84362368,124208256,2946450560,377930445952,12656931968,378735817856,341677632,400397888,345871936,505255488,51702126144,1546082838080,45260465728,1552525551168,52239918656,445335360,504055616,1649100608,456017728,1433290560,53314570048,421879387584,1156322989504,524971186112,27419910,2772329734,2774426886,2776524038,2778621190,2780718342,8765568262,471012614,374543622,11223110918,12389545222,12523828486,15476651270,3229613958,10376740742,10510958470,10645176198,8900411270,377395216262]
def lit46 : Array Nat := #[12658573190,1366251334,47444875078,51708680006,1533204092742,1535351707462,49681027080646,49784118879174,516565804486,465030391238,422089107398,3230891016,81169416,122063880,82217992,83266568,123112456,10780736520,12659850248,1363240776,1598121800,1380017992,2017552200,1399880264,1416723016,1633253960,446318664,505038920,1650083912,454772808,1432045640,1666992200,414350152,49156356936,36146903880,16435951560,85329546,2965243530,100009610,86378122,126224010,380619781770,12930348682,16285791882,382498862730,383035766410,1397587018,1414429770,1632599114,444746058,503466314,1648511306,454052170,1431325002,1668696394,422508548042,36220489674,16438055370,0xb57d8ae35791,1786901905,1827009937,5736101265,49887764339196,445873788]
def lit47 : Array Nat := #[504594044,14549909116,422659546620,1157103148540,16417087484,413859221,49155866005,1132002709,16467070869,526275240015,13690791876,1912023345092,3495883780,8763962372,117818372,2799551492,118866948,93701124,2805842948,94839812,95888388,96936964,2820613124,479925252,11307521028,391861252,11324314628,15475045380,3227972996,81126788,122021252,82175364,83223940,123069828,69682564,84362628,124208516,2946450820,16012342660,377930446212,341682244,400402500,345876548,505260100,44723333444,1545009097028,45260466500,52239919428,445336132,504056388,1649101380,456018500,1433291332,53314570820,421879412676,50333694359492,1156323014596,524971211204,14038595345,243305543441,191765935889,8199157843729,177027157777,1688356531985]
def lit48 : Array Nat := #[74125384,101093448,383160392,316051528,416714824,11718266952,120295752,320573768,299602248,324768072,425431368,505499976,522353736,2053274696,50104237128,86872648,103649864,329093704,387535432,1079595592,42588951112,355827016,1786084680,35073162568,344960081864,119637070,319915086,298943566,324109390,424772686,1717191758,11953505358,1735803982,109581134,128455502,387453774,1230721870,520835918,1566790478,86611022,103388238,328832078,386290766,1078350926,42596815950,11350391758,10853367246,49631528825,6240522801017,414775673,1316551033,4313971065,11090079661,12470005677,45175093165,10863591341,353566129,1783823793,1097006513,10796492721,344951087255,351893123862,3027727126,3698848534]
def lit49 : Array Nat := #[370529046,487969558,412472086,11214902038,11223290646,124261142,374870806,11273769750,11282158358,361825432342,362093900566,362362336022,362630804246,15408393174,41580850134,396310966742,361959617494,18532610,25274626,95791362,79014146,104179970,2929568002,13465123074,16015292674,30076162,74902786,81194242,106360066,13733723394,303586562,1549300034,1752461634,522350914,50104234306,86873410,103650626,329094466,387536194,1079596354,42588951874,11386062274,1122340799938,344960108482,29912964,79982468,74739588,81031044,106196868,429301636,31657860,75960196,433954692,109577540,128451908,509084996,387450180,1230718276,520832324,2051753284,1566786884,49784534179780,86611524,103388740]
def lit50 : Array Nat := #[328832580,386291268,1078351428,42596816452,11350418372,1122592465860,10853393860,226494953397,13271220149,49461772213,43279372213,7239601936137,346605833,413714697,389728521,1081788681,45175203593,140461401865,10863701769,11312504761,57080750009,35102597049,10796607417,344954757343,262592372991,29911818,79981322,74738442,81029898,106195722,429300490,31656714,75959050,433953546,27395722,32114314,127272586,96863882,437704330,130209418,391698058,86608458,103385674,328829514,386288202,1078348362,42596813386,11350463946,10853439434,226495135725,347637229,1545700845,7239602120461,346579213,413688077,389701901,5333410061,1411764493,4389458189,339511565,88389309,445953725,274249405,337405373]
def lit51 : Array Nat := #[10781106503,4416925786447,27468184,32186776,127345048,96936344,307433880,437457304,12112302488,130142616,512872856,391336344,48618691160,1769495128,1562212031064,21728280,25922584,82283544,96607256,269622296,10649893912,338130520,86646909,103424125,97427581,1411739005,339488125,88385217,445949633,274245313,337385921,10780549503,2828337567,2699510175,10779664807,2694988215,2648491904,2650589056,91539328,100976512,2658977664,2661074816,2663171968,2665269120,341422241664,343838193536,344375064448,344643499904,15474554752,347327920000,347596355456,347864790912,348670130048,351891520128,23743104,78006912,2774420096,2776517248,2778614400,2780711552,29051520,102189696,2789165696,2791262848]
def lit52 : Array Nat := #[120005762,121054338,80159874,95888514,2805933186,27919490,69600386,96863362,2820539522,11290383490,487953538,11307160706,392156290,11324609666,362629198978,3362190210,126210946,282448770,324391810,328586114,492163970,15878058882,333124482,396039042,11777282946,11785671554,377393574786,377662010242,377930445698,12791149442,378467349378,378735817602,113646594,336993282,404102146,408296450,500571138,13193935874,13328186370,13462404098,1538566515010,16403392834,43649853762,54924273986,16672868162,44187502402,64588597058,36671440706,65125599042,65662601026,16941841218,1572927961922,55462460226,1190691142082,351893123712,22758016,117916288,2774483584,2776580736,2778677888,2780775040,92689024,316035712,11156214400]
def lit53 : Array Nat := #[475419264,119939712,120988288,80093824,95822464,2805867136,359409447552,359677883008,28009088,69689984,96952960,2820629120,15610802816,361825432192,391860864,11324314240,362630804096,1454818448192,1462334772032,1463408513856,1464482255680,1468777354048,3363828992,125850880,282088704,324031744,328226048,491803904,15879697664,333157632,396072192,11777316096,11785704704,377395213568,377663649024,377932084480,12792788224,456083520,1349470272,1634682944,52782286912,53319288896,1531056474176,16409951296,54393699392,54930832448,49990285723584,542348217280,1468799717828,1470947201476,3365107460,31549188,70608644,81094404,82142980,123037444,15880976132,333190916,396105476,12794066692,28411524,84248196,101025412,102073988]
def lit54 : Array Nat := #[125142660,13196850820,416470660,420664964,11952903812,11961292420,11995469444,515009092,1363962436,48516328004,1717267012,130713924,345672004,505055556,1145194820,2034387268,2052868420,542515994052,55541571012,37239726020,6200874545308119,6205273128690135,28460936,84297608,101074824,102123400,125192072,13198751624,13333002120,13467219848,382767298440,383841105800,32213384,3017771400,3019868552,424728968,12103768456,12112157064,341006728,12129098120,429103496,1555831535560,49990700971976,521095752,1380928072,2018462280,1147030088,2036222536,65682262600,542767659976,1775427468232,37243928008,128652398,12070884462,12079273070,1699763310,1365267566,49887701451758,16717006318,36717544942,0xb57d99e52719,523957529,1383789849,146783335705]
def lit55 : Array Nat := #[67958552345,148858289945,532478369,49157044641,6933838241,148749248417,1193878217223,351893124108,22758412,117916684,92689420,119940108,120988684,80094220,95822860,2805867532,28009484,69690380,96953356,2820629516,361825432588,391861260,11324314636,362630804492,13455321932,503409484,1312910156,1513875958604,14594698188,525118041548,49887202340812,1454823560518,45899994438,45933548870,45967103302,1481667761478,13460422726,126189638,282427462,324370502,328564806,492142662,51176259654,28412422,84249094,101026310,102074886,125143558,13196851718,420665862,11995470342,12003858950,425516166,340991110,429317254,32679942,86419462,126265350,286300166,508598278,513218566,16953628230,1735677510,1163755334]
def lit56 : Array Nat := #[48567973241383,29920774,77893126,70553094,99913222,2971438598,316120582,121642502,319823366,15748988422,26873478,71700102,101060230,3021868678,104996486,12103851654,123772550,12128919174,408723078,1689490399174,84446790,92835398,416845382,378097222,1397313094,45281168966,1191311942598,10576569798,211085080469,177069275029,10846912405,48421584789,5659053971285,10817560405,48354484053,11081803605,10582683477,345040281,1683023257,1163453849,10523977625,336230605399,1112938909,5594507677,1388688797,42046319005,478722393,1128839513,1598601561,1679899993,371355993,11891404761,11081906137,10582786009,29921034,77893386,70553354,99913482,2971438858,316120842,319823626,15748988682,26871178,71697802]
def lit57 : Array Nat := #[101057930,3021866378,104994186,123770250,12128916874,408720778,1414616732106,21114762,23211914,104214410,94527370,349331338,11320295306,330530378,287080808,495141224,1649111144,1383362664,48753832040,21187624,23284776,104287272,94575656,11320982568,1414763538922,49922124179946,84512874,92901482,377770090,1415598186,86577514,421073258,37233217898,2645716970,344989089,1682972065,1163402657,328889761,10508346071,26944012,71770636,101130764,3021939212,105026060,12103881228,12112269836,123785740,12128932364,408408588,1649106508,1383358028,1562212032076,84738124,93126732,417136716,378290252,1397506124,45283917900,1191400101836,10580842956,84517029,377774245,346300837,330697125]
def lit58 : Array Nat := #[86254249,420749993,290857641,328869289,336240436031,86255325,290858717,328864221,2626978679,2626814855,351893123328,90280192,132223232,11097182464,529633536,11113959680,11122348288,274403584,118165760,11156525312,534450432,337006848,341201152,11206545664,11214934272,11223322880,359409447168,359677882624,299274496,391549184,11273670912,11282059520,475746560,11299148032,11307536640,11316138240,11324526848,362630803712,363704612608,11424683776,11433072384,11441460992,11449849600,11458238208,367194339072,367731209984,11509094144,11517482752,11525871360,370415662848,370684098304,76256512,100914432,303289600,278123776,479450368,11718087936,375247664384,103224576,307696896,11777021184,11785409792,11794322688,11802711296]
def lit59 : Array Nat := #[11811099904,15477142784,482170688,1249728320,1132287808,40434259776,15604111168,13725592384,13457288000,15873338176,52246473536,1689075150784,11847727168,12116293696,44731201600,353369682880,1723464250304,364511197954,366121843458,11475344130,11483732738,11492121346,11500509954,368269392642,368806263554,369611602690,370416941826,19123074,25258882,75852674,69561218,119892866,2929552258,375248944002,25947010,77065090,484416386,119560066,311449474,282089346,399529858,11885631362,316413826,30607234,80152450,2988377986,2990475138,492820354,12004087682,1615878210,420567106,48449542210,15878576194,52251711554,336022850,369577282,1665617218,379407682,1398623554,45273304386,11109238210,1191060276674,336370173890,6205273132164015]
def lit60 : Array Nat := #[0xb2aa5cc7e3af,1795376669615,23096706,30436738,33058178,104099202,124022146,290856322,67612034,87534978,375152002,505191810,21081602,26324482,88452610,94744066,29085186,79154690,3028274690,117595650,420634114,383278594,41043992514,1741038395330,90805826,97097282,387552834,394942018,1716147778,49089369666,10272482242,65167532994,11117635010,1415096581,1515759877,464824581,473868549,5118487813,194600365317,1759374597,46173437701,50627788549,1793583404809,6964740806409,361803017,386968841,396668169,1717873929,10297468681,150955550473,11106971401,320270749,2035741085,1180496285,11069237149,353007821791,46033687605,408456757,488279605,11785637429,191385650485,59586873141,6275901916981,5107972816697]
def lit61 : Array Nat := #[0xb05d4de7bf39,0xb23d51e7c739,6138899187513,53949747001,56105621305,1620845256505,92378954,121739082,132224842,416388938,496080714,2020759370,84314186,105285706,378964042,316606538,12113086538,470370378,1682524234,1533102154,41044018122,448249070538,90811466,97102922,387558474,394947658,11117660618,337147149,421033229,1415083277,464811277,473855245,163790210829,56298587917,49394765581,50627890957,0xb61d9be86755,361821525,386987349,396686677,10297571157,11107073877,1208783135783,353011098671,1350373693,1685918013,5662118205,60310884669,196139749693,163928033597,1753303357,23096452,30436484,33057924,104098948,124021892,290856068,67611780,87534724,375151748,505191556,21080196,26323076,88451204]
def lit62 : Array Nat := #[94742660,29083780,79153284,117594244,420632708,383277188,41044038084,22702724,24275588,96889476,98736772,429038212,12272343684,321023556,347438660,21072672,88443680,94735136,29051680,79121184,29616928,105376544,1279618912,439840608,54410080096,360734304,385900128,1547722336,395533920,10253657056,1793583589149,361808157,386973981,1548796189,396673309,321846557,4717411613,11107155741,10247335841,65142386593,37774552993,11069421473,353013720183,10285491367,21070216,26313096,88441224,94732680,29049224,79118728,3028238728,29614472,105374088,383308168,1279613000,48650082376,439834696,54410074184,90185352,96476808,386932360,98885256,429186696,392700657288]
def lit63 : Array Nat := #[320434504,37768130888,347632200,90446401,96737857,99162689,429464129,80460865,1179352129,347088193,329126438111,80062117,508929701,295118501,345909669,11032143087,3095594247,329128731943,1418775422247,80056553,295112937,86484201,2758133047,2757936479,363705890048,364779631872,11424978176,11433366784,11441755392,11458532608,399578368,11483026688,11491415296,11499803904,11508421888,404002048,11525199104,11533587712,369611601152,369880036608,370416940288,18555776,23733120,32646016,76948352,102114176,2929599360,15478322048,26911616,78029696,122069888,2946409344,412849024,11802481536,11810870144,492802944,11827909504,378738733952,93000000,122360128,132845888,417009984,496701760,1164923200]
def lit64 : Array Nat := #[411520330,1095191882,47811349834,47844904266,45808340298,1534282943818,46345342282,84024714,98704778,278011274,282205578,105405834,316169610,107945354,413080970,14941977994,1311285830602,448001598410,319901258,403787338,1548832330,347950666,1887260234,53326368330,284818008010,499570567114,302010460618,480867414,2137617494,47142499414,413817174,1097488726,47813646678,47847201110,45812668758,46349670742,99327318,282828118,430660950,40982017366,439121238,46887859542,11100878806,284960618966,22055556,67406468,77892228,2969340548,2971437700,383031940,25930372,68659844,358324868,362781316,21170948,24840964,69667588,70716164,105011972,315775748,12112255748,107387652,412523268,14943910660]
def lit65 : Array Nat := #[1311533302724,448249070532,80512580,101484100,387745348,345196100,1884505668,1669285444,499822233540,302262127044,84221528,98901592,278208088,282402392,428498520,1281058648,437544792,48751732568,46893885272,80256856,101228376,387489624,344022872,278230616,15622207064,9442039768,1793583507217,6002668234513,319848721,403734801,345932049,279239953,1949162769,9475489553,286170277311,277668241,1900863889,488694161,9433563025,300800402895,44781157884,21163580,24833596,69660220,70708796,107667004,439122300,46887860604,11100898812,22054656,67405568,77891328,2969339648,2971436800,383031040,25929472,68658944,358323968,362780416,21172096,24842112,69668736,70717312,105013120]
def lit66 : Array Nat := #[315776896,107388800,412524416,14943911808,40985426496,14007794240,46891268672,80514880,101486400,387747648,345198400,1884507968,1669287744,8908438336,60850699072,15619455808,302262147008,84217946,98898010,278204506,282398810,419450970,428494938,1649037402,1281058906,437545050,48751732826,46893885530,80250714,101222234,387483482,344016730,9442059738,1793583589141,319824149,403710229,345907477,6661153045,279217429,1949140245,296153365,277628309,1900823957,488654229,294843797,300803024407,79965897,100937417,86486729,1412060407375,8943707727,9434474071,21053966,24723982,69550606,70599182,104862222,315625998,12112105998,107123214,412258830,14944563726,1281053262,48651522638]
def lit67 : Array Nat := #[437539406,48751727182,46893879886,20065934,25308814,96874126,86007438,470834830,13334249102,278228558,15622205006,295075406,79966305,100937825,86487137,279192929,1949115745,296118625,69415577,475214489,122172057,294800793,300806956687,8942921399,2221164223,9433032383,69406925,122163405,73703117,2350155495,2349958943,12990261111,38689554818935,69804406,277628217,79965813,296136053,21053994,104862250,107123242,19991596,69798252,74029676,69415449,294800665,69411453,293754329,69406849,73703041,73442525,19991480,25234360,21621688,2233643512,74034040,279491045,9434474775,300805253407,21053980,24723996,69550620,70599196,104862236,315626012]
def lit68 : Array Nat := #[387600020104,387868488328,388136923784,388405392008,395746056,12162865928,132569864,12196436744,390553008904,23276040,30616072,3061787144,103225864,12263561736,392700656136,285157808072,508500301768,293760326088,23202844,30542876,3061713948,102882332,8919901148,508563219420,293823243740,1691771857223,287653161287,278422877,49154647389,498361693,9198884701,292217022807,8989288831,2227587463,9199036807,292218399119,287655455143,37614746528167,69607677,124592381,287448573,9131960759,2282949103,23203594,30543626,3061714698,102883082,12263218954,392701148938,8919911370,508563229642,293823253962,413031020,1570805897836,70228844,293865199596,17403048,3072167080,31149224,71867496,292218399583,17401904,31148080,71862128]
def lit69 : Array Nat := #[9131961231,71342181,9199103175,2283261135,17835552,99381515,106327515,751608,3006217,3006225,26338249521,26338269953,198824278,26338370309,198824798,198821222,54455914310,54455002706,1742559832026,99447059,4870214,631382785,4876370,4870742,157853944,631483141,4876890,4877662,631522057,631628561,99512603,106393059,97673,3121267,3121331,3121443,222419761,44070854,222440193,44075986,7118675987,44080598,55618296,176336693,5643296807,222540549,1387354,7121952859,1388126,222579465,5554445,5646704751,7125360795,1389158,222685969,177938607,7129161955,1377914,5527949,178200863,321610822,321802054,321938758,10219671622]
def lit70 : Array Nat := #[322070098,322201426,322332754,319181142,320229974,322201946,322333274,319181662,320236894,41324660493,319178086,10247301094,10331216890,99578147,106458603,2367539,2367611,2367675,2367787,2367843,167895857,40925638,167916289,40930770,5373911059,40935382,41987320,163755829,5240709159,167975817,168016645,1289306,5377187931,1290078,168055561,5162253,5244117103,5378760819,5380595867,40987622,168162065,5132601,165388463,5382168755,5384397027,1292666,5171597,5385445619,5253357855,5388001571,422339654,422530886,422667590,13441028166,420767570,423061586,423186774,423252566,420768090,423062106,13544024038,99643691,106524147,2400315]
def lit71 : Array Nat := #[2400387,2400451,2400563,2400619,807529265,201895672,57738718,807688969,7392125047,1815398,807795473,7263545,232530103,1807738,7269773,57901351,8605787206,8607092550,8608277830,8609321030,275527530438,275552696774,271803986,271935314,8707935186,275775000018,269832534,272323158,8716328406,8718426070,8648830773,34563340085,275555541039,8697472986,271935834,272132954,8617978970,269833054,272330078,272395870,272461662,270319885,1080149261,275559080055,269829478,272396902,8718478310,270324025,1080119609,275562487991,67569274,270039418,275565764855,2152792359,99709235,106589691,96461203,6383238598,815940353,6383243730,6383248342,203993336,815999881,816040709]
def lit72 : Array Nat := #[199488854,199489132,6585868387,6586851443,6589276323,6590259379,6593536243,6596092195,6596878643,6600745323,13648089614,13648105870,1746876617082,99774779,106655235,950339,950411,950483,950587,950643,950683,27988549635,27993071707,27993661539,27995234435,4882302,19949347079,19953017167,19953475927,19954131295,2151510542,2151838094,2152134158,8610500174,8611294798,2153542308,2153838372,272584804,275783388644,275821138404,2155444154,8623870586,275993108474,276030858234,1082477989,34664003493,1075430701,34420762413,8615351382,8616531286,272593750,8618243158,275800191446,8623872108,8624789868,1082515761,1083303217,1104710754097,268860014,268925806,276446132206,35393158307967,34487077173,34495466805]
def lit73 : Array Nat := #[270621564,270818428,8630566268,268861054,268918142,35393161781439,34663964903,34420728055,8603192806,67230758,276446204390,1106120495017,99840323,106720779,852043,852115,852187,852291,852347,852387,852403,846582538243,199746150,818144207151,2218652174,2218979726,2219275790,8879066702,8879861326,2220980004,8885882980,1116294565,1117111597,35502892845,8883917910,8885891926,284394320342,8890340972,8892438636,8893356396,1116332337,279280238,277379950,285052844526,35561343285,35569732917,279075708,8899132796,279281278,277372286,35502858487,8936639974,69344294,8907907430,8909484713,35642612137,99905867,199874374,26472628993,199875146,26472735493,99971411,106786323,104885]
def lit74 : Array Nat := #[104897,3351155,3351211,251900845,8061477315,1579078,251939585,201625521,252027837,1573706,252046085,1579868,201733949,8068686435,1580638,201834309,202351271,377713224,12105667912,379475526,12112090950,379549528,379470410,12112091722,12145228252,12145253342,100036955,106851867,3383779,3383859,3383987,3384091,172211117,1324104,5511406019,1317190,172249857,1325400,168073137,172280757,172338109,1326154,172356357,1317980,168181565,172387265,5518615139,1311838,168281925,5519663731,168296265,168829607,5522219691,356282952,354178120,11300492616,352605766,11306915654,354449240,352600650,11306916426,11342019036,11342044126,100102499]
def lit75 : Array Nat := #[106917411,2400747,2400827,2400899,2400955,2401059,26522928045,39912902,26522966785,5041465,159713209,39939530,26523073285,159795005,5010753,5114290743,39969246,159895365,4986185,5117567615,1257549,160539319,1258181,9150788168,289231944,9153140040,287142728,9154851912,9158383174,9159563078,285562950,9161398598,9164683096,72104024,287537496,288549177,9158378058,9159563850,285557578,9161407562,72096604,287530076,288553281,72097374,287523934,9232187209,9232267085,100168043,106982955,96854867,96854883,1946952,1947206,222585601,61938136,247769009,222616501,7124115939,222673853,61960138,222692101,247877437,222723009,7127589427]
def lit76 : Array Nat := #[189191005,6055617123,6412690388,6412695010,6056665715,6057124475,6059221675,6059680435,6060008123,6063481627,6063874851,1482610502604,11584208394,46338000458,1482979637718,100233587,107048499,836091,836171,836243,836299,836403,836443,836459,151245813,36763084,151266297,1153866,151284733,1154894,147107601,4842086875,4842480099,4842676715,4843921939,1156176,4844511771,1148782,4845494827,1149010,4845953587,1149278,151444317,4712030783,4847723107,1149524,36829154,4848771699,290464,4849230459,148218503,148251279,4600085,4851327659,4851786419,290084,4852114107,4719305455,147268343,148480767,148513543,4855587611,4855980835,270817356]
def lit77 : Array Nat := #[8615352652,8605199308,8607296972,8609394636,275800191436,275821163468,67280394,8622949962,68065866,8613594058,8680703434,8682801098,68099150,67968334,269311566,276198660558,34479576849,34789957393,2180068316,268460124,8592635868,269574508,8596833260,8611522000,68067920,8613620688,271278928,8682827728,8615721430,2179038166,2174844374,8617820118,8619921390,8699614190,68134226,268461650,8592662482,8626219998,268658526,2179063252,2174869460,8617845204,8633313634,269380194,8697541602,2180120544,8590590432,8592688096,8626245616,8596886000,34798636821,68136280,268463704,8592708056,268660836,269579890,8596935666,100299131,107114043,852483,852563,852635,852691,852795]
def lit78 : Array Nat := #[852851,852867,1042557945,1042576381,178877392,1042735965,5597268,715203383,179225439,8882739276,8883919180,284348181964,284377542604,284415292364,284423681484,69869066,8891516490,8892439114,284604040650,8894929738,279927886,8898469198,280059470,280125262,8974316508,277831772,8863168988,278028652,2242987500,1149518602735,8942872016,8892441168,8893883216,8957557718,8961753046,8963851222,284889288686,8904623982,280454482,277833298,276973650,8896752606,278095710,70093150,8957582804,284750897108,8961778132,280119892,8902797922,8890483168,285040313312,69246624,8896778224,8898875888,70093680,35618500885,280456536,277835352,69246744,278098020,17526052,35922551487,278034034,8898925554]
def lit79 : Array Nat := #[17526706,35922125607,100364675,107179587,868875,868955,869083,869187,869243,869259,869267,26590045173,25702343439,9152485708,2289729034,9161005642,293181391818,9163496266,9166117966,9167035726,9167691342,9168609102,1173933561617,288907356,9160964572,288973164,9169356268,37606140535279,9161007696,9162449744,9163498576,293386944982,288704366,9174639954,288908882,286279762,293659583442,9178703710,286542174,1184150643271,9171364450,71573152,286542704,1154822421,9174642008,288910936,71573272,9247022564,9178706020,71638308,1184156541639,288978546,37004288815,100430219,107245131,97117107,97117259,851422569379,803710233,7030670991201,56243800103928,100495763,107310675,97182651]
def lit80 : Array Nat := #[128265,128273,128281,1811274,183074032,1812054,183081726,454028,1804882,732429061,1814110,1805664,732508941,92761226,370318602,1481459792,1481460044,100561307,107376219,129281,129301,129309,1067823977,266960624,1067942773,5655378,5664606,5664868,1416744,92970122,92462346,372204106,372269898,372532560,93202524,11849025868,11849951564,93134220,93204062,2982301158,100626851,107441763,2794443,2794715,2794763,2794787,1483850,44138736,47284688,1484630,44146430,47292380,176599917,176608001,1485644,1477714,176687877,176702217,47321572,176710521,1478240,176767757,176782097,176792341]
def lit81 : Array Nat := #[176900889,47371240,176913181,176954245,375053450,374545674,1498302544,1498302796,100692395,107507307,869331,869411,869483,869603,869651,869675,163955561,36794826,40993520,36799440,5247755179,36804054,41001214,164019053,36810722,164027137,147251057,4712358863,164074357,1158220,1158482,164107013,36832734,164121353,36836324,164129657,147353469,4715635743,5253522499,1159520,164186893,1159782,164201233,4642177,164211477,148612199,148677775,147301527,147334303,147367079,164320025,1151592,164332317,147432663,147465439,164373381,37176583,37192975,67837066,67853578,8623874634,8624792394,276009938378,8625972298]
def lit82 : Array Nat := #[271665232,8695413712,271934800,276177715152,8705901008,8710098390,269444694,8624116182,269576022,269641820,8630410716,8632508380,2178001890,2179050978,271665484,271739212,67984780,8630561356,272067404,8710123474,269437522,269503314,269569106,269643358,269709150,8632533982,68071524,2179076580,1106371962749,269438304,8624161248,269569632,8628358630,8630456294,8632553958,272290177,8716386177,17018408,2179126248,100757939,107572851,885723,885803,885875,885995,886067,886107,151374697,35746762,37848304,35755990,37855998,151438189,151446273,143058801,4578206671,4846740435,151493493,35776460,35781074,151526149,151540489,35788260,151548793]
def lit83 : Array Nat := #[143161213,4581483551,4850082851,4850934851,35801056,151606029,1127270,151620369,151630613,144385119,4852507747,4584105063,4852638827,144450671,144516247,4854408347,4586005663,144549031,144581807,151739161,35837928,151751453,4587644119,4856374491,4587971807,4856571107,4588168423,151792517,4588954887,4589282575,4857947411,4589544727,4858930475,4590527791,2222587018,2222882058,8892441162,284604067274,8894538826,284637622730,8896628816,8965946320,8898471248,8972238800,8976434128,280651350,280717142,8984827350,8906074204,285019315676,285052871132,285103205346,285124177378,285140955106,1140815486833,280193356,2224618892,280390220,280521804,284859953106,280644178,8903576402,280710226,280784210]
def lit84 : Array Nat := #[303064394,303130186,9712822090,303261770,9666432980,303393364,9710474196,9708882508,9709416012,9709940556,303067478,9700003798,9704199126,302074706,303395410,9710494162,302216042,1237845533855,75521678,303396942,9710523854,9670681068,302217566,100823483,107638395,967651,967803,967923,967995,968035,968059,35747280,4710425507,143025941,4711408563,4711867323,4712129475,143071085,4712588243,4712784859,4578599903,4713636851,35776986,35781596,4714685443,1124682,4715144203,1125204,4715406355,4501789,143173489,4715930659,4716061739,144090159,4716782659,1126476,4717241419,4717700179,1117266,4718027867,1117546,4718355555,4584170599,4718486635]
def lit85 : Array Nat := #[4718683251,4584498295,144352407,4720256155,143074463,4720518307,4512125,143107247,144417975,4721501387,282382,4721894611,282540,4722222299,4475169,4722418915,4456741,4722615531,143271151,4723205379,281630,4723533067,4458881,4723795219,1127045,4723991835,4724778283,1122441,36078927,35931479,2155510672,8623219536,271148112,8680729552,8682827216,276039299024,276051882448,8684925904,8691218904,8615722456,8617820120,276207075800,8699610072,34806841109,34479687445,34488080149,2179046376,2180095464,8628314088,8590565864,8632509416,8691035929,34379052825,8695234329,277039801287,8699447149,8661700461,8665899005,276135796186,8615747546,8617845210,8699635162,8701735388,8619946972]
def lit86 : Array Nat := #[8622045148,8705931740,68101450,68134474,269641546,268462154,2172784596,268593748,2173834196,8657596189,8699549553,8661802865,8666003317,269371980,272002636,269446988,8705951692,68104534,2180141014,8590611414,8632554966,67898194,268595794,2173854162,67646314,8716447210,278388204647,8666083193,8661952381,16977550,268597326,2173883854,8642744398,2164449772,272388460,8699752225,8662005537,270814501,67647838,272384350,8699793281,270685569,270817669,277186471207,270798217,100889027,107703939,836587,836739,836859,836931,836971,836995,837003,6458804696,855189185643,2222652304,284809593816,285027704296,35922554649,35637370877,284729925082,284780257754,284922868700]
def lit87 : Array Nat := #[284964813276,8907122250,8908171338,8908826954,280718164,35947837213,1113436445,35637475189,35469705077,35646776367,8903838284,8904896332,284964833228,8905289804,285082277846,280644434,280710226,8912892778,278351210,35637555065,1108463993,1140670456951,35659438461,70164110,8910403662,8911310926,70180622,280842604,69590956,35659401505,1113672997,1108410661,35645957359,8912894302,280838494,69590046,277115525,277110921,8911619423,100954571,107769483,97642091,25852102541,855724418539,56518682205166,107835027,4138419,4138491,4138611,48474217454,48476315630,1517983121,48575849967,101020115,107900571,97773267,63038446,252172173,7904657,253044143,253175271,856261420523,856261879283,253306359]
def lit88 : Array Nat := #[185231610,185258748,202098774,185261822,741088001,55260102986,101085659,107966115,30321,30337,30349,30365,30369,1355082,1356110,197661541,1356888,197675881,1357658,197684077,43129828,43132390,6327264739,1344340,197741433,197755773,1344604,49441530,43152874,5524612663,5525071423,6330738243,172670853,1344876,49468668,339094,49471742,1346416,197927681,5390745,302203210,305883466,302279242,306080586,9704959050,310625562574,9707974222,9708760910,302346318,76329560,9712038744,9687401432,302871898,303068762,310952729060,9708763220,302334548,76331616,9687421408,302873692,303070556,9691648470,303056982,101151203]
def lit89 : Array Nat := #[108031659,984523,984595,984715,984803,984859,39970762,39975374,168303461,168317801,39982554,168325997,39984612,39987174,168342385,159954805,1259860,168383353,168397693,42102010,1261416,40007658,168422273,5122483775,160089989,1246828,5391803987,4988297,42129148,1247574,42132222,1247854,5393245819,40037872,168545165,4993425,168569601,4995477,5394556595,4998553,168588189,160016063,168618913,280576330,8897554762,8898472522,280980298,8899783754,8900046154,284859953102,8902798926,8903585614,277246030,277311822,277443160,277508952,285040313304,277640280,277771610,277968474,278099802,284859973076,8903587924,277234260]
def lit90 : Array Nat := #[277300052,277445216,8880017376,277642080,277773404,277970268,278086748,8912633448,8888439254,277956694,69524630,285203948014,35650483605,101216747,108097203,804307,804379,804499,804555,804587,804643,804667,35776970,35781582,147333989,147348329,35788762,147356525,35790820,35793382,147372913,143179637,4716062155,4581877199,4716783075,35801556,147413881,147428221,35808732,36859642,35811304,4718355971,35813866,147452801,4718683667,4584498711,4720256579,143314821,4720518731,35830764,143331209,4586727007,36886780,35838422,36889854,35841518,4722222715,35844080,147575693,143382417,4722615947,4588430991,147600129,4472213]
def lit91 : Array Nat := #[4723533491,4475289,147618717,143271615,4723992259,143304391,147649441,4725434115,36079367,4726023963,8628322634,8629250378,8630168138,8630823754,8631479370,8631741770,276228073418,8634494542,8635281230,8635805774,8636330318,276370684366,8637772376,8638559064,8639607896,276479739864,269448538,269645402,269776730,8634635738,276630740452,2174887398,8636737510,34555344757,8635283540,8635794004,8636318548,8636594516,8637774432,276433620960,276454592992,8639609696,276479759840,269450332,269647196,269763676,8634655708,8644329064,8644722536,2174907882,8636757994,1105773585935,67962220,269895276,1079844233,8622100950,269633622,67443862,269830486,276618207726,8644708974,67963760,8636788208,1079849361]
def lit92 : Array Nat := #[3100605708,3100704140,1587676991253,49616473365,24374816,49616475417,97499677,101282291,108162747,869923,870043,870131,870187,870211,870227,139062254,556314501,139086814,4355922,139123662,24788362899,24788821675,24790722283,24791639835,272067438,276219684334,276232267758,276240656878,34541611385,34543709561,34554722685,34558950781,34890852221,34569963905,1106288072577,34530156417,34575731985,8716318481,8661794577,34563729285,8666003337,8636645257,277446518223,276332954078,276366509534,276374898654,276379093470,35389946127855,1116509824495,276521704944,276542676976,8632559088,276622371794,68105554,67679826,270852493,8636725133,277182277191,1105775617615,276377495127,8641302606,8641958222,8642492750,276572067790]
def lit93 : Array Nat := #[8632588750,8644459092,68107092,67681364,1106657390481,34555541393,34563932049,67714418,67474034,270989717,2161114380,17026444,2165509580,1079856405,34563972885,16928288,2159222752,8670451609,1079858457,34564003609,67713565,8636921629,8670482333,67747489,101347835,108228291,722475,722595,722683,722739,722763,722779,722787,25952778105,858955343699,35620683537,1141117593477,1141218262921,286170670543,284977417182,285115833840,285174556144,8913417554,278296146,8913811282,1113973133,286173292055,8909869134,285178780622,8913025620,8913419092,278297684,285241698260,278494578,8915767922,285308811250,279509397,35654465429,35437651607,2228256012,2228354444,8905231820,285241708492,69623328]
def lit94 : Array Nat := #[285304627168,285308821984,8943081369,35654508441,35436242639,35658880281,278493725,8943112093,278559901,8859174639,69877409,278553761,8859076391,8859207487,101413379,25969626913,782869285,782977841,202887504,782990133,783031101,101478923,108293835,3067829,3067857,189339425,227101605,227115945,227126053,189388721,189447977,189456173,227234609,1489232,227246901,189509561,227287869,189550533,13866176592,1774812647760,101544467,108359379,2992027,2992155,2992243,2992307,151592737,155800485,155814825,155824933,4773293,151642033,155839413,152840087,4854048711,151701289,151709485,4854966239,155933489,37935056,155945781,4779321,151762873,4990789651]
def lit95 : Array Nat := #[4781501,155986749,1193665,4738501,4992165963,1194185,4740557,156036049,4993804435,282955856,1129533776,282999120,1132128569,283030721,101610011,108424923,2140067,2140195,2140283,2140347,2140363,143206177,147413925,147428265,147438373,4512173,4718356363,143255473,147452853,4718684059,4584499103,4585678791,4720256971,143314729,4720519123,143322925,4586596319,4586727399,147546929,147559221,4518201,4722223115,143376313,4722419731,4475325,4722616347,144648223,147600189,143407041,4723533891,143417285,4723796043,143425481,4723992659,4589807703,143448013,147649489,4724975731,4725434515,4591249559,4591446175,4726024371,36161719,0xcedd254ae7bf]
def lit96 : Array Nat := #[35511767033,35520157689,279337357,278529421,279731457,278268161,278159869,277234526,278747486,277437022,8880052190,2234704362,69644650,8951410577,278293905,69540976,69829728,69633376,69928818,69568626,8901306447,8905346965,278166937,101675555,108490467,122357,3909675,3909763,4582631275,5387970415,4583090035,4583548795,143246321,4584335251,4584531867,4584662947,168490753,5392099303,4587350011,4587743235,42133482,4588267539,4588464155,5393803295,4588595235,169453607,4589054011,1324128,42146290,4589643851,4589840467,5395179607,4589971547,169519199,168615829,4590626923,4590954619,4591282323,168175775,168208551,4591872179,1325121,4592003259,4592199883]
def lit97 : Array Nat := #[1318045,1076692365,1077264641,8712294397,276780279783,271860574,8642484830,8701794782,269185386,270561898,1076981137,68033648,2178086384,276781983775,8644445280,269174112,270550624,8645756786,269240434,269311346,8711874639,8648992855,272137625,68069017,2162378871,2162346143,67572801,101741099,108556011,3942323,3942451,3942627,260688881,260715509,8345511931,8347215931,8347543619,26053765013,8350361803,814209437,42101311745,10520478558,10524291690,336781305834,10526121072,336844223984,336848418800,42156533799,10523624544,10524280416,10582968439,42155911295,330716225,10526914625,10539190463,329342109,101806643,108621555,3077973,8017506,8017752,1034638241,1034650441,1034691409]
def lit98 : Array Nat := #[8013686,55629535588,101872187,108687099,124333,124345,124349,7001532671,1704290,1704536,6840645,264985505,264997705,6843725,265014185,265038673,1705332,1706102,265057201,6846901,265087829,1648706404,1648908644,1650350692,1650410612,101937731,108752643,2566491,2566547,2566587,2566643,2566667,4854114559,37925858,5525825803,1192024,151719749,4855163167,172712865,172725065,4770213,5527529795,172741545,172747693,4856867159,172766033,1181300,5528840571,1187190,172784561,4728245,5529299339,151333263,172815189,38062511,172821433,37964215,38111703,37931487,172854205,37915119,74028642,73826658,74127192]
def lit99 : Array Nat := #[73761368,294936901,294011748,295524708,294214244,9416923108,9475688357,295355813,9488281421,295071053,9438112079,74024052,73827700,74123126,73762934,294943157,302150969767,9438210479,102003275,108818187,2599267,2599363,2599419,2599443,2599459,38976984,4989446431,4989511975,160144201,155961165,160160681,160166829,4991150423,5125466459,156871007,160185169,1225844,39000566,160203697,5126711691,4992526735,5126842771,156936599,160234325,160240569,155560375,5127825851,5128153555,5128350171,155593183,155625959,160273341,39258607,5128874483,39274999,5129071115,39029263,14818465378,462111074,14831760354,14819776344,462176856,462254168,465068357]
def lit100 : Array Nat := #[8637524247,8603314463,67523624,2160489768,68016808,270354280,270429544,68034362,16969658,67897466,8699291975,277050026311,270805269,269926677,268881293,272124766,67865694,67895390,1089825105,271844689,270546257,67709977,269905177,268857745,278394431911,277052320167,270826837,269891925,268844437,8638048727,2151041503,67215961,102068819,108883731,2206059,2206155,2206211,2206235,2206251,2206259,6197078287,48422376,161032523,161130843,161163619,48435678,193752913,5127563691,5127760307,5127891387,193472959,5127956931,5128219091,161458667,1517145,5128940019,193014263,5129005563,5129136651,48433679,5129202195,48450071,160442915,48302631]
def lit101 : Array Nat := #[284028168487,2227467304,70164410,277891194,8982816762,279324949,1107935509,1141235244821,278449549,8913680269,284029938015,280578910,280644702,277889118,280713566,69839897,1107914009,35663633689,278426001,278558097,8876140951,279346517,1107900757,278412693,69643925,2219182527,69608025,69641305,2218969591,2218838543,102134363,18344602171,573281177,17939869,573322145,18346896011,573371301,26155559647,204337833,204333661,102199907,108949275,98822763,98822819,98822867,172727193,5424541,5527988827,173681251,172768161,5529168523,5529365139,5529496219,172817317,5530348227,62245575,5530479307,249473759,1946793,1941677,174009091,1942621,1939121,5531724571]
def lit102 : Array Nat := #[1934945,13949317801,13949313629,102265451,109014819,98888307,98888363,155952025,4901277,4991183451,156936803,156969579,155992993,4992559763,4992690843,156042149,4993542851,4993673931,4993739475,690847661,157264643,5400157,4994722571,4994788115,5396577,172706599,156248875,172559151,13957734573,13957732017,13957727841,102330995,109080363,98954131,3092413,98954219,204718160,204721492,27093994425,1397640016,1397705808,1400658516,349995348,87436074,102396539,109145907,3189659,99781,3189747,99793,1972560,63117780,7894301,7895477,494526,1978401,1979429,847247801,27110777789,867545082859,330845008,82545744,82575440,331176532]
def lit103 : Array Nat := #[82641236,82316628,20597546,82156394,327577885,82386812,82153084,81891198,81900069,81895977,102462083,109211451,2665379,83401,2665467,83413,83417,206248916,6453628,25772321,825061157,847773113,27127559109,847741393,288967504,289033296,286277712,289102160,9182763604,9183415636,17984298,285367146,9184343914,286814493,286946589,285768117,71933820,285363836,71700350,17935294,71446561,71709221,2286160831,71705129,71738409,71440065,71435981,102527627,109276995,99150907,99150979,205123585,27145481331,13991260677,3497814188,102593171,109342539,99216451,99216523,26271903493,51313068,27161275563,13999977477,13999677493]
def lit104 : Array Nat := #[1673186700407,52211690623,13052955799,102658715,109408083,99282171,205380958,205381741,869692239083,869692370163,14008491102,102724259,109473627,2141443,2141467,2141483,2141491,34823134,139296621,4457557215,5397245163,34826238,5397376243,4457884919,5397441787,5397572875,138423567,5397638419,34901271,5397703971,34606375,285236318,71900510,71311469,9127551998,2300798462,9127800055,2281983247,102789803,25865448763,25865579843,25865645387,24969585,6251637,1560608,10815,11075,10823,10879,9619,11583,11135,11295,11459,11467,11475,11483,11491,10831,10935,8523,8939,9355,9779]
def lit105 : Array Nat := #[10171,10483,10887,8531,8947,9363,9787,10179,10491,11179,11339,30695189963,603457122594,0x65df1b5a4a5b6af77,0x65df1b5a4ae1fedeeeb4b,0xc078b9bfa5eda6a,0x23a66b4aa575431,0xe097933871bbbad28,0x668f824897f26714654f59c6c8bba,0x22677038ea26b2ff,3860437301581,0x2d5b992f69eb48257483e1cf,0x24ac73f26987a84e820788bd96a,0x7c726159e8fefa207ea41bfa,0x334f001cc3ed594faeae7,0xc0a8bea26088709769,0xa4457216dbb4feaad124f,0x2b4b6add4919d6b64cb,68444319,68968615,68575407,70082919,70279535,70476183,2218889,2220937,2235281,105873,3383839,104853,104853,72245871,983875,2302881,2313121,74277735,2335497,27145,869287,2339749,2341797,2360241,2362289,76178503,28780,28780,2892987,607212,77849779,4524,114105,116153,3712215,18109]
def lit106 : Array Nat := #[574683,574731,29254,609990,17748,19028,2486029,77069,77285,2488081,78097,19566,28881,79313,2532859,2492373,2592725,82961923,2494425,2594777,83027467,2496477,2596829,83093011,83158483,83158555,2500577,2600929,83224099,83289643,69069,70093,124181,28181,73193,4073035,2369107,20213,2893467,89056931,2510825,126233,129305,129309,22253,706171,128497,2556705,706227,81225399,32598,637654,81913603,2585385,2587433,2623289,20312,20312,84076507,641043,84142051,985123,2637625,7320]
def lit107 : Array Nat := #[84535259,89253963,84600803,84666347,89384939,89385051,2611001,5784,83912703,2631679,2631687,739331,739339,2626365,29249,660210,20850,2664527,662234,662746,85223551,2662213,86345,952595,20053,86698267,969043,985435,2894179,89057643,89417,592139,592139,89254275,87157019,89319819,2690889,2702157,88397,88401,608571,608579,2795847,624967,4916,18521,680136,4872,625031,682698,625071,683210,683722,684234,686028,87943643,697038,697590,698104,700110,712910,91253439,700662,713462]
def lit108 : Array Nat := #[84285,118125,71021,71033,17089,2206303,72061,98669,85457,2800497,31345,31433,2802489,73017,73021,118133,86389,86393,2806725,17009,68921,22073,22141,98677,75217,2814917,3975927,17097,68925,68925,98681,24386,30018,120077,713208,4536,17937,2854721,19009,19017,121157,21573,21525,31965,2370467,7734,85465,2871065,123213,1035219,31318,31318,2916133,32393,130445,76177,2975637,2979737,26494,5694,22569,25341,806247,2469231]
def lit109 : Array Nat := #[73359395,73687083,3514475,3547251,2793643,2826419,917707,2531563,2105627,2138403,2171179,3514835,3547611,77619683,78209523,2794019,2826795,3580467,918083,2531947,2925171,2957947,950923,2106019,2138795,2171571,787139,2794411,2827187,3580859,918475,2532347,2925571,2958347,951323,2106435,2139211,2171987,787555,541859,2532763,2925987,2958763,951739,2106851,2139627,2172403,787971,542283,5680,6320,19312,2107243,2140019,2172795,788363,542675,5684,6324,19316,542987,5664,6304,19296]
def lit110 : Array Nat := #[22149,75141,2911109,728312,728824,729336,2921281,2923329,2927429,2929477,126225,100625,101649,127249,102729,103753,104725,128277,129501,105753,2974489,2976537,2978637,31610,25210,25466,31866,102685,103709,2956061,104785,128337,4140091,26454,743638,744150,2978597,2980645,2982885,5634,6274,19266,749272,749784,750306,410512,52544431,4831609287,1743132,211100895,6721495527,1250092,385836,314540,1251180,1257324,39972332,5087265311,43090479,551316087415,4832092847,289198,420746,420756]
def lit111 : Array Nat := #[420796,1682977,485806,19931849575,5007440,173286327,4832683087,426396,426652,427292,427836,1711137,429468,646080,160059328,173928000,43708446,49285559,33714142,49285575,49285583,43970610,33717746,33718258,33718770,134881117,176799841,176930913,177062077,151383973,28272748023,337542,337546,337556,337596,1350177,337590,47695487,19932964567,287274,295594,296234,297660,1184298,486024,17832716073,766501313,47116676,36736247,36736255,36913604,35865546,35866058,35736863,47345940,35867604,36146487,483646,1250192,1807248,385936,322704,1283920,1284176]
def lit112 : Array Nat := #[1779008,56749504,443520,5073933,379686,1779345,7110969,7093637,36029431,462126,462254,1837166,1252398,469902,1815109,7958089,1530388,6121557,24451561,23654459353,31026537,500746,501386,501642,501898,503306,502410,64144607,569312649,4360,274312,1082696,1053448,1167752,1152840,1446280,1157448,36860872,1234440,1463816,1742344,44070408,151658257,7031112,176933192,177071432,410504,7615865,5541241,24713713,377916,378556,378812,379068,380476,379580,2037393,180822583,547503933,1561614,1562510,1561506,1315849,1382921]
def lit113 : Array Nat := #[1383945,1384969,1971209,1741833,147505847,27330013,875390941,1791008,1322592,1322848,1323104,1585498,1585754,50547999,1890334,1586270,1581781,435616,4352,274304,1082688,1049177,1058370,1064514,33708994,1052684,1216524,1051805,1064780,1050438,1146973,1054790,1147045,36702671,175489089,175620161,1234432,1055064,1441961,44068888,134876945,134878993,134881041,7028773,176930853,177062037,335924,335926,1183762,1051730,33728978,33729490,410496,1638469,4255049,17656117,17641781,5508493,26039565,17635825,31550825,24240417,379280,379290]
def lit114 : Array Nat := #[379294,379298,379320,379306,1418897,5669177,807873871,25494845,762807613,58914292,7368041,1846390,7368993,467982,468622,468878,469134,470542,1873477,7951945,620047165543,329000,369960,346024,346658,492840,436756,1419349,5695769,610246917,1322314,1322570,1313469,1313473,1856154,1872538,39012314,1888926,1905310,1619274,435594,39144783,825081605,26402024919,7428,695748,7556,18500,19524,699332,174763972,174623431,174764996,174765508,179815505,143272679,176864196,143272695,144616199,144616207,4582533919,5378,45641918,34792446]
def lit115 : Array Nat := #[34792958,35113887,45772990,21826,183747093,138587095,138587103,184140309,184271449,184402521,184533593,184664729,184795801,5996098,1313793,1053466,1054604,1054860,1966156,17996,186502185,186633257,186763852,7096908,6048925,187295564,187419901,7161670,7227206,7292742,7358278,7423581,7489117,7554657,7620193,4642213,175494721,548003649,191089496,191223853,191354925,191486296,191617368,191748265,24560406289,24593962769,769109285,43185140,43186164,43186676,46628242,46661010,46693778,1354870,6047826,187419730,410638,411278,411534,410530,413198,412302,1644101,8083017]
def lit116 : Array Nat := #[27866457,892172121,183887397,278564,262820,264476,1057889,46428196,346368,1644049,183074262,925279743,1082948,1087812,1093700,34816452,1088074,1093962,34817994,1088348,34819036,139278177,271764,1086665,1151282,1479346,1498268,1151232,1114213,1114305,35865024,1055306,1061194,33639711,1495068,33770460,135083873,345472,1389120,4480086,28953909,925805943,191088196,147547588,147548100,4485477,143503205,191743169,7559754,192147786,6118236,1383510,177059785,6116977,24497461,776688,212723562,218829495,80349,80353,80361,80365,80369,1923644]
def lit117 : Array Nat := #[1714046,1940012,1714274,54739039,218374247,1219120,322096,54657255,81373,81377,81385,81389,81393,7688572,6771070,7754092,5335138,1282416,539205679,7958045,4354077,138458909,138277405,4201973,103211371,779750,779730,25552209,6385677,25498101,5539321,213512241,265075146,24188,24190,24172,3089063,1949538,62079431,141817377,1220010,484266,247767583,61997671,24444,24446,24428,3121831,2088482,63128007,141817889,1072682,492458,154075679,63046247,3129089,142070382,4352585,139010607,144560754,172491439,103670563,783334,783314]
def lit118 : Array Nat := #[508306,146923345,146925477,1147754,287934,146943829,224969271,442790,442770,144557745,146964405,146976529,147563191,1115649,1377793,6442090,1613118,1613100,6441473,6505852,6505836,6504540,208323375,784858,41208280,6865683447,29794,29786,119073,4285528,1287256,841261991,210371575,785902,4348053,138655637,151119218,212337743,104129747,104129795,214947885,24678,24658,98641,98725,1185805,297126,297106,151238485,151240621,296614,296594,151259057,151261109,151263065,1181778,151277329,151279453,297860,297876,787444,5462065,1367330,5462717]
def lit119 : Array Nat := #[1365684,1366922,3151637,64161703,2007573,2005525,502684,2004054,2009430,155831674,6895110063,215477857,788942,842192,172090960,695703813,157935218,1675300,3157805,104523379,104523435,6907642832,82189,20582,20562,82261,82349,39979287,155814223,160007941,174834252,175492141,320294,320274,157928625,159756213,6966361,1119012,160146935,271108,271124,3161905,790516,49416479,197470551,197175695,139184567,197503455,197241327,1552206,477070,6208805,272266,101246887,42093024,201940777,137103767,139200959,201975597,201979661,201985841,1574222,272160,1398176]
def lit120 : Array Nat := #[5196698511,30683100047,101312431,663163193,18336639487,18341881759,22630508455,632754541,5378425,20667575631,966928087,975316695,5544078407,886857985391,104916995,104917051,101509135,101509191,54162090,54164906,101575319,3174253,2730131,216776810,101640863,3176301,22640519767,708323983,22642092695,5528938,177162255,177162311,22137197,3178349,217046634,889008483663,3180397,6949638634,3182525,62190532,101902999,1129473,101968543,217570628,6962172410,217575290,30688998367,4493689,934423887,967419793,698847697,4589155311,105638755,105638803,105638963,105704347,105704507,105769891,105770051,3198837,6983077111,218225153,62346247,3200889]
def lit121 : Array Nat := #[212421887,756520193,850208629,248687951,214519047,857746719,858599285,858729783,248720727,3209165,3209169,135540681,102755695,102755711,102755719,876071297,28033535949,244125154,106294683,0x2d73556902dc17dfff12aeb,49744999818633,0x62122dfd1bbe8,7046321907169842,0x19125520f96fcd06897,0x7f627ee396ef1,0x6289b889d7ea8,0x5c0283e64f41,0xc0bdab6a173c94f00f,0xe8c4c9721968bd99,6542104988290881,0x17197bb14da7c6e,879945006655933,0x33a128bb381fd2914cd68,146049366184,0x292c2c43771a0ee44de3fb,0xaa886d94266,0x44893af445bfa,0x674a1fdbcf77b9,146054373352,0x4cee1440a3693a45d61e1d7,0x971d41dfa25d306453,0x22441320f529aa2e8d5,0x22441320f529aa2e8,0x22051505f78df917d0,0x52ef1315cc3eeb9aca0a7,17965608,26535333007111,17828008,0xa492b0b899a796ec75e7db,17828904,6639225300665,863923448933941,882560720969533,0x24bd076c8cf357,0x327c131cf04a62be457b5,0x252b4be882218be44b,0x644be88829b5,21498032,0x644be03029b5,0x320182f2d71652d323f,22012850421,2207729002805,0x423d611e0c4afac0669f2e78d265d8d2b2b25,0x2677f5a0d621eb97]
def lit122 : Array Nat := #[557335189595211,0x555b77f30b781faf4f96255de41f61,0x276b97b817d9401690b,0x276b63df8abbe5ee983,0x15548fa28fffe797857974242d13e70761,0x216d4114d5c6cef6cbf450b9535,0x326ae4a4dfcb7ed43,0x702a1e08efe3ce8ab93,0x5b77aa823425e48ae2d5b,0x133bb817d9135d4e9e,0x6463996bd49c3e4ae7,0x6409b77614a9c24cb629af4d24f15f,61616948081,6650894075249,0x5c0283f2241def241,0x324d7dc080b3ed94f3b2bd5cea42fd178705e5ae2de,0x324d7cceee04059f6ca79d95eae78afa8cef85fcaa291bf870,399350500702,2150956002,0x18060908145bf28fbcc,0x4c286623eb5b4d,0x8491b7c7aee8715,0x2741618554ccbb778654,0x403a01ab42484b0c2bc,0x4e80420c1da95805854,0x44207569afec46f,0x100e806ad09212c20c,0x460a36f023ef15,947608742457,0x88426acf6e51072,21461637116281,0x13a0dd354d1d0a88212d3739,0x403a0dd1084d1d098af3fb6e51a4109b1,0x80710ee88426ae84f4c579ec77ed02d88aee51a,0x40388581ab42484b08,551290275541,0x21080206142a2131fda4f34a9319ad,0x4200c292aed5b49e5498ccd7f27d,0x210c200614c2957786601ecaf91,0x210c2010206142134b0,0x4211022da2a49322f8d7ac423ad,0x4c1e6175942e0a7,0x21183e655fae3cc2f1af58846a17,0x210c20042ec081934f49,0x421840085d2140c,0x421840182174850,0x210c2007416185120ea7c,0x4218401820e21312,0x8420071099c1486f8573c,9588157768382117,74416048098740300,0x4218401820e21,0x42184026320292c10,0x421840083a63204bc,0x108610020e98c812,0x421840085d320710,0x210801c641c1486f7217c,0x421840083a6320,0xda949eb4ffc47d6b63f3,0x215a81306a4830aca67d9f3de15,0x421003a60d490a9f0a,0x421006083a63035243c,0x210c200446cc1a92045b58a,0x108610060838c490]
def lit123 : Array Nat := #[74379822948339466,0x244dbfa705451bc77ea,0x108610060838c4bc,0x21100a1a1db307988a4d8405e,0x108610021766050d4ac58a,0x201074dbd24dbb1de04c7a54a579a,0x4218401820e312,0x8421c7253c4a82b9d6b6a33,0x84200cfb95f9f3de4277eb1f,0x8430801c72e30aca7907d,284570349191,0x21005ad14bb7f9baa,82451602401252,0x108610038e5c61594f7eae7d0,0x4218400e98b5cf0a,0x4218401820e33c,0x210c20074c72e14811ade,0x1e18aeb8b9bfe85ab61,0x2109c21bd8afb6cf0e8a21ce08e403,0x21080389b758a437a1b20fda,37455083259799,0x202c3a49fc5657d,72081156554381680,0x1086026055b81d95fe2a69e4f415,0x1080055b8919269ba5c39f7d,0x2100702adc48029ba128e7e070,0x891bb7aa4993d7a7b2c5f,0x210c2004468eecd13d14bbd52635e403,0x108610060838c290,308138609257242,0x8430842e8286ac5076c06a,0x18d716285570a83fd1e,0x4038156e134270,0x78850920b96ce4,0x4218401820e30a,0x444dbb3be0542ea33,0x101c29bd0b1dcf7a674ea28dc446d4ebea,0xb8e28973d5265f0afbfd1e,0x440087136ecf729bd0b1dd12e7a624d7e99d3a932f51bacc2befda,290687687885708,0x483a6de92632cf95b8cdc84a12ea,0x89ba41d36f4d5a498f6cb3d45919,4541995123214,0x210805cd54816a03ca,0x1084037582166e31aa90,0x421840274c6aab0a,0x4218401820c6aa,0x84308018c2b40ac1e15,0x8403487494bb75294352,0x4218401067dc03cf9e3ff,0x210c200b2d2045b2d2ac7f5419,0x10861005931ad102d29e,0x10861002164c6b440b634a,0x4218401820c690,0x108602c4abb01c8df623d715,0x4401527a356f27d,0x80125251f6723f3aefe70ea52b6dd2,74416049120561930,290687687885594,0x210c002e2ccc935a57e793d236e3ef1d15,0x4202e05649ad269c293877d,290687687885584,0x210c012dc02b46dea,4541995123212]
def lit124 : Array Nat := #[0x842601cb5d5e78aae62e7d3,8813343230916,137708487983,0x210d8282ce09cca76,0x80220fc84a507a518fe3f3,0x100818441f90e882bcfe949dfa12da,0x5b16fcf58d92bc75f00f,0x402021901167234c,72198908130204813,282026984883612,0x40202190116336,0x200430872ed0a2c2f43f3,0x100810e3134c6c7a99d66be42b2118ecd4,0x1006a185e877b62509e09b05,0x1008086117167189a62bb63a50c2f533a920fb5a,0x2404226bacd7c856423ad,0x80718f53074fb7152dd05,0x402021a66e22c7189ad5b315db9611d8e942830bd4c1d3758d,0x2b8bd0f6401c919,0x8434888750c2f4fbf01a9edc921,0x210d337116313516eba9b7859b7f5e2400f51,282026984883596,0x1396df842988a6c70f3879cb9a2e73e66f,0x100210e5b7e10a62bb34c5c536387f270f3972e59a2da,0x4210ec021635b21,0x201010c7222e2cec285b17a301d0668d,4406671638806,0x84360a02344d3de79f,0x200d825ad0b43ba7be63b6,0x200c22e3d0ef3509c63723b31705,0x8040d8322f222e3d85e87743fcca17a13934c506e5b9fa20fc74c,68854244356,1075847568,72766943459959626,0x200d429b4b7e64852531f2178d,4505912695588249,17601221467141,0xb08d3a4bb203d27e,17626687184025,68854246812,2200401543429,0x84a8b133cc98bdf49,0x210d6a4ad3b1c0a74528e566a,0x4020219a7699893ef829d14a39,0x201010cd3b2c0e64b624c,0x10080863db8e998d49,0x402021a16ed3b5d325b12b0b8d,0x813b6a4bb178d8e65ab25afdd9c3a4cf7ca,81101825459811303,0x10276d4962d8bc6c732d592d7eece1ca49,0x204eda92c5b178cb4426b3ba52b8ea,0x80404308b6cc73,276273983258,0x4008651a5ed2b033d3a45a9b2e6b70cc,0x10021a8693d399735b878136da,0x48086695819cdc3c265efcf4a07ed5b,0x80404340b4ac0cf4e655ade6b70f08d,4406671590838,72681678527641,0x404d716a698f2815aed49,0x1006a164d716a698f2b1415a,0x40086a0459b16e1930f2d05,0x40213531e50e933da49,0x1008a135c4c7a29520e933da]
def lit125 : Array Nat := #[72198907343866925,3037668659727,72486983817057354,0x4019605205f69dfe48f1b7,0x4008691388b18af3d8fe609cd94148169c3,0x40086913d022cd8b5d70c6505,0xa02cfa72b7a921,0x80c2360d022cd8b5d70c6590a,0x4021846113579eca3a1db9f3b421b21,0x421845979e273651d9f3e520f,0x201010c22c27365927cf51f9da,282026981811980,11334362315,0x10080a811b16e2d4f02d,70788070512970,0x8041dcc6116315d5e7b924f9da6e7e7d9,4406671590812,0x40a1412675adf1a,0x40f15323035e4af2a,0x4020218458b4c,0x40086116318538b706aa,72198907343590042,0x10021a811631851d2dc0a4aa,0x4020218458b4a,17626686363181,0x80404326d6be949cf6aa,0x201010c22cfa5273da,0x2108bd7887a46f719,0x1002504c97ae606c43ca4aa,0x24043089abb5aeb35f,72198907343604429,282026981810954,4406671590796,0x201010c22c5345ef,282026981810842,0x8016088ba26f2b76a,0x4020218458acd,0x40206c11176b44dec3b,68854243606,0x10081a8b9504617a1fcf5b9f30a6da,0x424dbb73caf2a,4406671590028,0x10083b98d3beaa30bd0ee83f4eba7bf0,1075847556,0x40a0c4f6e3fb29,0x2010c2350a18b56c54f4b867e7,16810118,0x180a3103bdcf7e22549,0x8101463485561e9dee43f3df894,0x100280429a4c690a9c,0x10184ee7008d17310a864f66394,72637640609353,0x400a01046a307bebce2905,0x403b9c0218d183cd4f4fce029ff,0x400a010a6931a42a,0x400a06b4714cd,0x6011450709413ef0f,0x2005008a2868e26fd419,0x2005008534868e26fd4,0x400a010a7d690d1c,0x2005008b21a00829c64cded5b,0x2005008b21a28032a0a719,275039728748,0x400a011631a434394]
def lit126 : Array Nat := #[0x201994c323fb61b6059e660b,0x100431a3d3a6191fdb0dbf302cf3,0x8194dd4b1f4624ec5b05,0x10023b2096a199dc65fee3fbe186dea58e60b,0x400a010c68f514e09194d3bfdf8,0x400a010c690d0e0919,4545517888181225,0x400a031a43209d19cfce5f8,0x400a010a58c690,388302767742537,0x402946872abd29,388680097342793,275576916572,563240402819845,0x188a436a199183d,0x10a010a33d6e62293836a1971938,0x6010a33d6e62293836a1909c64,0x100280428c6bd6e62291d380436a,0x80140d28a9b85b9d037817ce5f8,72637935771943,281646845223706,4539952989994,0x80c3b248383bf3172b8e76f2a86305,0x80139f3174aaad4ca9ec,0x4011f52726df72aaa2ce7150442e3b3,0x400b611f5241c9b7a8c3d74ede4bd,124001281,0x4061d9241c1df897861e05,0x400b611f5241c9b7a9c30f48797,0x8014023ea483936f1d538,0x100211070a477ebd15,72101592386839580,0x100210a312414c836a,0x88a22f8f591d7,0x84218a22f8f167ec,0x1202d843124140d45f1e51,0x81e24ac3df74cd23244b29f3,0x40f111461eface9719a45d645581,0x40084314d9019545f3861efac,0x8194ab0f335cab52825ab,0x4020210c49053640729545f38,0xf8a81be0a9ad800f8f7a6fe2,0x24042189281ba0aaf4cd6c51,0x210ac8bad6dd3ef,0x4215917589536735b3ef,0x4008a7d5321535b3a5c5d64e1c981,0x100210a7d494c855616bd335b18e7d2e2eb22afd387c9,0x804a2b22d73f9e88e483e9f3,0x81e2214a0a9ad9d2e322d7393e7a2,0x4020210a69312414,9093014399466,0x8891cc1a8edc4cff2b93bd,0x10841131239864fc46adb721,22071308989,0x8862412f3e3da1ae51d7,0x4041e72fbd50a6aa847,0x80108a0704b0f2ce5270fd3df,0x203cccc45636df201431fd3a847,0x200420898920704b0f327e2d2c,0x4048e8961b7ac5ddbd,0x80d4b529a090f28091ac60edb3,0x445261b6a675eff047,0x1004526a5c4b0dac0739529a090885d08f538a034a46b,0x206c2089891cd4b8961e6d8bf580f6a9ef39f9529f48266b21]
def lit127 : Array Nat := #[0x1d8c48fbedac234f7d8c8f5a23b751,0x400a010a6931240278,0x1002804592382454d58be807,282026949829392,0x402921338ea02d8b9ce5bd,0x5016c54ad8e5ff2b721,0x20146242671dd5833b172b8dc,0x40092520cec5cae30105,0x8500851897adcc45310f3836419,72095580123356970,0x4808c4960772b8e06f02f51,0x103c688a0756558bb293ee53efcce2f29bf,0x80114951114eab1765269f70f29f7e671,0x80114951114eab171c1b269f70f29f7e6,0x200452544452b03d562e38364d3e59,0x4020210a312a38,0x8020ec19c55c,0x60cf0379b872a931,0xd0b93fb291e39,2269935543375,4406671091084,0x10028042845f695069c,0x44615b4f2a971ec59c9,0x80d70ab619be43eb6781,0x4008491068ee185156a,0x40084615c8d70f28aa5b745c9,0x1002804590015257419,0x400a0116a591068ee14,0x2004248834700b07b34a9e2baa,0x4008468e01e187827419,0x10028045a96441a3b8,0x100280429641a3804554,0x400a010a5a96441a,281616882673578,0x4020213048e61ef096e571d92260f,0x8903638982c77f1ef,0x4020213048e61ef148ae9ac0d,0x4020213048e61e45f148ae9ac,0x527bc25fde8d5e057,0x10084127bc5207f6e253dad8bcccdfa0d51,0x80c3c4b94a89fd5482ffb74c72f3d7dca8283f,0x2060830f12e52a41781fdba6b5b13979ebe,0x402021304123987917c522fdba6,2216821031,0x10080842b04123b8522,0x3224f31ce2674b5f387c9,0x200943224f7827f555778aade6c639b5afe62605f1770d,0x4020210a590e14,0x2224f68126ae31d7,0x21089db26adafd521,0x2004208e0824730f04c5638c0bf259,0x100808411c1048e61ed0262bac0d,0x10021044ed9013521,0x2009824c3da04c0d87cf5951,0x100808411c1048e61ed0262bac,0x80234a91cc352db62580e72a53e9048d64cbc521,0x1002c12e18096a1f5a24cb5951,0x80160970c04b50db6c666fd68932f259,0x20042365c47048ee18096d253dad89cfca94fa41d10d,0x80208d2a476cb012d4b6d896039cfca94fa41c521,282026949829688,0x84230ac44e15b04ff217,0x8010ac6c6fd37e9f3,0x10054d6c681a95ab93e19d]
def lit128 : Array Nat := #[0x1002612865c3cac089ffba4cd645b69,0x400b8118561af1434106f99,0x102895d9c45445e457,0x40d9c45445e063,0x400847262865e9ae1e57681a15,0x200420c8b2b1ef4dff48efce,0x80b04238d0f7a0,0x4a5e5eccb5aae725,0x2070c2b0d29616bd395da64ecab659dad99,0x16b9a0907d7264d3,0x405c3ce932c57f446e4d7,0x406198a5e9ae1e5766b9b2ceb4c5315,565978054476766,0x81418e06f8a2a2f23a0212,0x101c98e8bc40455672ba1df,0x80118e4ca1d135611e2b67,0x80139aa47c9315725,0x10023047035489ab08,72765800019214994,0x100272650e89ab0ad854fbe64fe9,0x10034e822b0f457b4f061cbf571,0x1002703543b089ab0a3d2515,17297989097,0x211cc576ac28f63aebb21f,0x100231c0d50e89ab0a3d25,0x202c138a10952292d43e9,565978054476778,70442858102133,0x20702381aa40300e2cafc8,0x40e1c0d530718339503799,0x101c9943865c9b8ec519eda15,8843407101199,9016222614843336,138178235659,0x40b886a95a4b465e891e1a01e4,0x8010971113412b93a5b0b465e,0x4210c4efe80fb1,0x2004234d2620a83f139c91e3737f7a,0x2050210d32dcc644a43e6a5f79bcf5e9,0x3408864620b246f86df,0x226845921f9238eecbef8b1af,0x200422023a11134136168ce4620b2247e7,0x80108fad34a883f139fee6f43f3,0x40084117d69a465441f89cff734e7a,0x4008443544747dc0889a09b0b484654912,0x200400f210559f127a,0x1d08191d99b4d76f1a7,0xc2e84108cc9f17bc1463b3c5,0x4008443420846540592c7e39,0x1002e04d511d1f7022a09a52d524,0x2050221a1166462cff05f243fea6df,0x80108808e8444136168ce462cff0502da5023bb3915,0x1028110d0888e09b323167f82cde24927e7,0x2221a003c64c58ae1a05b4894e3bbc9,0x200422023a1111c13616908ce462cff8014352,0x1002110c8c62afea6df,0x80109a104233f17bc7763b3c5,0x2004221aba104232a7d15739,0x8017025ca9322a,0x8017025cd17612069176ebbf81e,0x4010662fe6d0d2f51a95897f,7322861363062655,0x441a747e71a09f,0x40851154662fa99b3b434b123f3]
def lit129 : Array Nat := #[0x8023090348ae753147a74aba3fb89f12,0x2005c097345d85f481a499,0x1002e04b9a2ea5b6120691e,0x40084117d1a469469fd39f12,0x400b812e68ba96d8481a4,0x40084b9366c240c1aae781e,0x8017025c9b3617d2060d99,72094077119653534,0x1004206c562f8f4cd5e4df,0x400b812e68baa4c8,0x40a0c2a2b085ef10868634140dcedd2,0x2004609715544d2fde96481e,0xd0221202a9918cde246df,0x18529a3a439bdc5,0x108440a68ea59015439,2347302954719,0x8054412a7883f25977a10fa,0x2004208e8544d168ca9e00a42ab259a3676ecabb7,0x2004208e8fa544d34bec2d19914f00685289133a10e68d,0x2004208e8fa544d34bc26c2d1990154f00685289,0x2004208e8fa544d34bc26c2d1990154f006852,0x4008a8ac21837567a,0xac12023815610c821faded6555,0xe4fd5afc78d6525,0x2b0422023815610c862267c9f843f5bdafc78d,0xac118808e05584322821faded55,0x8593f250eb5f8f06725,0x2b04608808e0534b93b086450076133e4cc943,0x56a0a215b1c80a8b62bb36555,0x202d41442b639015176b1c9f928ebb365,4421703608608,8060271043922,69089118884,4421703608350,0x4058212a05011e3d0a44a755,0x443141f9421aea13c43e213,0x2009a3ec5632dc3414c5150627e63509e403,0x100c11011d1f62b196e1a0b918a2a483131a80f,0x2004268544d1c5a1aa2503f24a80b,0x4058212a80052,0x111a8060ee92bbf25,0x40a0c11d2a692d210183bc55fb5263df7a4a765,4527824494920021,0x400b4aa00583b89bfe6525,0x10160aeaa00183b89bfeed4165,0x6805db244df6a2abad25,0x565b1cbfc4276200b,17686814433281,0x10214c2a268e48786e45ef2f3a489fe052,69089118880,1079517482,0x4008c12e28649e,4569999478,0x20046097143317d2,0xdc028b02e803ec5e,0x4419163debb3a057,0x44b86014581b44271ef5d9239a1e4,0x2005c08c2bb86826435e,0x400b81185770d0084d24b7f1ef99,0x1582304b8a018155a92c5e,0x1582304b8a1a06d556a4,0x80109722c0931ef6835e,0xd020c8b12ca5f7,276356472917]
def lit130 : Array Nat := #[0x2005c3094341b3cb8795335c1be6691599,0x2005c09726cd84a1a04191e,0x200422a8c6d94984d62a7df1d,0x1a041a26740ce457,0x8017025c9b36128681064,0x80170230aee1a04199,0x100212e1a0d906669e,0x40a041a2766a75a5c4cf60a2a1cb,1079517472,184750738703,22544516,0x40518087535f9,0x100c2921d6e44d692c33,0x205443adedcc87d6cec33,0x20046545392a2c875bd3db915,0x100c512921d404d44677292c33,0x2004654a252864a8b21e,17602142307602,0x4008caa269c21459431ad9ce,0x4008caa268a72545b84287ab286315,0x100232a89a51297085124e,0x2004655134a252864a8b708,0x40a0caa269458ae53c6b36ff12,0x4089a29832dd29e22db89adacafdb76421dcf8b0cecc0c9ea3715,0x4058caa26944a60cb74a7915c4d657e1d36dd908773e2c33,0x80e26bb2b3c77e15,69089272478,0x40a2241c2944ac2141,0x2005544d20e14a24c33,0x10aa89a41c280512,0x80134a252e15aa7a7598491d7,0x1002e2a5129dd70a50e,1079519900,0x614a74c0b4649576e40eccbde3c7,0x8013072729d02702d5b1a50c64948,0x10144a74382702d327f880b29215,0x10023226944a72d0e09c0b521e64f25292,16867498,0x100231818849c40e,0x42318188480710,0x40483f0c0c424e364ce,18194717895915,281672949466268,0x100641f9c77f927c6ffc7a,0x814429831083f40e514b6d29ac7779f9,0x20510a60c734a6bcec87be880720f,0x34429831cd29af3b100c1ce3f3,0x80118129a73d100fc,0x100230648e094d79d8e7a,0x6802be4f3b7880f,0x400b860621240e,0x8013095c87ca7dd95e,281672949466256,0x200460c4257364d34e,4401139835410,0x100218f7640d6a50f65f3b5963caffa,0x10023181883b85d6d43a63b39bc5658e738f,0x100260635e1dd750e9ccb261f,0x406385d4043a732c986e00e0b339,0x4008c60620f5038d785e,0x400981955070e5167a,0x101818ec3454c105184fc45b,0x2030338761a2a36cd820a309711d,0x2004c0c4387609d751b665d]
def lit131 : Array Nat := #[0x2050310760ea6eb29,0x400b860621070e,0x2004631b2049fe900fb2b87,0x80118c0c7bb20d237ba,4651421475791015,0x400b860621071e5d,0x80118310830dde99d60,0x4058221061bcdb2ceb35b1,0x80b04420d23d96759a9f3e37e0a7,0x40582210691cdb2ceb35,0x40582210691cdb2ceb,0x4066597591dd39,4421704550174,69089133596,69089133598,0x400982305907384bcc19fa,0x20043109d73824e47765f751,568512986769333,0x80630361a391d83f028c7860c7,0x10023181b0c9b4e79c11df8147ea3c3,0x4008c606210d3051b53ae704bcc19e65d,0x10023181883d42e50e,1079517712,0x80118c0c465c3babcf3efac927c74d5e,0x4008c606213ae765c2bcf3efb6ac927c75c,1079517710,0x20046107ad935cbcaffa,0x10023080195265a7be0,0x10163086c99a1da165cfd945,138178268395,16867464,0x81418c15961d21ed263bc0dde,0x8031dd1e0d0f6897d551,0x40a063b0e8f0687b29,0x40a0c60628ecaa70e92,0x4008c6062903ba4398f1de,69089166266,0x131818a40ecaa6649e,0x102831818a40ec1366f1251c,0x3418565378f322403,28632291582245,0x8081c9a9088ea04c39694f,0x80118c1481c9a908bca25e0671e3bf1d55,0x463934256413e817,0x263103f1f7d79e227e5,0x100231818a40e99291,0x100231818a40e992,0x80348b8e6916cd442e47f,0x4008c6062903b8669125,0x3523a6afb504dc0b1cc4fe053e5,0x80315527a3a6afc13571b59c7826d09702c73,0x8011831481ccffa93d1d49fd8ef9abf05e,0x200463031c3bf60a8bada6ef,0x185318293744744cf7b38f81e539,0x108c60a4dd11d558efb6b4de97de71f021cbe5,0x160a4dd11d133ce3c0a62ab39,70747306234197,0x84854885f9509702b57,0x4008c60640e3d911dfae73505e,0x210c754e1f20a8b57,0x30a6309bf1f7e0489e227e5,0x80118c0c70efca6cb5315,0x2b18c65868a08ebd240c6213e5,0x1a07405b6d65fe5f7]
def lit132 : Array Nat := #[1102330594597,0x8103c9580ab8be806439,0x4c4ac18159fee3ec89af,0x3018958302b3fdf53af1d7,0x408120563fbea8aadb38f39,0x4098c4ac18159fee3e86a8aa9af,0x404bb9dcd21ba217d6ddd22fa60d28682331,0x81024374c10beaab6ee917d306943b9,0xbe99ed37621f967cbfe4,0x17d4ddcbfdf8e217,4305978885,0x200c44f1dd636edcf,0x40830792b0619c8948,0xc0f30736afb5a2ea93e1,0x6031e4869dad257160e,0x60c1eb328539e1d90db9,0x2017acc676b4426e3b08fc1b32a8f,477697930143332,0x657ee25bf55fb58d7af0ff117d400f,0x8100c635b2bf712dfec23f253d57ed630d5ebc3fc45e3bfed,0x1020c1e4ac1b285d84620d,0x1020c1e4ac1b285d8462,0x40b0672655874c94b7e2282dcb0db9,0xa560d926fe7767264e64,722992567189457,0x809bf310e992ec9ab21,0x10204ac18672252dfb1b08b882c9f0d,0x1020c1e4ac186722585,5777703637200729,0x3060f25664da71cecfde2067d1,0x3018f569e4ce63840cfda46f,0x204183c958365d369c94f60e7e0d,0x100c79218c6b580109a1ac65322ea5a3,0x1020c1e4ac18672253a2d1b9,0x1020c1e4ac18672253a2d1,0x1020c1e4ac18672253a2,0x40830792b0619c894e,0x4080c79218c6b4f9e23222170160262,0x102048619312510b80b0e54aa2d93e5a3,0x8090cd233155d8450540dd1,0xc032a88b845bed,0x81060f2560cd2325,0xa594e97cc35acf1d7,0x8090d9358b3a759,0x10067265586a0b59db7af1b9,16820230,0x2018a2c342e57ed3ac6bc8,0x8067cc18a13dd42555b7a0d,0x98a34342dd63be02525a3,0x3060f256289df1c8ce4d0b756de94d1b9,0x8062898b42dd627f177551db94a8063,72633868234331042,0x40830792b144e,17730476776866,0x3018958a280bb15985,0x2025dcc792b1c59688,0x4080c792b147659,0x2625658c80a94f,0x204063c959b20d8ccba88c77e405,0x4080c792b1b9e897d906c5a2eb53997585,0x102032c51d805b48,0x204063c9584bb33dec56a732a419c4414fbe1db55,72623972629683636,0x101b9ee345d6a79073c8b71af]
def lit133 : Array Nat := #[0x5b9e22d2b5579b9,262816,90246233,276396388198,0x1004318a08a529459b15da64,0x10043142d29205aea2f29a1c827c78d212b8b,0x405824043196820b6a15,0x110168ab557de1272131,0x100263e2025a7c490d,0x880b455aabef812189,0x4028240430ed222156a,275159484593,0x405824043196223c15,0x100a09010c3b4888,0x2014109a32be8fba019a4,0x4028211865a263d5d9d,0x5011438a71574bffcb92d0f,0x2014120230769400cd8b34f3d5d,0x80504232d07a68745d5219d,0x80504808c1da500354d8b34f89,0x100a0901183b4a006a6a631,0x100a0901183b4a006a6a6,0x2014108a54d707b23f,0x40282118657fdf2c2ba07c9e3217,0x80504235c7c9ec83d7,0x8050427cd7113f392d2bdb0d,0x100a0846195ff35c2efcf2b71d2f6d2d0f,0x80504808c69f74d70bbf309721e5,0x100a09012e634a3eeaa2d6b85d,0x4a404d3e39e9a83790c25e24397347e5,0x80504809a51f75535c6ab0afbe0de4309789,0x100213a4e765a1d197fc8612f3979cfcd1da1f24fe5,0x40282404b983b4a3ed9eaac1,0x80504230702d1f7476f,0x100a09012e30ed22,0x8052025cc2937f22a9bc,0x4058213a4c708a9a,0x101010c6146572ae130684315,0x40282404b8c3b422a,0x405a144325be4252d866,0x110c61471a2e01761e130684315,0x201412025c61da345c8,164013935,0x805042287301d3566b347016aa91,0x202c10861c9ab416879acd1e5be0351deca58af9289769b55d,0x4028240430e7006a2198ef652d5b,0x8050480861ce00b5510cc94f,0x8050480861ce2a4c05aa8866,0x100a0845104d4078b55d,0x4d5ac96961db1ec8ae3c3,0x100210c35545cb7daaa852f792daf69b5d50d89,0x8867ace5d30677b,0x40084e93144135545cb7daaa852f7eb92daf69b5d50d,0x8011ab54297bb509d96189,0x100a09012e31c016aa21e15b6d5b,0x4008465356b81d0d89,0x80108ca826ad7021b1d0d,0x100a09012e30e65603b8a93016aa,1105427195573,0x202c10861ce252d866,585753488740,0x4028240431c68d06c3ea421ad5b,0x80504808632b8d1a0d878210d,0x40282b8c7104d5a61a14bdfa9084ecb49abcd7ed5b]
def lit134 : Array Nat := #[0x4028609010c3b4,0x2020218c283312291217,2347253133221,0x2020218c287cfca2f2348,0x100a09010c3b28bc,0x100a084532a3e688,0x100a08430e19a3aaa691,282989060046085,343888391459,0x4028240430e19a3aaa6,0x4028211439aab891,0x100a09010c3b2a385aeaa,0x100a09012e30eca2,282168651694862,0x101609010cbd6522462,0x2014809718a1137ff26,9135499623849956,0x8052025c6284a420cdff07c,0x100a09012e336d08,0x100a090136d3a8bc,0x4028212f74657f4031978a6,0x40282114d047c68f9ae2a913d,0x4028211471d047c68f9ae2a91,4514678180766241,0x100a09010cdb4ea2,0x4028210c2585ba2cfa1173c,0x100a08431c632f3476a6,0x100a111662290b9122f007,0x4028210746b03459889ab5c242e4,0x40282404b8cdb4,0x4028240432f72222,0x805048097185afbdc88,72234086198077295,293482926840358,0x100a09010ccb35a39e24,0x2014120238e5397,4408885182732,0x803209a732bc8396185edcb5b3c27e4,0x404d2145c7b72ca6a,0x10060904d45ba2fced085125162,0x15864d3802ea6e902ff64,0x1016182413516e8bf3b423c,0x4028609010ed08,0x405860934eebc,181446051,68888830220,0x4028608423f62,282168648598408,0x4028212e40eea2d2a,0x4028608440e8b4,282168648598434,0x40182907b4e6ea5de8,4408885134350,0x4028608445222,0x80304a26a2ddc487235268,0x1194b93517e4005ff521676f59,0x202c329774a6a2fc8b1ddf24,0x405860aee94d45ba2fdc4873c,4408885136776,0x8050c126905e2,0x803049d7e80777c,6578561,0x12846e388e6911da6735f,0x402826e388c83ef]
def lit135 : Array Nat := #[0x40286084db364,17635540547277,68888830262,1076387972,0x405942101d92562,0x1006508407648d955b3b8a8b39,0x4058650c210791d9304b7c,1079544090,0x40594210791d922,0x4058650c38841e4764c1,0x4058650c38841e4764,370543306479893,0x3f4aa4af5e06e,0x101650841e4758c18bc,0x40582210791d63062,0x2028610e46cad48add1af,0x10143081d09723656a456e,0x202861080e8496b8cff8d95a915,0x400881df2552678f3df9bfcdbcd50f616b,0x4008c2101d73c954945401f0c075ebc0cefe78fdb3df3279f7ee,0x4058608c38841e477c,0x80b0c40eb0e62cc533bfa90515,0x80b0c110f23ac398b314829e77e453a905,282993293845008,0x20158109494305c724fd294b17cb6e,282168649656610,565716535426542,0x10063883d71ea143dac0e00e90b,0x80a1092ca1ec9aeb67,0x101650848b5eb287b44bbe8d4e6,0x101619438848f4b5ee3cc7f59,0x803109488b1ac7f626,0x4091e63fb14308f15,4408885174820,282989091761062,0x2029824125bc788b4a40b29209d01e81ec5f05,0x1014c084824b68bb84515,0x40182c0e21209a2efd813d,0x405860b0388098ae,0x40586088a3e7a6,0x200ca10f714a5c7a8a0f23f,0x54c334b694a78575ac7097,0x40194c086334b687b84515,0x23003ce2025e49fd81e1,72446283224318562,0x202c360710c380a9aba99855a,0x80b0d81c424c16b97202e615,0x80b0d81c424c16b97202e6,724580908417813,72446283224318574,0x405860b038871ea53998ee6d5b,0x80b0c160710c38f0acc773,0x405084856341649f1bf,0x520963f9e826c1509f127,0x1016182c0e2024566,0x405860b03880915,0x202c304710938f200e6,0x200461c12cf779007c78b93,0x200c4245ac23791607c49ed1905,0x405860824b5846f7892d230d,1416416981903,0x80304724e343da0e803819e3a4e45240b,68888830856,0x202c161250032bf990]
def lit136 : Array Nat := #[0x4018250c288aae95fd0dd0,335516883807673,0x100231205a805a6e95fccff0c5c986cb5,9309106829797383,0x200c118914400b1eda865c765932b1856b67cd4d,0x8030462451002c7b6a1971d948bf265630ac860be727,0x10060943122889a4,0x2004a1891441cb4ecb29cd736213ec23d7,0x2054d73b5e93bfa76c8ce78b,0x100250c48a22a0139c0eb5,0x80a25706af2d606803cda1e94935,0x80bd36b9d0f4fc4a7fd,0x1017a6d73a1e94ed9dfc8ce78b,0x4018250c48a226,0x23084a939920403,0x4018408c48873172b1f505d,0x401822327d59420314d,0x80318910dbcac3264c0742e1d75967c8e6cd7c8a6807,0x200c204624439d36aa2d86193172b1650,0x12548b5eb22af48da0fe59e403,0x100272c5f7ef936fcb3c94e72b674d,0x200811298910e74a8b63172b1f56455e97b5d,0x8011891163e86f09a91b,0x200c118910c64fb825ee09d,0x4018409431221c624,0x4009428776c1c6300f4de58bfa06a52d0,0x216cc1b4e0b13b6d63,636759580855,59794286441,0x40184094312288,0x200c124b552648312bf,0x80305755236ac0729,8800800262115,0x10060ae90a6a91b5,0x10060925a4caa40858,0x4018248a5a4cac29990,0x80114a6be358dd,0x4009682c299d0145add0348634258,0x8030452d3b2a0a12c3f4d,0x10025a001d025552f72bf,0x1006092296932b0a6766,0x1006102a1c283baa89e3be5eb,0x80238dad21cf09,1413361872903,0x1006102a125a4b0a5c6101d954afa25f6,281622391165149,0x1006102a1229692c299d710,0x8030452d048533aa8b601573e6574d,0x4009682429634214bd97df6,0x200452d049614ceaa2d8d084167be6571d79,20437663489398,0x80308128914b189f9e4,0x10060942ae3aa5919aa55ea58,0x2034114754ae3e3dfca3a7,0x80d04a2455d01d520b2335,0x100608ea907562a4d6e5eb,0x56392fec54828d8bf127,0x80304b1d520ea97f636,0x200c11d520bd375dd,0x100608a3b05c63de3a7,0x200c114b1d52077b75,0x401822aea92af32807,0x4068250c48a58e990,0x200f5163180ea8070636]
def lit137 : Array Nat := #[5361658085826530,2200099237127,0x7005339d89e7b5,0x10186764b1c8c6973,0x4009430a5a03a6c18,0x400a829680e0d05217191fae3c26676,0x101a09430a5a03a60d058d691a00f962,0x80114b407541a0a42e2a93b36,0x4008a3a5416c3419c8d3ce973,0x101a0943122963a6,0x200545d7b326b20f4191,0x200c128615718c0730db7b4ac2b1e9cca0d5b,0x401826da1a03d85eb,0x8011475e8f4d8506a52fe50f,0x200c128614b5d01cc36ded2b0ae8736650,0x94b41d616501f6,0x100229683ab1c2cb5,69156741898,0x100610250c4a4ea148,0x80308148db355ea156826,4510240005592088,0x40182a0c9215629710,0x400a48558a609dd03484158,0x401840943127a4,0x4018408c78861b556091,0x100610231278e21061878,0x92a4f11f333731,0x8030812480caecb3c3b693fa9d74d,0x40184094312788418,0x1004307873fd636edcf,283266014807082,4426031481360,0x100231278e21884fc23f8,0x10040a84855f3b75d967fea75d07ec77,0x4010225a0c49e388c18,0x2a3c4241cc655158e6983,0x4010250c7882fbb2917f3520e630252e6,0x402171655b2c162457594d49,0x80204a1893c7105f7c085c78,0x10023127be7f58e6dab45,69156741896,0x40182a0e6179f1bfc1,0x8030815091d74083032ab20f639ec9f73549,137513602687,0x200c205420c74e141dd63be9af,0x100610261c5549096d41c1,0x100610250c48e59063a195515,275283021901,0x40184094312796418,0x2d084af0ed2849aae3c4746e76,0x4008968c135dd,0x101a102787439fb21312e3cb9ebd3,0x4068408c1dc149401873f64262,0xa1828adcf815541,0x4068408c42a4549,0x802048a56711d989ad6c63,0x401840a831e8101d4afd48a567d1119e3af2f64262,0x4068408c42a45,4426031481894,0x4018408c3ae219172c62,0x8021c80ea57dcf88a70a50b41,0x100610231e3ae407485c5c49,0x4018409e3964085cf87ce98705,69156741904]
def lit138 : Array Nat := #[0x80308150b5682cc6b23f094d,0x10040a879682b740d013591fa6bd242474d0ec67,0x80d08118026b23f4d7a4b58c24776,0x4068408c9a249,0x203420461ac8ff444424776,4426031483298,0x20052a223212daf,0xbdf4dfd366dab45,17188286074,0x401827968016340657e81e54d,0x1810911456e7aa82df6,0x1002796834058d01fa0424451554d7e97b,0x401027968340d058d01fac811d091145,0x4010278e5a0add03416a01fac811d0911,0x4409e39682b740d05a807eb20401d09,69156741926,0x40102a0c38c60c1ce51915,281628006172760,0x8011c22b67717d,0x1006102396c1cfa16c4d,0x9cb4180e88de9bbd676,0x100408e5a0c1cf9b3f0a3ab6711,1080574092,70472408145488,17704126353224,0x4068408a9a23d,4506387624194655,0xd0560910d3327654ef9caef11,0x2028506a572c0d3be72f2f3527a500678f,0x400942d2a68b0488,0x801285a0a54a9a0f811681915d306d5b,4426031475106,0x401825104aaaec9d0895fd0dd0,0x20040273c2448c3329,0x5adf954b4b2e0d2f3111,0x1002505404e7e6b7f0a5910d2ca457c24,636758716177,0x4018250b4aa807ec88,69156741798,0x100250a61e4776c5f3b41e986c094be1950,0x1006094152ba81888,0x233ccdfcef6bcb5d,0x200d420bc9ed0cdfcef6bd3,0x4018250b4aea2590,5916793825538141,17189884273,0x4018250b4aea062,0x8030457572441f6a1e4e2bea04d75d,0x200c150539f2c83bee4883f9350f2742315f50,0x401825054a73e5989077907f2c9224,72163783567068296,1080574090,0x10026399a1f8465b3e81335,4426031573384,0x1004255295e8a6c383d,69156743334,1102030442348,0x4018425ed2d7d2bd10cb0907a787390,0x7b5eebe4fbe6eb,0x2051db4af7486b20f4ed3f7e58,0x803084aa0af696be95e8ba4358c91632efad3d,0x1006102505627084aed24,0x10061022d89c19992387442031,0x100610219208aec6791]
def lit139 : Array Nat := #[0x1006102a0b62706664848e438,0x100610250b5e89c210,0x20083241c26761253064d795,0x20081505af308c8b1893b0e18,0x100409cb1217169c909,0x40102a0b5e70889d0ec38,0x401025055e886484aee139758,0x401840942d7a2708,4404762593360,0x80312a882f44e33fd0d6b275cf64,0x4018946563d57b9c854b15ac735d,0x200c15082e0cac7aaf7390,0x100610250b5e89c3d,0x100250162483e8dccf7e4,0x200c20540abd1391385cc6a60cdd6b0331,0x200c20540a82bd139c4499cf0d111b98d398,1080574114,550098041345,595879162404,0x8030810afd1226f195520e438,0x200c2042af7d1226f7065548390,0x200810abd72592e0c9072e919d8,72164257952034696,16883970,0x4611066d3d5450,0x3e1ad4687bbd5468,0xb4309e144186b3356fd64,0x5a184f0a20c8a6,0x4613c20c153571468,0x2309e1060ab8d8b,396241807115042,0x46f0839d99f662a2dc71839cbe815,19259210929232,0x3e1073b3c9cbdb6faa71b,0x168613c28832691468f5,0x168613c28832691468,0xb4210ac398b8ed8b,0x168613c28832651,0x80314454720a26bd1864c9650,0x4a209514e764bc64c96701319e1f8,0x200c511f5473b5c93ebfc74524,0x8c5115687317d0,0xf84009cb0d8c5fd5b9,0x7c288a804e5261b0e1319e1f8,4426033562406,616405391347083,0x5af0d5ff39428f173c8689df6,72531518780024913,0x103c28cea43ff86b4de13e91b8f7876f8,0x80d085106487ff,0x11bc28871b5517d30ce8b3291,0x1288e9839db54dde3c7,0x44f0a2105cc8e4378836,0x80d78519d06eeb4dc3b67e3133b5dd0,0x9082b21a62053267bca46c426267d5,0x101a21a6e2136bbc5bc9be67b,283266147993912,4426033562404,0x3e146af993b8a10d13b8eff6,69156774412,0x1992f1895dea22633c3a7af8,0x168613c226d5895de2c351,0x8c43ebfc62e2c,0x118a22649f5fe3a44aef538]
def lit140 : Array Nat := #[0x4488a182ad70e,1686493041184,0x11aa5c85217168483b3,0x8020d5ae42aa6c8424,0x250d5a3241dbd216523b3,275156872008,0x23055ae5cc2dc17e,0x460aa5cb985b82a03b3,17898902298,0x42a956f9edccdfd2364477d,4299326125,0x200854c4409aa04a15e35ec2f71,0x100428c39e220d9409,0x812278d1d3571,0x11082d4d4aba89b7352901,0x100428c39e220d94,0x4010a30e788836,0x2044440783209cefe78f7b12a3f281785,0x2045311004a8017209cefe78f7b12a3f202403,0x200931105a84a8e2413bd8901,0x8021471105a84a87e771,0x102e6d20955261cf4e3a15ca0e81331,0x100428c39b5e22009,0x112228630e234f8e6d7a,0x22110169a94a8783014d,0x200854da7d6a6ac41bf8,35481639628031,0x200854c469f616a6a1b06f,72130764069003808,0x200851933c4209a86f09,67211377,0x9435133c414ecb8f5d49,0x4010aa0e788436,0x100428c39e210b509,0x4a315868b7bf2db3,0x110a1a899e2356d577a,0xd07548e9e49ebdfc801fd32a79d,0x44a0ea9b599527cf24f5efe400f85837c25e278,473830321407,0x4010aa0e6d788,0x4418231e05dba,0x100428299e0583609,0x853685a9aa354a7972985,0x842221f68f2e567,0x40102981604d5044d5a,72130722732726326,0x70b125772009d4563,0x204414c0ba61624aee401313bca9d8,0x4010608c39e05d237e2d39c16b3a,0x85f2cc32c6be77e403,0x201417c3a4ab309acb1af71,0x4088a18230ed3e1d2d5a15462a4d09,70373530744177,0x408860b76a4ab94968fd580e1ff,0x204430544da7c5ab42eea8c549a957352945,0x2044305369f16adbaa315255cd4a4ce6807,0x310c151369f16ad0bbaa31526a55c03529,0x10222860a8380605a1775462a4d,0x1002f874b56619635e403,0x204430461da7c3a5ab28c5486309,0x200c10e9688d46a403,0x1022182d07446a3571,0x8110d514fab01cb4644b,0x8110c1513685b8585eba8a517d580e5a3]
def lit141 : Array Nat := #[0x1022182a26d3e2dc16b1462abd2945,0x10221829b4f8b705ac518aaf4a4ce6807,0xc41684a6af2f,0x8110c14cf698582350699cd006b93,0x4088a182a0e781605a1776c518,0x8110570e9692b462403,0x8472878310f88b46252807,0x2044769628d2f4cc4a4b4e46b,0x10220a04d7aa4d468c4b4e6b6244b,0x6ec2c1131c9a58644d5f357,0x10aec135f6029c45a31c9a5376c3226af,0xe1625fc0c7934b088dcb97357,0x112208ed30b1468c500606322f86e4d2b93,4402509834144,0x110608c79f41505b6,0x40a26455b3e5eacaff1,0x3558213492ffe4aee491b8dc135e563,0x1002a0eaac109a4a297ff257723148da62f039,0x1004182a0e7b56c585aab3a,6901393429729,9034901830439237,0x8014973c1b529e3aceb1ed2,0x200525cf201b529e2c7375119de939,4684164524937593,0x8110525cf201b529e2c737511399d,0xdcf06d4a3a98a26d866fff,0x10220a439e40358a94f17511,0x40882a0e7900d616a94f1,0x8014873c806b0b54a31ed2,0x200521cf201ac2d5359d411,0x401060a839e05418,0x1002a2645fb269f1,0x13355a459c7b4a56d93e4297f,0x42a26691725a4d6f127,0x230544daad22ce3cc52b7cac9f21,0x848349362ee4bd33169e5c2a39,0x8541cd084d14d5f9262d3ca017,0x401060a839e0543a,0x213cfad29e6ea7af6,0x426d694f10c6b1e6cb76213,0x10035a53c58f362ad73489a6a2bd3,0x10023835a53c431a7cd69de93cd8ab5cd2,0x8011c806b4a2d3bd22279b15,0x423906945845e78b1179,0x40102a0e7900d6945ac9d,0x4008e0d694f10c69f35ac156b99e6d2,0x10023835a53c431cfbd6b3e39,0x1002a0c3906b25e794c4426d2231d7,0x400a830e41a516793111,68789216158,0x4088608c99c81a7a,0x1004182326708838,0x4010608c99c220,0x102e2104870e991154ac,0x80218710832aea5cf21c3a644552,0x80515bc99f7bf21ff,0x100428c39c2102e790ad9f09d9139,0x20689c40e90e122f29505ec,0x20086689cc112a3aeac243813fe45e52,0x2215210809de61e55f25,0x2149758ac82dfce1,0x110a0a4398210592111782dc4eef24d7267b24e62f30f,0x8021411cc10b25cf61219d,0x200525ce10820ac90e0902dd7456c]
def lit142 : Array Nat := #[0x100408c92e7084255d5658487027fa4b8f5d15,0x4010608c90e71821658484dbf813fd2,0x108c92ed5b15939b3cc1e1,0x211924d738c1082ca4d090ad9f0c8e6c,0x2008548843210d5d92584adff49dc9aeba72c9325,0x4a08c90eb1d967ce1,0x4a08cd1998649a65fc45,0x25187109332bcf,0x4010a08e608e3a39,0x4a08c90e210d9670c9e6c,0x4010a08e608e3a,0x102e913cabaa93efbd5efa61d2,0x4012e7084255d5415,281760629359160,0x205ce2082cffe539,0xe8b690b072c276,0x409365b5c2165efa60c397513fd2,4402509833736,210661246027,68789216136,0x4010608c99c05838,72129621485093216,0x817380a90aa490e2d2c6c8f826b,283281100209305,0x4009c414024e3ad242ac2cb38f25,0x817380a90aa490e2d2f91bcb9226b,72130721149650298,0x204ab49134c57c1199,0x4010a08ee1215,0x6471e614efb7,0x80305238820a83493c90ad9d9704c9d934f25,0x400b4415a488597c9199,4402509835794,0x756c5a26bb0ce3ec39e1,0x10060a8710cdcac8d25,0x11060a89ae7335acac158d4c5ae4fa,0x1004182a26b9c4335acac39,0x6405b1da80f8a973e1,0x220c151766b4bd3b099e22f615c49fa,0x8545cd2f2ec26788bd85712721,68789216184,0x426d7109559211,0x323882c4b4a26b,0x10060a4b9c414164bf6859455825,0x2118dae2c92aa26b,0x100692e592fda11563c99,0x40182324b9c41014164bf68594558,0x200c11925ce2080a0127592fda16515,0x1d15839740fa59abb59f6,0x400a4710501d5927ff96fd752e6c372ea25,0x4091c592fda163c99,0x2005a3b2dab115c2606976,0x100608c92ed971041505927fffed0a5cd8,0x322c89ba5a839735785fb4af6,0x1002926710501d5925b3b2b489b54da64e96a25,0x11820d598715a63db1cd576,9069422856234905,0x1004182a26b9c05592,0x200830544ce20b64c372ec25,0x423125558f725f,0x200d44d754d515f267bec49fd5866cafa1,0x1004182a26b9c05598,0x400a499c40756c9aa525,1074831502]
def lit143 : Array Nat := #[4404846823577,0x4028c814b64f4834192993f6,0x8032a3a7c3bb27a416ac94ff3124d3,0x204450c1183303c28a50304e325,0x4088a18230655607851792818,5092088321672,281760640394400,0x250c3302f3eccbd023176,0x943308e05e7d9bfa0d8b,0x400945240340483d913c4b4dd4,281760640394392,4402510006162,618210823230465,0x2008504f1ecdfc8836,0x188662ba8e9f44b4df17a,0x80a397c3b13dad3771,0x4658ae400a8847,0x102218658aea390f1c8d3e1dd9f98901,281760640394784,308300839154038,0x46a18aea2f62c4b4dfa,4402510006168,0x311430cc0bcfb37f688,68789218846,275527586258,637717301240743,0x2008318e1102e4c0427a,0x204450c11832ab03c28b10135c052,0x4010a0b862001,0x6218cd17168b75cfc43fa,4402510005792,0x8020c6225c83d4ba,0x200830460caaa25c84254052,0x8126c42003e151f4,0x13065c2007221c08af1ab9f,0x10041a819c1cd73621001cba,0x401060a81955c1cd73621001,281760640369850,4402510005778,0x2505418e20c7763fe47b1df,68789218840,0x80120b52df812,0x84d04c1523a7,0x8910c118d1ecb7c2603efc43fa,0x2008304640b8d1ecb7c260,0x200831889768f50488,0x4010608c44bb47a91a0fa,0x200830464889768f65bf0b742552,0x80148e2cb4d2f43ccacc34,0x108c6a5bf428a057,0x109c682634bef92fb7,0x401060a8c1cd7165a3d295cb7d0f3a,1074831544,0x4010608cb9c15988127ba,0x202d00e96e07a93cfaa104e3ed913aa4c94eadf,0xc502863da4d3,0x100419555a03d49e7d508,0x8110c1197382c40a544d3,0x10221825581e52a603cd7c9e613daadf,9083076792310641,0x4088609652a5c9950d80e13dbea1a524a44b,0x81008d5613cc248a6c5b0d41,0x4010608c906556e705662049e,0x10041823241955b9c1598812]
def lit144 : Array Nat := #[0x101384fe05335b9f8fc,0x198612a4025691e38c580d,0x202cf704ab5f6185ab965913aa4fc96f9e2fe,2229392615817,0x8032cf3573227f2a55b740f,0x204c9341d678e316185ab9,0x200c12412b4003c129c86b89,0x1002112c58895a1d59265a01c8d6a3ead9f435d2b1eda969af,0x200c1095258a82b3cd0eacf920fc175518d7ed40f,0x200c10955c962a0ad23c7343ab3e7d20fc1,0x4018212ab92c5415a478e61a1d59f3e,0x1006092095a001e094e89,0x202413172d2b4d9f510e7c7be43e9af,0x200c1095258a82b3dcbb343ab3e2b6dacea38340f,0x1006084a92c54159ee5d9a1d59f15b6d6751d5c1,0x80f12b5e2882b4dcf0f3321f,0x2054f12b43be56888d441595a6f20f,0x81533fde01256877c56dbeddaeea20acbeb40f,0x1006084aae4b1505691e3986bf47567c,0x4678c581d38ebecbfd9547e,0x233cd3ea897fcb58b721f,0x8cf343afb2ff514bf97cdaee787,0x405a756bba10cb4f21f,0x607d97f97cc4fe7e335,4438893414296,69357709598,0x40984a8a505a450a620,0x102612a2940264298190d,0x40496d8a193c5cf9d41e897b9,0x1004c125a4d894a6065a4b193cd95867aaa0f6d,0x81324b6c50ca69e2e7cea0f01b9,0x44a905031618465a4bbcf9fe,22085146313077,0x40984a8a524140256914298,0x102612ac105a45014a31a20,1928536660341,0x2004224b146340cccde7bfab1ef3961,0x80120a72aa977,0x35484273eda49c88f35f,0x1006084a8a525a4052a8199efea8a96fc84f1ef6d,0x100211258a31a06666fe4f7f563de70761,17755573651981,69357709578,0x25320ad03d660ee7e7,0x40984a8a505a450e620,0x6ec12683c5c1c5a677357809dffd53b627f59b9,0x81309514a48341c25693838b58190d,0x292c6a3a79f3fc933d3ae00fb9,0x8c52904ad21a9c5ac1cb53e7d56d,5658860192185,0x10958d794b4e5ad5011df9,0x102612a2949068384ad228716dd8,0x40984295a450ea20,1083714212,0x200d510cb2dff165ef568a,0x80332f907a914eb5ad9f6f52ba7,0x8d2dff16497d48a75ad6d3294f2d,0x4018212a49621e,897841717420256,0x204c25571051a0d80d,0x8151192574b17c83e5bb,0x102612ab905886150a,0x66184a8a56225bfe30a894b3a80e843029aefe0,0x66184a8a505886150e750d]
def lit145 : Array Nat := #[0xd444b7c0ee4cf,16933034,0x80305221d30709bf3c5b483f79,0x200c12d000f04a783482657e86b89,0x10060848a4404561d2ba5e,0x101011492b05015e7e3909,0x808780a4272977,74385565626963297,0x400a4e1404524af0c705015e6839,0x80149c2808a49577862a6c2a5af79,550331863511,692344653914,0x1002124e1404524af0c5479,0x400844ab904b7ed9b,0x80109208a4a2fca5120d,0x401244928152692c6733377ff903e43eadb,0x200c109149c3d2022928bf5874a,0x200c1092209f7fde583825b8cf69bf79,0x891487413b75a89ad2413135,0x401821158e800782549a09,0x200c109148808a7dd6fd39e,4580414585,0x2349c22292b169f64854f4cde67f151898d8,0x46124e11149594d92153d,0x23482292b242b71b6d8,4519015694834953,0x10060848a4e1114958e5120d,0x8d208a4ac3a71a96a4d5c326db519f39ccedd8,68820681508,0x4098229ed1c99,4438885002524,0x40e344a7a0fd7767c7a89,69357578164,0x4018210c2a0714d4247e0d,0x4018210a81071a79,0x200c244414e7d93d294f,8877770001755,0x4018210c2a001714d4160d,0x4018210a83841a79,0x100612220a796692c9cba6a1fd20f,0x401842a05ab68,0x200c21911053cb34964e4d43,0x10022007848452beaa5ab4589,1083712158,0x4008c2920e0a3d715a2056beb8f99,0x5b771241dc585f2b407,0x20397a443c877e2b795d1,0x20046149a3d1ca2f488790e9c77e973,0x8010861056c9a305d245c0d,8877770181979,0x100c2b0501745855c1db19d99,0x2002e9b2bba315ff324d,0x40084308294d160d,1083712180,0x4030ab90f8558,1249433,0x80a02a1e504227f4d,0x801143c7c140543c70b5f4657ae2bcf21,0x400848882942d7d19477ef524d19d1,0x80304218528848fc1aaef8efa46af4d,0x200421053995ea477fd1,0x4018210c2944245c6b9fc8970d,0xe04eb73e6865958,0x80114335a9a920e4cb0315fd1]
def lit146 : Array Nat := #[18288530254599,0x20046105308eb60444ec77cd,4541161515069871,138715155803,4508206769128280,0xe102dab6918eb9629172239f3ec,0x4008ac10e9418121691ca8e872dcb1d1,0x8011055c874a0c090ca8e872ea5cb1,0x4018210c29440348475c,0xf083cd4a6fec,0x80570810bcb48e56a654f24f,0x4018210c2944160d21,0x200c108614a20b06b8897,0x40088058149c55b18afa5dec,0x40088281605272d556c62be977,0x8442d9d27156c5536167,0x2004244414b67814ebb08dc55b1491df915e16c,0x200c108614a20b06ad9dc,0x2011802a0b7d52121cf,0x806444158280bc20b16ff25b3fcc23616b39f8c83e3a78afb88efec,4334848525,0x100ac1059a196563e,0x76684481e897655aab59ec,0x4008c20ac3641668652b694fbd958,16933002,0x4008c237674049454747e23d761c,0x2dbbd3760013545,0x11089d011d1d0d0c673d,0x80304766fcbd15f,0x80304219a413a024a26b15,0x1002e242f1b75d89,284089344689964,0x200441d1bfe187237a89,0x1002308d20012568a5c90bc6f54a1cf,0x80304610769000f04a22368a587237a,0x80646b6bc3f61cf,4438896010780,0x401b4b5f98386965dd9d1f1eac,0x40d384a7bedd7767c7a89,0x4018221f981a5d4fbc6ec1cf,0x200c136ef4273daeec003c3edda45,1083714846,0x22444e7b5a590b9c7ec,2288420719,0x112238854c23ae71f6d,0x108423354c0d0f42bcf,0x4210c20ecd21fad7754a5c3871815,0x8421841d9a429affad7754a5c38718,0x443223b4a05606c,0x443085419c1cfdbd99,0x2108466a98394294b3d,0x8041dd14ad7cd0ec9f6d,0xaafcd4b520fd1a1c0a70b3a017,0x8041cabf352dc1ca3f58cf7bd252ee29f1,0x400843083b348557fbaa60e51425bffd,37561696487229,0x16dd90a50f0728a03c35e70e263,0x4008430ed147285d99,0x2abf352d483d1d5d0b3a26b,0x400843083b451c5d,0x400843083b451c,0x2219a28b30bbb23d799,0x1134f95305d1ebce1fa3d,0x74f985dd9eae15]
def lit147 : Array Nat := #[0x1d17767ab801e687,11446613676,0x2610b8939cd7a396801e62daf,16933044,78849348133316207,0x100608430e41e718dd21,0x200511107c946885d0d69af,0x10028883ba83825718b926a49e687,0x8c109111d3894fbb2500ed1a0ec,0x20051107750704ae3093524f8df1,0x4018212220ee9e718b92,0x100608430e41e718,300933457953,0x401821087a84b23d,0x112220ee9e714da32b814b4d6c,0x62220714da32b878e5af35ed09,0x401848883ba7a8cae310d,0xc4740e34640a40f6ac,0x8034443d954f6885cc9609f75,0x100688839ea3205edad,0x4018210c3907a8,0x100608420a0e8750704aa9321,0x8c108620f3066f,0x110c0162e31b3c0d,0x401823083ba798549ac9656193dac175,0x100608c20ee9e61152caeb1ac1,0x4018210c3ba798454b2bac,0x118210c220014d611523115,0x200c11841dd3cc2c946f6d6b43a709,0x200c110028a946a57d37e1e3c1,281889511367710,0x1182114d92c98fa0,0xc476d920fe66efa27388fd93b76d,0x851107169f6ca42e83f403ce9e5666efa27300fc47ec09,0xc441c5a7db290ba0fd00f3a79599bbe89cc03e1447ec,0x118212220e5364b261c,0x4018210c394498b20,0x88610729b22d83308f3d,0x9c5b60cdc67bc381175,0x4018210c3ba51262c,0x118210c214d9263b60,0x88610a6c8b4308f753d,0x4210c2395053649845a1ed1975,0x2108610a248b4308f553d,0x200c10841c6a916b08a72b67552961116d,0x2110916a29cdaaadd808a10c05f6f1d7,281889511367704,0x4610c20e432f856009b04c67df6d,0x230864441c82997c2b034d884b3d,0x4c52881a6c7e7c2911f0,0x8c64bbd05280e5c0d31df32bd971badf9eb53,0x118432220e414db2a1c81a6f6c,0x23169d65c81f45462736d,0x1184888536ca87207d3d,0x6618210c20e414da8720,0x4c2105056961425a56a6faf,0x443223a81585223b4a7ae46cf16a771a0f0,0x2219110720a514b0a12d29eb914ebd8b53,0x4432220e414db2a2142680ed29eb95914efa75ec,0x886108282a2af850969a13d,0x188b72a03c8becc7e71eda67771,0x2644a16b08f26885a03b4c27e465fefb2bf98fce3db70,0x264bbd015699639bacf1676f,4334853237]
def lit148 : Array Nat := #[0x402939415564f99ac45e89f45,0x100a684e47445055657ec9f33588bd22e89f,0x2014aab2ac4df267,0x812305291c8eaeab9c4506e6c555b96c9f09,0x81230534246abacaae71141b1,0x19182948d481e2af11b99be,457993689609047,0x2c50723aa2ba228373324cb,2150927079,0x2d14f4931fd75abe0ef55dd61,0xb5e14cbbfa498febb02d5f5595dd,262564,4510405015018973,0x40710677e413e5,4404659912886,0x101a3084001e0bd0cc83d41ea379d,0x4018a308089e720f,0x80d192275da19d,563796468846695,68822811138,0x4018c41643f99ccc9e5ad73dd,0x40205677fda413e1,68822811190,8809319830031,1075356424,0x200c62d05ce8fb7ed09e,0x100698c422e7888a923a7,0x101429c9854c44a1,68822814082,35237543957968,0x80a4c0380ae9da83f11e,0x90ec83a255f2507f7218c16c,8809320205267,1075356470,68823533712,0x4019c0185e8210a5e,4426448773398,1075356418,1075367696,1075356446,1075356438,16802444,35465701547697,0x15015643fa4ef0252d3ddd,92480565917598065,0x80428d7fd7b8,0x20289108d7453ac87fc094b7f5e,68822794422,0x200d424045ffe96,4510370888433017,0x4019219718f684f9d,0x803141a3a31971c595ec7b,0x200c510138e2b53,8972215260969,17618635365489,68822794396,0x242474f4b276f38fbe0c7,0x80a140a406f4ea22b276f79,0x1014292211ae1b227e9a5d44565e,0x4050a23a1d1159e0e3d,1075356162,1075356214,16802440,0x2028502ac6224c807]
def lit149 : Array Nat := #[0x4050a49681f4c4211e,11344054127,0x80325a045cf01fb2,4510383002575486,70474734415241,275291931309,0x804296da04953e1fd4d283a5fec,0x80a042254ff48df24f,0x40214b6d024a996f0feb70c3970a74d,0x202896cfa63a0427680a54cb787e,1075359106,0x1014292f1d745afb090781788bd3,0x151283462e0110b6560ff3df89,0x4050a4a0d1801213885b2b34f89,0x100a4bc81d7460b655b6c4d,0x10084a4bcdb45afb1c334f4dbcb1ec,0x40292f20756042d956d194d,282860421604868,16802486,0x2028525d3496842254e0,0x40512e84b5cd796,0xb4908323b237,0x803143a312d735e,9020740896863693,0x5412e9c7a60e00e5f7a9,0x10142a84212cb501b96,0x201084ea1223197b99d3be,0x40210824bceb1fb999,1075355780,16802434,0x4050a4bce98120,275291115105,0x4050a613be25a9cda3a3,0x40518107fe3af1dfcb3e6ae9834d2cd9e0e7de9b3c1,0x202932f49810e111ff8e9c77e6bb99bcb3e6ae9834d,0x2028525e34b025a9c223ff1d38efd6,1075355918,0x40292f0b5895b344d,16802436,262538,68820713760,1075323652,1075323680,1075323662,16801932,0x8030289da5c73199e,1075323168,1075323166,0x20275c2e16a678f,0x4008456909e14b488911c057425c,0x15284511a555b5277357,16801924,0x80a02a2a41a8d745390f169c7e0,8809060880823,0xd044d3c6681e51385,68820699022,1075323422,0x40f90814d5e5b70d463a3bc8ba0,0x1a0148b86445306807a59a7cb3e81e42385,35236197775309,8809049346615,1075323406,16801928,262530]
def lit150 : Array Nat := #[68822290078,0x16885821045b869872e2c662,0x100641c69e141e5a3c1,8809252767139,275289149121,1075348238,1075348254,0x1194226c0c4978f1111ac5a3,282042992723905,0x119a51821c6d9b03125e3c5d56,16802316,109358785,0x16982016e75eb55c71,275289185401,0x14ebb045dd0ca6d03f0cd,1075348380,0x9091d371c2af11223a0fd6481e7df71,4301393529,0x243f24069c325af458599,0x121f960843a4352386455e22983e164b5e73f4585,1075348386,16802318,0x48e94b08bbb17e48e273,6212279395196414,0x2c11d21a96130f098bba4814d8bf247,0x2a30406a473a12cc3e20989,0x546084894e4e1203aac2b40787a5,0x54209755856454999,0xa8c109129c9c24075585683e,0x5420956755856993d,0x1694a18203514e924ec97c62090119d561,0x34101a97896bc65b5778616576,0x2d29430406a29d2b8c7443f92f8cc3e209,0x46694a18212b8c7443ff8cc3e2,262536,4301466446,0x169461c9843141a1,0x2028e4c03809a078fb5e,0x406dd98a55f2786e3972c42e797,1101175415410,17205865865,67210413,1075366030,16802594,4301462110,0xb4adf632476650502644b,67210293,0xa93081b92b69c64daf,0x153c9840dc95b4e32,262540,68821328796,5685457101,0x6860e44291d5119115d9985,0x401848eff56a3aa293b09,46575193418096,1075333262,0x1a184840986bc03d7685ab9d87e,0x88b30d71ebb42d5ce66b3d,275285324385,1075333298,0x2c24200b484be89dfe,0x1694f9612116527602d213237,4301333001,16802082]
def lit151 : Array Nat := #[16802062,0x2d29f2c2472264b44d6,262532,4102,0x10275f11811cfb0447f04f9ff20c2bd18d79,0x2009244604710b14f7c830aea,0x8024911811c42c53df20c2b,8856297122804,0x100492230238858a7be,0x4012488c08e21629e,0x40902a814e5f362bb5ddb6e60f,0x10049025a0c116c65420df5029cbe650b3d,0x401244d0968223f761f58ca85ec1bea,0x203811cfb024e2d883536cc0b15ca16db7d1,0x4011c08e155a049c5b10bd6a6d9818d,0x100490c08e155a7623f760803f9250,0x8011c43edd632b6eea,0x200921811d910b4ec47eee3e,0x45424f03f8d9aca1b8eee07650,0x4012488c08ec8858a,0xcebe282a6841ab77adb779,0x100489682a68b10a9e,0x10275f105054d1eb6296d08d79,0x8014147ad8855a2c33bb0b1,0x40124893425a0a2c654396a,0x1004302c88599d7420d34bde,0x100470238556812717d6c41716d02cd1bb23a7,0x8023811c2ab40938b620d4d1bb24a7bd,0x100491c08e15583a6938beb620b8b681668dd9,0x201812d620d6ef121f,0x200923811c2ab074d2717d6c41716d02cd0778d,0x4012488c08ec88590,0x40302216675a2b0adb77407b9a3d,0x10049223023b2216,2345357582519,0x80220a354afde,0x2008120a3235029e96a5aeed37,0x8023811ab2a15154b5306f3d,0x1004302c8750a8aa5,586339402023,0x802042a6aa5b42a5571,18321471609,0x200816481b6c7a6abc61217,0x802046bcaca81cd54607b037ad5b,0x801206dbd1b195fd0d5f,0x802046bcaca81cd546106f3d,0x4010c0b21de540e6a,0x400b2155191681407071,0x40102c854d503968062658fc32bde,0x4011c08d54645a9a05aef407d1,0x8023811acab5354dec0b5dc146d5b,0x8021810a8ea0d157b02d77a1,1100289088065,0x200860590ea0d71407b8a,0x4011c08d4954645a99a874073dd1,0x8021816481b6e45ae13d7217,0x100240db73078d1576ed5f,0x4012488c0b220750,0x4008e22c656dda89b6e46a,0x4012488c08ec88,0x10049023bca9f60b1,0x401247023bca96,0x2009205e540a6acffb17d,0x1004902f2ae1b545e]
def lit152 : Array Nat := #[0x6e2900b801856,0x371485685c00c4e899de67fc1be2,0x371481c77308e4440,0x370e84726bd2ea2ae1d9e71af6b1a0ef2,0xdc50e84726bc74ba8ab87,0xdc81dcc235e085d8964b903d6,0x6e40742e085d454c3bd3b06f5cbb2c19f4,0xdc52071dcc23911,0x371480e8473500b87,0xdc505500dbf,0x1b8239890007a05,0x371485684c00c2b799fe2679de22,0xdc5203a11cd4c1e6c0,0x1b8a38742a9756aedbf,0x37143a11cc4aea2f4b87,0x6e1d0a25e4b6eba8b32b573bdf4d0f9d0105,0x6e4025de9ee1046,0xdc52071dcc23941,0x1b901d097489d7b8d06,0x37203a12ea2f53a87b538d0872,0xdc52071dcc239,0x1b8a0985eb8761380dbf,0xdc5049f72236f1af05,0x6e29009a26d0b4f7c6de35e8b0d7,0x6e563c6de250264cb11,0x3714804d13dd60d40,0x1b8a1d0985eb875d6dfb71f2,0xdc5203ab8f617b3ad75b7e5ef,0x1b8a40e1d09a26dbf,0x1b8a1d0985eceb5de972e5b705,0x940081a9efc2f6d495e63007,0x1280102e9a93de5ef,0x8073eae16c13ef,0x128010239e93b2bd,0x85eab8b8a07172ecad2bc9,0x4008e7d6881cd13d,0x4008e7d7958ca881c02f98d23,0x4a00408e7a6a2394e62041,2428831743,0x4a00409ee9a88e5398,0x8473ea3485e8d13d,0x4439f50de52d19e9fc2d,0x12801027ba6a2394e,0x2500174d440e7d8,20341236602089,0x103a78e503aa198232f5,0x94020440640ddc,9011878750298065,0x4a00240e188cbc5a465af833a00ccbd,0x2500130ad03aa19026465e2d23d5e5,0x88a1cc1192e5d96560315141,0x80a1c311978ae5d978639a8cd5f49d,0x2500204a20754330465e2d23,0x8442c7a6eb15d1,0x560691700d889d61e2b31f,0x128040e188c9641bd,0x12801025103aa188c9641,0x14eb8a806e0448f31f,0x20250cf455377032cf,0x10184eb90b250cf4c75dac15fd,0x2310d3799f9913a57d00f31f9d,0x119821a6fcb33f2132274afa01d32e61b,0x2008174a1c3309d7232f15b4bd,0x9402150c4689efe146470c]
def lit153 : Array Nat := #[0x20081204f2e3570,0x2008a20330813d1d7564c90d,0x1280102e943aa198232,0x23384cac0d05c137e49a0e0,0x250150c40ce1c2d320e7581c01d05cfd,0x4a0043aa18819c38bd59376b0341,0x4a0040ba50ea86608,0x1002386d97581bc2dfe2141,70784545196541,0x1002198993d88b5eb7c13f31b1ef6d,0x4008660f7e7d098d69,0x200811c33136ca4d5e9e9903781796bd6,0x80204f1c3307939b6526b2bd,0x4008e6264b25180c41,0x2008858cc9349ef834710879a2b3967c83bbc9,0x8cd40c3391efe40f,0x401926a55867aa843159c801b,0x466a0619a10e41dd802e61ec53,0x1004090b11a649a954f7a899a30ccb755c,0x84c28996afb604c8daeb7,0x1098c944cb57db02646dd1,0x2008a31324d2c8ac83bb205ec68345,0x128010250ea98405cc93542a262cdafcfb654c83bb205eca376d,0x128010250ea98405cc9346b42a262cdafcfb654ad9e41dd902f6,0x4a00409440ea8662649a353345a4,0x12801025103aa19899268d4cd16,0x4a00409440ea8662649ac8d4c,0x12801025103aa1989b6526b2,0x4012c5219c1286b4cc19a7e3,0x4012c46405a4d17be660cefab630efbfff4,0x1280102e943aa198,0x4a0040ba50ea86,0x422971233d916f4,0x128010252a297128d30d47565a67bf96,0x4a00409442a29712664a34c35,0x9400812885452e24cc946c7bcc,0x400ac524a18ecda6e4b1a7,0x1280102e94a885e530a5cf71266,0x85d14b845b9a799ef4,0x11d10252152632e47140eae68e6830d496,0x4010252152632e478f140eae68f357c954d9a0c352,0x1280102e94a8a615c4920c35,0x80110ea8930d48c970b7,0x1280102e94a8a615c4920c,0x1002eac4a4766d374a1c19fc74,325459785630634,0x1280102799fe84c934b0da38677d8c6d,0x401027909926961b470cd1b1,0x94f20d30cc681c3064016bb3dd,0x12801027909926961a070c19d1,0x129e496b93128e339316fb1,0x94f20d30cc681ca5306446ebb3dd,0x1280102799fe84c934b0d039734a677d8c,0x80233fda5988ebed8783b36d,0x203c87cc604038d26bc81df,0x100479049a5be1a0730f32,0x4a0047926967d1a0cd2f7ad8d868,0x100449a58681ccdc0656c69bbb1,0x6b446868335c57772cf959d,0x4a00409e67fa1324d2c4a340e5cd299df6,0x5eed30788ecc,0x1280102510ed9926894680c5c,0x2008128724d5abed864840b9d3acf83b36d,0xfd6049936f51b8c88ad8]
def lit154 : Array Nat := #[1448221108135,0x10040943926ad7e7da1b2a4c9b7c8a37205ce9d67c,0x80224d2c304c8b33976d610463b3,0x2008a1d324d2c359b4b3e6df22cce5db58,0x100450e9926961acda59f36f9274eb33976d,0x12801025103bb6649a1a86c336dd,0x11d10250e6ad7e1826a4ccd8a46d,0x8edafc3581264520cb136f,0x42496315644d69,0x4010250e49a5be1ac3335864,0x100e5be1a86c093057e3b7,0x2b7c126308afc6582d,0xd6fd604985f7,0x4a00409440eed992686a1b0c936,0x4a00409440eed49a5be7d1a86c32405b96d,0x21325d25ac5131364403900c658,0x12801025192e81ddb324d0da193e86c324,0x801202292df0c126268afd8564658,0x4a00409464ba0708cc93436864fa1b0c,0x8023d334b61e102d845,78360667890221,4509063481074389,0x11125be1839f2114d5584806b638d,0x4a004790992696251a009c3c918,553816424261,37803786363437,0x4a0047903a649a5894680270f24,0xa4fa95ff001e23f59913ff900d8,0x1ad1826a54401e23f98797de41e0b1a40f,0x2500204a325d03846649a251a0,0x2004f2076cc2dfe211bf469e83037,0x10027903a6d985bfc42339fa2b7713d,0x94008128c9740e119b65268946,0x12800944884a5c5945,0x110253b7e21298da53239e9ace4,0x14960e7914d553471a7,0x4d56218f7873c57ec21a0b11f2d,0x2500204a20233244a52e46c7bcc,0x2008124b14d2aa933dc64,325459785630630,0x4a00451038848680c45,0x23a1009094062ab5226a4dc8cd0803d96,0x4009440848680c4c89a2191c,0x47440943884863229134256,0x129e40e206322951565c52581dd,0x138818c65a31496053465aff951,0x4008e2063155968c525814d1a00cb5e7b037f9,0x4008e206322951565a3149605850065af2d,0x100238818c8a4b1968c5258161d5,0x108e20632292c65a3149408161,0x4a00279038818c8a4b1968c52581,0x128010251038848680c4c68864,0x1ad080484a033289ad1672645c,0x6b4220c71b025a7e,0x128009ee140e20658dd73b791711509695b3cfbc9764d,0x4a002780785038818c58dd73b79171150969c59f792afdf6,0x20240c13333ef05,0x94004f00f0a071090d0191344223f1438afd6,0x48313157461a13495c,0x8011c40c644c2b97652515812d,0x48315684d251569,0x4a00409440e2121a03131a21,0x4409440e21280c4cca2c1a255c,0x100409440e112121a0322c1]
def lit155 : Array Nat := #[0x40102510388486322d18b919a16,0x4a00409440e21218c4c88874728,0x4a0040947940e21218c4c888743f39fbdc,0x10881a2155c9a8cac92cfc94981,0x4010250e21218c88568d96,0x12801025103884863222115a36,0x4010250e1121218c8a88bba01d6,0x4a00409440e1121218c888743278c1c568,0x1ad213456e0b2dff9,0x290ac899ee2de01b95,0x100053ae4246582b22b6c9a7a67b622de2b705,0x4001e179393ae424319626edc762d,0x400179393ae424319648ace3b26cfbdae660b05,0x2004f00f0bca07089090c6317c86c9159c76694d,0x1002780785e5038448486318be43626edc76,0x1280102780785038848662fe82b22e21b72d33474d,0x4a0040ba50e48680c,0x128011e0140e206c3c45,281759265728040,0x4010048c3c89805,0x401004d481b0f22d98,17256163333,0x203c02810360abb203e8,0x10047805e5038d48486c3c8b6,0x1004611bc81c40c1cfc3c88368,0x200802f2710361e44e278705,0x940101b22b10d4c4a12d30640340b8fcd8,0x1280102e943921a0,68724260101,0x4a0040ba50e486,0x4a00251048a5c45,0x100250d4849c2d05,0x4279020a5c88c2de36,0x80204a10942a4c65cca380d0efcd1d6,0x2008128810942a4c65d54ca0b780d4121,0x128010251021229854988ca380d65dd,0x4a00409440d4848a615c49328,0x2004a1a90938c5f3d214105,0x12801025103521229857124c,325459785630610,0x120c0596fb4f800f,0x2419902cc3e5bf134c47fc,0x6b423880d80c4cc8158661f2df5989c,0x2402cc3cf0e12217,0x40102016879c22460aefc680c4c05,0x128011440e11215434680c897545,0x4a11e4080d80c4ce1d62f06695c2d,0x9064432c34817e8,0x128011e404480d80c4ce225d62f1c,0x2508f207101a63af9527ff2d,658795782632,0x94008c2379038448c11a031338898bc,0x94f2041899c3ac4e017e94cee1d7152d,0x128011440e203603133888f53565c,0x2508f207101a33ac83ea4fff1ef2d,0x9400812881c2242ae0aefc680c,0x8020402f271182bbf1b089605,0x10041120680c704ddf11298341,0x100420356425d49dfc0be6ef,0x2500204a3ca070890ab82bbf1a0,0x128010251e503844855c15dfa25c6,0x4a002012231f1e7b905,0x2504f20446be95d464cdd,0x128009e4088c7c6bee695d464c]
def lit156 : Array Nat := #[4672959743128,0x401be67fcce10a55a0c9aa04fc,70479424812382,0x108a052140151229929d0164aca72b6379,0x440064a670852ad064d7c,0x1094253c4932cfd541fad8c4e666b,0x1100086fa671451253991e24959,0x11000864a671a214aae19,74960532351025,0x8010ce10a00a8929cc8ecab5b79,0x80338428a264f04fa5ede,0x440021921199c68852a,0x1100086f846671a214587c467b4919,4672959743130,275316589354,2154152623,8809923957230,137655061831,555048868680,0x1100086fa670c63f98cbbfc,0x1100086fa670cf55ebb1fee,0x8037d3386574c1827ed5e,73014995986,0x40416a8851a586673c942b3a133be81d7,0x200482cd10a0cc29cf3c8a942b3934,0x2004320b3442822330a73cf22a50aee4,0x745a404550dfca66b2d5ae5cb6f15f,0x8010c82cc54428d202c078579e454a29e51d,0x8010c82cc3442832c5b8539e454a29,0x2004320b30d10a088cb16ee39e454a,0x8010c82cc344282232bac5bb8e7915,0x46416562f1b0440053,405727177336319,0x100219059868850446574ebbc,0x4b465aa222ad95,0x4b4219671a88f98baad,0x8010cb31510a41f2a2c333a2,0x421905959c5469354a3c0ad6faad,0x100219059868850446574e,0x84b30428d2a2730b02783,0x4008641661a215541119,0x245df2035a60f1d,0x4008641c5aa885044c6e39e93e4060,0x2004320b34fa428226371cf48c53,0x100219059a7d2141131b8e7a401,0x12d08659c6a20c648bad20,0x100219059869f485044c6e3a4,0x8010c82cc5442973c52d202a2c07e51d,0x8010c82cc3442971c532a7,0x8010cb30d10a1d044c33,0x4008641661a7d2141131b8e,0x100219059869f485044c6e,0x10021905987d214815c9e6ad6fa93c,0x210cb2e32ef61f7878,0x8010c82cc34fa42902b93619e6ad6ca80e,281619667707418,0x282c655426772b4,0x10021964d20e19adcd,0x4008641630838664,705402548389364,0x808182273d51521f,0x80320b184542a55096ff4,0x100219059832e20e19,0x11905958bc6c10c2053]
def lit157 : Array Nat := #[0x10021905983083a4a8a,0x421b05a5dec19e263254bd3c120fc65f4,0x440021b062e20e92a,0x100641660c20e93d4a,0x1100086c18b883a4,0x4019059832e20e152aa,0x817ab30ac5602bd62a13d,0x440021b062e20e,70587284905421,299069423586184,0x4641668198530c952f4f4,0x5a06630c89f345,0x8036082c65db1c5489f3,0x464129eb340cc29864d2a,0x221dcc2712b43078e8dd7a,0x440021903097639e2a4d20,0x1100086c0cb897639e2a4,0x888253cc78a75d2a,0x1418e73aeaabf45335f43a3,0x88076e866b1df0d0ebcf,0x220057aa7bfa5c7f8817,0x11bb4b6ebd76e18edd0ef2a7,0x88004320c19b142aeba7aa7bcf7a5c796dfc,0x4400219060cd8e2855d7445,0x4400219060c25d8e28a74,0x440021b062e38a,0x220436094f5a5dec19e2621c3d2a,0x220436094f639addba2c19e2621c3958f3945f4,0x88004360c5c1c3,0x8010cb19b14dbbad17549b1bf4,4672959743534,0x968c82cada25e363c78494a83b97cc8,0x10164ce1611d90c1e00f,0x401b041660ce128e,72094634933106762,73014995992,0x400906d3836a5047e572601f,0x10021b043b755c6d39a,0x4643b5c4039c626e8c53,0x2204321aae201ce334daa,292059983881,1140859312,0xa4fec6978fdca2100689f,0x200d638b4c32b4bce2a148,0x6053474d5a6e5f3ad,0x44b18654d78a1da5458d3569bde949e0c56666f,0x1814d3569b807c56716f,0x1106b184a238a1da5458d35e94c3e094a00cf0601f,0x21313c3b7ba2522a01b,0x11127e358c2511c50ed2a2c69af4a61f04a403e803,0x11001ac69848e29168,584207901359,0x11001ac69848a3a8,0x896308ec85ff45e9,0x968d10e99dcbff22c3f,0x885a358e2944c27dfe874c64,0x4400219a61228e,18439163486,0x96d84a51e1c8,0x1100b1af8a3c39e2dd68,0x8810d6346db094d29b614f0eeb23f31e9,299069417817226,0x25a358ca4b24a993c8,0x44006b1af8e92568]
def lit158 : Array Nat := #[0x220d632caa2ec64f,0x1100b1a65095120fb50d5de0670de9,4672959653394,2960643992381,0x440021902a34ea1ad09,0x880043205411a7e7353a4,0x44006b1840a35785427c,0x40198bdc158a8d35098a84b6e89f3d,0x11001ac6102a34d4e1509,0x40616a528d45459e9eb6945,0x880043308150469f9cd4e,299069417816744,76563032996119164,0x8d660accfb61902623d,76563032995767305,0x6c67db0c89eb45,0x2b4ec42b223a60fe5,0x11001ac6102b63a4,77339692877670895,0x44006b1840ad8e,0x8482db36eec4b8b09,0xd8b3baead0fb1,0x1b2e59f60a56eb43d8df9246fe5,4672959653386,0x44006b1a4242dfc65fc,0x8cd2c453a5e24958a8,0x803357b82b52c85bf958b609,0x80d5eb3ee975642dfec9eb45,73014994584,73016198974,1140859290,16793734,0x2201197688526c9228a7c,0x11085c4a281e0d59,0x90b80b1401aca9c7,0x110009ac922a2a024e,0x11022171a226cbe289683959,0x84820b14073b2ca9c7,0x6e48052509d98101fd,0x440026889b248a8a809,0x220013442992454504b3ce,0x110009a21554c922a8,0x440026885553248a,0x88004d10a4d97d1240fe3c,0x25ae0e91225ee0,0x4009c1d6889be8925a24,0x110009a512e22492981e59,0x8015cb4429365f704a5303d0245f0905,0x80134a149c1cb,0x44002688526c92e2249a0e,0x8044df75fada45f0105,0x44002688526c92eb889268,76561855649500306,0x2110a0b505070d09,0x100221714c905aa2a869283a8a18fa,0x1002416885324162bc,0x10022171a5324162a2a0e,0x10022171a214c9058a8a8,0x4021a8158f725f,0x400905a214c9058a,0x405324162926bb480a8bc8030d,0x80138a6482c7135da40545e,0x401142a05e8e6d,0x4009c694c9058e26bbd2a7]
def lit159 : Array Nat := #[1140861978,0x200462454e3e4663ba83c,0x10105c3123d9a04d790273e7cdb5,0x40412170c48f67668e0679a04d7a7ce97bcd,0x440023122b14364665d3a0,35288569534326,0x4c89b1907c87ea,0x4b50664c895459ed886cede24f34072d37f1b5,0x4400231220ac53a186984e4624f3bf55,0x200462441538f913ba83c,0x4400231220a53143646a4ea26,0x110008c488294c50d91a93a8,568217071596127,0x12d2173e2016a68836494066,76561950796059845,299080352403132,0x485cf8a9d52855ea279386f77,0x801209891eced13749af32cf9d2f6067b5,0x44002312294a154e,0x1b931220176497f49ae4cf0d,0x110241b93125f79055102e9cc40ab,0x10105c991fb9912a8b3db1ca098e53624e1a1efb501,0x2020b9323f732255167b6394131ca6c49c343df3a7b5,0x220011892fbc8294ca855,0x202090b86247a44ec1521a4a9af270e6,0x4400231220a82a4e,4563701372,0x10085cf8805a2a764966,0x220011892fbc8294ca8,0x2010cc9846cab357,0x1008664c549913bb09dc9967d355,0x4400231220ad8e,0x1993186e4533c1ce9ce67ced6355,299069516317366,299070120297102,299070120297108,4672970629642,299069516515900,0x110008c488e227a6520050d,0x110008c488e227a65d52005,0x110008c488e22497a65d520,9345948780499,0x110008c488e284951e55,0x44002312238a12547a6,0x110008c488e284950e,0x113ee92507edb6209b,0x2200118911d70b0349fd39,0x442170c4b88a07b2635eba0a947010d,0x4b6e4c892097f41406a,0x2602a51c049bed47,0x110b42413122388a07b2635eba0a94701,0x2200118911c4503d931af5d05,0x880189709d780396467010d,0x401339801b233913c3b633347,0x220026731200d919c89e1db19,0x88004625c2c0d3af04c1cb,0x44002312238a13aef64c6be6,4672970629672,73015166088,0x220011896de4d3e0,0x2119a3d145d8ff0a7d361,0x88004624befdb27c,0x110008c484635f140ea80728e,0x5c3241e733a79a49ed23]
def lit160 : Array Nat := #[0x404b841fb8bada6ebb9,0x10021144b89864c3c83d07ee2eb6f2ce9da,0x10021142205f784f130c987f190bc83dc,0x40084508817deae709e06,0x84a00c013c5081de8,0x10021144804278b0a7d5b58b9,0x400845120180278b374a59687d5b58,0x84a24a9309556588fb4d23,0x4008451201c180278b374a596858f5,0x2004228900e0c013c2ad8e14c47da,0x80108a2402a53c180278559ac70c,0x5401e3c685c68,0x803c751209e1cdd04faeb2d0b8af5db58,0x4008451201529e0c0bef09e1566b1c,0x80108a00c089709e2cf28,0x100211448042785599b5865b9,0x102d485409e2cf17aec32cf7f472,0x200422890084f0ab3583fff145b5865,0x400845120152984f0ab3583ff8df145b58,0x80108a2402a53c18112e13c2acd60ffe37c,1074284680,0x10aa5435391a0328f1c,0x88a1a9cd0aa9f7,0x1084a950d4e465a0328,0x2154b3ed9e6ea9ad1751,0x4212a486250d4e464d,72710863906711,1074284678,0x2005531286a7cfb280931c,4400270181152,68754221580,1074284712,0x10aa615d5453eedaf,0x210f1c79f1358e1ff00f,0x1002513ef0ff5af807d5262cf,0x4453758e62ab3e7d82275155f9484b930f,1074284700,16785698,0x816b524381e88cc3e61934a5c,282533181050725,0xda9eb09a362bc69dd56,0x20042109b1a70575,295955685835,563233962378239,68754145798,0x801209559270b,8800530662603,1074283528,563257692759909,4297134157,0x10043d5e5baab9c629e5,74580869175765483,1074283526,275016583780,0x421e79ea10abcb393e7f8d4227f03cf30f,0x84833ef26a00f8b3da1e70b,1074283532,16785680,262276,35208031210899,0x400940118c6915f64,0x2128027a39d458ebb15d6ea8,0x84a009e8e75163aec575a8,0x109449a458ebcc9ac37]
def lit161 : Array Nat := #[0x10025120167f9e8c69d6916263af3275d6,4400766542602,4400766542628,17603066170493,0x843aa00f93b5bc4cb2b469e8,0x100251267ff8318d108f1f8996536062545b58,4400766542614,68761977228,1074405894,68761977636,0x2004a10531a0e7b1f7e6c9c19d8,0x2004a10531a0e7b0c2be,0x6d4754b18bf408cb7f2a54d,0x210ec402cff615d93b33ea2884e068,281649060291994,0x2004a111b6148aa2d93,68761977610,4450164008,0x40092b08616ed7344ba60d6,0x801251b610a25d30689f81,0x2a2a818d848b803d61e227,0xa8432aaafa06361376b0348ba8803fa,275047910525,0x10876201615cc43c455f268,0x1002510d7f227fb0c2109e145b5885,0x8012847c89fca7cb0c2109e165458,1074405900,16787592,4400766036502,17601668040382,4400766037800,4297626710,17603069154394,0x400a5784909e58bbb64fe685c83a3,0x400a5784909e58bbb64fe343b42e4,88105968345332070,68761969418,0x843b1109cd4e4631156685e5ce3e4,0x210ea86a724344de44914e856,68761969448,1074405772,358839885117789,0x11d518e6cf3a5b2a2a863daf4d165be4cb529d6ce1d6,0x11d88d58e672cf3ca96ca8a109d0c7b5e9a2ac0d7972252f07,0x843aa1a9cd944cb934d,1074406056,16787594,0x843aa5c9cf8992e37f4139fc,0xa32e2318ce5a3,262306,0x1b53d62bc8c75d6,4400298902666,0x40092f08566b56,0x88c4fc9082b0ed8f645b,68754670344,0x403d35394569e5,68754670346,4400298905380,0x108f6159f712dc705425934d13ed0f,0x4008d486266f9561b71c17a,0x400903521401c4cdf2453a14d,68754670396,1074291724,269440892]
def lit162 : Array Nat := #[67147594,67147592,1049181,262292,0x843a7b608c2de956,5025886599344677,0x108f55270393aadc3,0x84808c0c8b50ef6aed,0x2005e250323937ad33,0x2005e250322d43c9bd,0x8ed92dfa5573a7af225,16786056,0x476c5e5d2ab9e5be4cb25,16786084,550045525195,67144229,0x424216059f793560b71cd56c2b,16786106,0x210ed8fa72213919a348df267,0x847ad22c0c8b3ed526ac3da3ded260fd5,262282,2148602471,16785970,262280,262330,4098,0x8091d91896b4dd32c5bd541,0x404843b23111b8f46fb7,0x4048639ac9c312d69357b0cee4c3cca7fd8b6d4b41,0x4048e05c8c4b5a6e99d541,0x40484383723111b944efb7,0x101218439a050dc8c4b5a4d5ec33b930f32f0f,0x80908706ed91888dcfb7,0x4020613e58e681580ddb27d,0x2479f06b973232ff205c6fee,0x4020a1163980ddb2b9,0x2025e204af48b39ae2232a2af,0x1012f3e4035e71c4465403f1bf99,0x10122844163895e91c591195,0x86bce25a825ab,0x1012381437271c444b6e9941,0x100818a11058e68972,0x4048a11058e257846495,488553845,0xb0e89a379cbd,0x404b47ae2d419902fc49e6fe773,0x8090c2249da3d716a0b8c5bf599fd,0x80408668f18b8847,0x101218eb5283dc3a3718b66b3,0x10081844938c05d1346f497168e8cc505c,296005119677,0x95006bc5a825ab,0x2024275a3c5f7e1,0x809082a775a3d74cbc746c5b89,0x8040c5089274060286e89a37a4b8b5c41,0x100818a110155924e83a309747a4,0x3b7688fe23fd266f,0x1012184f9638c25050dd9e99c,0x4020628440556493a0e8c25d1e,0x483ba05b191cbb47d70,48529253722171,0x100819a33472ed18d7969d9,0x4020639a30158d066472e4179,0x12062be1558ee81466472ea30]
def lit163 : Array Nat := #[586055036855,0x100818a1101558e6ba30158d066472e,0x1fb6856cfd6c0de7532e5f7,0x113e398d8b6c52f70ae62cbdc94ed9f31117c0dd6735c70,0x9031421d002b1b16d8a5ee15cc597b929db3e6222f,0x40206284405563a06ba30158db41991c,0x14be681648dfc7bda624e1e7ad,0x100818a1101558e81ae8c05636d0664,0x16362d4bde6e2980d32f16f,0x7e6367304b188beb565c714c073a5f7,0x89f1cc6c5a97b317304b188bc94f5ab39ae38a6039d,0x1206284398d866631730d5,0x56b162be090f0058c7cbce05f,0x584818a11638c636d0666730,0x120610e056066679d5,0xb091e08712b1b0c94c17de4cdf247,0x4020628458e3094158db41999c,0x2c227cc6c3297bc099ed3247,0x100818a110155924e81ae8c25,0x202421cd6495fd83446e2ffa13e6fe5f3cd31,0x2c2915034f0697fd02f9a5ab41,0x101218a1103a06aa7b2c360d11e1b8bfed43,0x8090c50881d035548f65831b0688f0dc5ff,0x8090c50881d035548f65831b0688993f86e,0x402062844163a06aa91ecb06360de1,0x402062844163a06aae991ecb0636,0x12062844163a06aae991ec80c18,0x402062844163a06aae991ecb0,0x100818a11058e81aaba647b2,0x8c221d5523da60b93,0x1486110eaa91ed30,0x100813a32a717b4790ddaee1,0x402062844163a06ba32a91e,0x2c240c50882c755232ccbc670,0x100818458e68c9065e53ceb93,0x100818a1101558e81ae8caa4636,0x4818a1101558e81ae8ca80918,0x100818a1101558e81ae8caa4,19284716361648,0x142a79493ce3e72eadb,0x101218a11032a99e,42142891,0x584818a11058ee8caa619c18,0x1612062844163ba32a98670,0x46aa66248eeba38b11f7d,0x9dfd875d1c559b5,0x4613e42a98a465e4efec26ec35ffeadb,0x1008184f905aae998a465e58,0x100818a110155924e81ae8c,0x8090c27c2b623b3edd9057b0,0x8090c27c2a92d20fec741d9f6fead8d376415e,0x8090c27c2abba0ecfb764170,0x2220ff4fdd996789cdffeadb,0x1008184f85525a5d69d0767dbfab634dd905,0x10081bc13e405564939a5d,2157432431,4434689564944,9048057363048519,0xb08094a1d03d71dcdca18f65f341,0x1610128450e8215ec2eca8,0x40486294316698b9c5ebab7e3be807ddfd,0xb0a4314a34c9fc18717aeadf8efa01f762efc257d08e6db,0x2010314228718b350484af327f0632,0x1015343b9bad05e8]
def lit164 : Array Nat := #[0x3e1001c9350d160,0x88310614028f042ae6cd249cc9f4a4,0x66a8c41c3a46001a559,0x66a8c40071a3b6646001a5,0xcd518800e3476cc8c078301,0x4418831001c68ed94a460,0x110620c28051e0855cd9a493b752,0xf8400a519505d6,0x4418830a014782157366924edd,0x4418830a014782157366924e48264,0x330c614754eab4bfa,0x110620c28051e0855cd9a49392,0x4418830a014782157366924e,0x1f083005026a24a45a0,0x1f0830a0140855a892916,0x7c20c280502156a248264,0x4620c01c68356060b95490a5d08cbde0,0x118830a0140855c6a65e1ab03892,0x3e10028b57a3e56,558141575652,0x5021a007a7511ed59,0x467283c3f522693,0x110620c28051e0855cd9a49,0x8837001d27e86c2c1129af,0x4418830a0147827366954e4a4,0x198630a716ae774dcf,0x110620c28071a553929109,0x110620c28051e09cd9a55392,0xcc500f04d317cea354761529644b,0x225451480751aa1a3b0a8a97f,0x4418830a0147827366954e,0x8c418500a042ae3532f892,0x88310520028f04e34ab15098b09,0x110620c28051e0855cd9a,0x3e10614520042b76474cfd2,0x3735cee4b74663e9f301,0x110620c28051e0855cb8e,0x6618830a014782ba24a45a0,0x198620c28051e0ae89219916,22189022603151,0x48310014bb289290060,0x6618830a014782ba248264,0x132e051180f17c2e29db,0x9805c420a2304fbf85c7976580f738277b,0x260171082d0a5230256e7dfdbc2e3ca9dfd9,0x4620c40051cbb22105a1483644060,0x6618830a01478272e89209,0x6618830a2901478272e892,0x402d4b9b0b2ac01f24f,0x6a01cba80d2d88fe888a5ce0cf1d7,0x119001ca0f0ed9fe8d2e97341,0x330c520028e5c9b05f8a809,0x4418830a0147821572e,46156947,0x7c40a4051e09a09b148e3121e9,0x4418a40051e09a09b1055148e,0x1f100146826c544662c539,0x7c4006826c547a,0x2230310614a3c1348cb,0x111818830a51e09a,0x111818830a51e09209,0x111818830a51e092,0x4460620c29478209,0x4460620c294782]
def lit165 : Array Nat := #[0xf8072c83e0496,0x440242f07ea53e2644d,0x113828963529f12403b9,0x44e0a4002590bf2c1fb1a9253e264,0x88311c14800f277c9796352,0x944b4084d09e3aa0fb9,0x2470500a12c1fb46476ab83a94b19,0x44188e0a0147895560a0e,300723010053406,0x241452064c8fb4274d,0x89511c00a64d023f,0x351052883f453997f89cc4c74afff09,0x110620a014c9a1459dbd12ff205b50ce,0x441882805326858ae8a730b79dbd12ff205cbdc2,4698797032084,0x100e3559a455e01f,0x280072d02b221f5189,0x2636acd0802defe59b,0x331062001c6ab36b4c0ac97ce0a5,0x66f0831003648e3559660,0x66f0830a03648238d56,0x110620c280d920908e35,0x113c4000a82f631a7a13c79ee6d56,0x220c4185007e7d92190908e,0x463004828966a0,0x8831061401f9d20a259a,69095779681,0x28000ab34dd01e2cb7e82e29db51,0x8c8000ab5d01e2cb7e82e29db,0x4620c400482896ba0,0x220c4185007e78d482896,0x8c41802c0d20d70172a921016a0,0x231061402c0d20905caa48405a,556054565335,0x80900c13efea4,90720411200815,0x661883100120d72201ba860,0x14000a201133c6dc99e6ef39,76985090573832713,0x220c41802a4de4a15a8701c106c4c77e35f17739,0x220c418500b1b25b8c5f679285382,300723010054034,0x1028096b5756d697151e9a0bcca74e96b5a,0x1106280d9ea0259d4b5c4e,0x8c801404b3a96b8a60e9665a,0x2004b486d3b56d692d9988fdc78f,0x4418830a0367a8096,0x44a8a2901ea020d487e03a94b68e,277565382308,0x220c52003d4041a90fc1a,0xcc051417b94c9b8029d7,0xcc80146173a96d05ee663e4db09,0x22544200245dea020d253e03b7077dd4b4e,0x408135d404e54463e6ef,0x50028802b935d4b620139,0x8831061402c6d23e4b7d9ea02,0x4463c200a0956,0xf0501b51912fe8ea52ced57109f23f,0x44188e0a0367a862b928ea52ce,4698797032094,8380232278,0xcc07ce48b250e00a25cb4e,0x19b828058da47f248078423c2,73418703626]
def lit166 : Array Nat := #[0x6660620cb0b6f1bb2cc2b48239a,0xccc11616de356a936dc8c2b692979390,0x6660620cb0b6f1bb2cc2b7908e,0x8d600b241041e2690,0xb162c32d2528b337abab21cbad,0x2c0c41966089fd648289a,0x1998188b16790a2b90,0x199818832c2dbc6ecb30ade42,0x199819a1e4196109d6,0x66a8832c01370953a0,0x11181883124939e5091a,0x111818831208e424,0x4460620c482390,0x4418832cc0239e6f7a5a,0x110620cb00c0239e6f64,300723010085006,0x89511c58060bbf62fa41a931423d091a,0x112a238b00c0289e5092e09,60283719557,0x89511c58060bbf62fa414508f424,300723010085008,4698797032578,9397594066267,0x89510658026e0bbfa12654e,0x66aac01370420d9589c01420,0x44188e2c01370700a895890,1147167244,0x220df4811c8019f8,0xd4e04d3d01e0d350465a3,0x441be902394438,0x44188fa408e510,0x4639148a609f62df12cf,0x9501f8cfbe50f6d,0x198623e29670238f548dfa2a6a45e0,0xcc47c11c21f9d,0x2255f147291bf4539592cdf0d77a5,4792500883490887,0x88311f1471ea91bf453959c12cd885f8,76985090451738173,4352056802768,300723009577102,0x3e7d20512eb41df,0x3e7c54814442baa35dda,0x44a88f8a0a25d6bbc6fc99e91b,0x11181882a40a2493d,4698797024642,73418703510,0x110623e282394ea4,0x4460620a08e3d,0x112a23e2b08908e024,0x112a23ec02380e8450,4698797023374,0x19aa2300a2410059b6c0522f2a75d3d,0x2311f6110f9d74039,0x6af8a210d7005740e9a,73418703490,0x19be1d00e9357950,0x89f15123a0485d6ae7253e4,1147167242,7204733749071190,0x110623eb0008d70e9,293674811957,0x7cf8288e4a5a,0x3e11f5802e851a7c96]
def lit167 : Array Nat := #[1147167234,17924488,109570498869,0x112a853960df5077a82acaf40c7219,0x446063023963d,0x89542980a11cb7486faa911f02d5b4a4a,4698798039958,0x66d014e29001,0x112ad0238a31293539,0xe80a11c5349743fb,0x44ab40508e29035,0x271880ab90689be6aecabf9997ac9d2,0x44a82387577e51894b50c04ebaae5ea7e3137eccd5da,0x1106d023874c4055ca6aeb274930690f,0x441b408e1d29031013aeab92c9d2,299535516101642,0x220ed95a8a457296135,7204498716758029,0x112ad02394701db2b6c50,0x89e2a2f43023b0b005dbd41b535,0x8836811d85804a96feb477f6b914cd5da,465069467503,73418719374,0x112ad194a4141ecaf0d,0x242ca520b482a2300741e131,0x4460605088594a4163d,0x4460605088594a416,73361612644,0x1134c994a7064c5f4d2ec7781,0x8952a2f4c994a3d73a111931c57d,0x118a40f457a11483a41dfc52f3a0ac1cb64,0x1106d222903d1573a111931,2751187450340,0x6a327414a3d0111f1,0x446063222b03d,0x740b2652867a317d81,0x4966586577593f397,0x1095268004b32c2cabf595dd,0x220c12a4f229001225d19961,0x22009072f3a0ac1f35c,0x5a1fa4ee4824238a8267381b9e3fb,0x22343f49dc9050019484714bce82673301ac1e0,0x1106d0c0b221652940067a8131,0x11274041cd3edb83fb,0x110c9d00974447c737860dd,0x44a8c9d40048974447c7860,0x50034447c67decaf,0x20077f37d5957267,0x88368604a9388a50019,0x1d028b01d61a2039,0x422a885fcbbdac6913dd,73418719370,0x88358066a95b6233d08a05e781,0x44606050a2b334650,0x8836812a4f2a965b00ad10992f57a831df,293674877465,0x88c0dc0561dbd0,1147167490,0x2028acd2fbda00f,0x10500e923acda21f,3991360646017,0x19802d923ad5d6b56d61,0x3a00528acd200f817d,0x66f34a10500a40e48796c91d6]
def lit168 : Array Nat := #[0xac5afa8cb9212a5f30530e326bfe0e,0x18963084bc4dd96b6e0a61c67a,0x10095a562d7d49a65cbc9012ea4befb575,0x2b18448e5c0221be0e,0xc49261090eb9420e7b81517a,0xc44ab24984049483b9245cbcee50839ee,0x4058b5f519724254be76b91df19e0e,0x80b18425e26efb5c19e84,0x4058c21752f1377da33d135e0,0x10161924c217525c5f9dae50839ef467a,0x10095a56192534cb979217525c5afbc772b5,0x625aa30849f78a9,72732325623927421,0x9299ba46ac2fe06e,0x1018484bbf68ca60e5fe4036d,0x804ab28b099ba425e6af6ac0c44119a9,275167339026,0xac6106a73722809ce245f8,0x40194524c20e6e01c8d06ba3,17610709699470,0x11125f929202b0e6e1deb2,275167339054,4527938193167288,0x2b11a0cb8da77fa9,0x464908670624e053,0x101058649308b104eb5,0x8132c326981690ae50b67339c0dc4a9,0x1010586494d33748b104e,0x40588d067a2f3b8917a9,0x409b419e9c153ef8ffc4,0x4030819e81cf11ff13071b76d,0x4099649308b106f467ae0bcf9380e7b5,0x8082c929a611620aa4fae32,0xa15a61a9c8c88ca22bc13abcbfe59f9b20f,0x10105984cdd20d4e467ad581b56d,0x58464ab2899ba420c9abe2c0d6a684ba9,0x4041651612d799ba41a9ca0f43abd581b5,0x4042b4c353919d511944579bcb82917,0x286e9023eb2cbbc836447,0x20215a61a9c8cf5aa23288ae17f9a4436d,4299489672,0x7e6a31e52bb6055d75,0x3118d25700ae9a9c8abe0,0x101631e5a4876e6978280f4d0b5fcb4,0x1016a8c796921dbb66978280aef4a79cd4e,275167339694,0x40996a8c69219382,0x10095a56192534c69241da86d0575,0x18897e464969241d9b7960,0x2012b4ac324a698d7369241d9b687c,0x204c4ad2b0c929a635cda4904e,275167339650,0x204cd2b2698d2427f19eb6c975,0x4099a5631a19eb6e20,0x81312b4aca26342974b3507ad8e78,4299489682,0x100c6ae01e9a09ae1df,0xac63577852b01a07645afb6d097dc3b73b1ef,0x5631ae6897bbcd8a561a026571d5afd097dc3b7047,4299489710,0x10105944c6b4394108e,0x4040c6ac0a46c9d08fffc,0x2020b18d58a9b0a4357f0d9368bad4f2,4299489666]
def lit169 : Array Nat := #[0x204c4ad2b277d2534c6ac3941db27a6439b7c,0x1010593be929a635620aa4f6c9109f4c77ce,0x8132c8d314fc1fc52fa1ce6e4f4faf,67179526,0x31280a9085314e051,0x624d584908c532ffb85f3fd,0x100640248ee042a0,0x401900923b810b4a,0x80a02a2808491dc2ac0b33315f,0x4661413561253284f31fd,0x100640248f74555666509e5eb,0x401900923b810a608d,0x10064027923b810a60,281904615596984,0x28288a1254150314c5662a2af,0xc4320a26ad526caf0545092a0a120,281904511877764,281904615598602,0x1014450108d06813552d80fceb340f,0x10064024a82912a4b608d,0x4019021e4a8120,281904615596932,4404759618702,0x189465050198390f64975a2cb688ac4,68824369042,0x4954b815172b214e2d2b8,0x80a22d90a21468391,0xa0a22d821478b3d,0x8d5090373c58aad2d87e9db,0x4019009eb0e10b4a,0x405114042cac858d3842d55593dc1ad91,0x10140545010b2b21634e10b55566678,548448327,4404759618180,0x202982285958a31978eb97dce,68824369034,0x10064027ac5559993842d3d,0x4019075b0a4e10d06b4b1591,0x80a42accc89037301ce5dca5,4404759618436,68824369038,0x1369acccdc803c46716f,0x62653698280cc1c87b2d2156667a6d115b1ec4,1075380766,0x1026508096a92c8a,0x40501516a49562be97f,0x10144501aa4c102fce97de0,0x1014054501216a92a539553443d,0x1014054501216a92a53955344,0x409942025aa48e,0x54687e00a42c968407585949ccbbc4,284107926497938,0x5053c202f9aac28e,0x5053c052025aab0a,0x80a228084a27394ea7ae5ef5205f91,0x2020a04b289a9ce424ea7ad6072f7,0x405651d0e7160631fa9,0x200c8119503ff91,0x1026c0a5e463e89b,68824368004,1075380750,17264900765,0xf8e0caf09a87d3c907e23e4cb91,0x70295c5bc907c3bffac3b]
def lit170 : Array Nat := #[0x10265080b43929eb2,16802824,0xa9e2caf5d405b5905628073da07bfbcd0f3e76e3872ca,4404765270930,0xa0a00cb5da08ead28344,0x4954b8eb0a738,0x8c829700cb5dac82a8eb2b4a,0x4061414682d0eb166644,0x4053c5a08e35855999738,68824457358,0x80828d3c158ad2da5e21b70a,0x409946969e0b4e8a52,0x1014f16821e9e8dcb852b2467,1075382146,0x1014055ddaaed2a0,0x54c1765aed3d96ca3c351e99ecd564ad12,0x54c00725133d932cab0efe1cb91,0x102625683a8d3db084d45cad38a,0x80a02aeed5316e0,0x33294d45d016b2109d04cbc15e5b16c4fe77fe9,0x81312b41d4a6a34f6c2135172b4e,0x2a65b1abfad15734a,16802846,0x2320a5c032d7696a8238a,1101189500277,1075380366,0xa9e2d7c846af5585b874ca,0x80a78b410f4e4581911f2,16802818,0x4053c055dab62a0,0xa0a02aeb4b55b1ae452cbf43d,0x40414696ab60d3538a,0x40994a6a34b4b6d414c14a4d7e97991,0x204ca5351a5a5aad8d68c8a60,0x102651a5aad8d4e4dd12,0x204ca5351a58368c8a6c79a13d91,0x102651ad834d4a658ec3f2d,0x101051a58368298539a1265ad7d22ffa1cb,0x101051a5b6c90da3229d2c3d,0x4050a578345d95e02d6c1a714a6d8f2b4b91,0x101051adb2434d4a7479fd2d,0x102651a0d1e39d414ad2ff64,0x101051a5aadb2434e,0xcca72adb101fad15734a,4316323496,262544,0x80c08844153087e748f86803f0,0x2c4d4225c34c41e1,0xb13512ff10c907a7de35f3e7e5,0x10171ed3a261da2ed93,0x80c343e6435886483d30f1af,0x203022110f3a95321acfce91f8d0d,0x460887daa76897fc4cbdc4301a79fe214d5929fc8dfb2bd2c739759,0x119808899f6ad276897fbf1e265ee2249cc069e7fb0219efce3e76e9abe1,0x10061108879d66493993cc069e7fb0,0x5f7413e31a8f2279c7cc7e14b5e77b,0x200d3091a93f491cce1,0x10061108879d4a9923e9278d,72164317675070118,0xb0b01048894863f21efc05,0x58580882824448f64c08557621f31f93cfea8a3,1137190628791,0x161602284d990370e131f914f38f,0x310cc0441412241206e043c25eb]
def lit171 : Array Nat := #[0x1608383bf210b6ded4e5e00f,0x2c10732890381df9086a6dbb01ed7e,0x6219808838a091209037021e1,0xb0b011070921098c4fdeac07b5,0x626160221e38a1209037021f93189fbc,0x128473679555026847,0x310cc0443c71412241c06e043ca5eb,0x18866044221e38a09120e0370,0x16160470f06678bd3bbe,0xc433050e8489049a2617eda7c,0xc43301142402a618aa4df586f1effae,0xc433050e8489049a2617efc,0xc43301143a2402a5c730c5f586f1effae,0x11986528449c95554fb82a06d0265ab,0x8cc2c3294122247ae2fbe4150d31894195,0x3b2813c542bb3ee86ec53,0x2330b013294e2224e2fbe41531f525,0xc4330132943ae22412688a86985eb,0x188e28480f072195086ee7c,77057125459853230,0x5e28470f06617fc426d174d,0x621981108878e29c448380d,0xc433011071412241244fd810887cc657c,0x6219808838a711205f7c82b13f6043ca5eb,0x310cc088441c538890482b12bb7fb0,0x6219809e652875c44824d115f8c31,0x621981108878e29c44838,0x18860882824449cd9203988a96df021fbd5f7c,0xc4330221105048891eb94188a9f9f0,0xc43301143a24140a99f171ee,0xc433013294e2224e506281b15f525,0x6219809e652875c4482833e,0x3130919725fc03773127,0x1898284828158932b6e,0x31142247bb30774195,0x18866044221e38a71120,0x2c6450e89a604321ed2bfbdc,0x4ed0d7090f4b5f59f6d67d9,0x9073a9413a1ae0dcb2190f4d0e5a7879239e5df6e,0x2c1073a943ae22698372c878,0x23044141225581096dc57e72f67cf3b7059531,0x84122614178dc9f3af7fd4bff2a7,0x118220a0912a4d1e043416dcbc62bf491dcbd9f3af7dacf3b73d95,2276929560357,0x6219b4221d4a09134c1b9643416dcbc62bf491dc,0x108809c0868817c4c91df604f0e5ff95,0x18866044221e38a71130,0x132763654d0ed17bd,0x160e28c72c67636578,0x110c72c7152ee783bbe,0x94219638a31b3bd97edae61abd3,0x119808a10c72c714c46367832fdb5cee,0x8cc0450489518e58e2cf7e3681531,0x422826c33168339d2c27cbee977,0x21143a12258639638b419ccbc62b4abd3,0x8cc143ae2218e6297fef416e,0x119809e38a1d7113431c,0x1b0c8192e537677b,0xc4c1c568640969e5f8d9,0xb07143a64096c87ba362bd3,0x138ab0c814d996c8aa77b,0xb0f1c504d86409e1cb64bd95,0xbc71413619027872d624bd,0x3130f1c50e84e8640969e5f8]
def lit172 : Array Nat := #[0xc8b269e1cf2e9df007b2fcb4adc,0x4a0245921934f2ea166e6,0x9031e5d4c135724f,0xa69e5e45b56dcf39,0x7440a10032e616e8e,344269232161,291374879663638,0x4240e1b6252d814dfa05dc,0x138c608dad81c254e797,0x949db5899dc0502efb2a739,0x109000e6b18db5892d699dcb4066,581979989300537,0x50292803b6223524cee5b02aa61f358545,0x84800630755b10631a92831302aa9ef35dd85,0x212001db111a925a687819155f545,0x84808018c1d50db1062f31a9283130322aa9ef35dd,0x10901003183aa1b620c5e608d49418981915535,0x84808018c1cd63a86dba2549ad418901,0x109010e1b6252df57d4dfb0a05dc,0x211488718c11b5a5ae384a9db8e797,0x8480870db12d696b8fabea6fd866,0x140400c60ea86d88317982352506260423555,0x109010031839ac750db744a927834189,0x4240e1b6b1252039680a6fe6,0x80346a4a2887e557ee61f,0x4200e1a35251443e5c740de12b33227,0x212001875436d63d12a4d6a88a21f2d01,0x42404386d896b542d43bfadafca6fe6,74591969193900581,619616106079621,0x210871e8d72908b899dde66,0x4228431838f6a1ae48437a6bd289,0x42100386dae521171526,0x211c36cab04fbdc,0x4230ea86d88437a85b7959bfd6c1930a02f,0x211875436c421bec4d1a80b72dbee96cacdfeb60c985,0x1090386da41e421bd4959bfc1933efc3d558e0202f,0x843a75cc077f,0x1090386da41e421bd35f6268d405bee96cacdff267df87aab1d31e5f301,0x423b695827dedc7,0x10903862142e3cacdff2703bda13e658ce02f,291374879663674,0x423a41faa94bfe0,4552732494744,0xe851862820ab939d,0x3a14218f369a886ce51317982c5078,0x7428c1e6b2ef3a01bb4e4ec53,0x4240401e38946da6,0x4240400cb8e25,0x46484d58140736439,0x25250c9022b5149378581407cd9cd653d,0x25251832408ace4b85a441407cd9cd65,0x26369c22928179d,0x4a4a306481159a9c970b488280f8932a7,0x4a4a31e1920e4b85a441407c49,0x2518436cbbce4d910501f316766,0x4c20d65de9a78705f13779b3b05f3d,0x25250063c3241c970b488280f92a7,0x12928031e1920e4b85a441407c,0x12928400cb9e19e8e4b8,0x2f368ddacb34876f,0x1d1e21b544353465b23d39,0x1d0a4431e2144353465b6596640bc25e4,0x742910cb9e214520d4d1bcd96549]
def lit173 : Array Nat := #[0x1d0c7886d510d4d19665c5926,0x3a149463c41c90cb6cb28a5f164,0xe85250865cf10724379b2e37,0x4c6d392119d49,0x4a7886d4d196019dc53d02f9c9e6,0x4648354d5bc674f70,0xe8518f10daa29268cb00f8cee2c8fff,81608882500007,0x742928432e7883921bcd9,0x742928432e7883921bc,0xdcf0c8e8c84da96,0x2108f3688ace48446cae4f5c505966,0x109011e3921b2b93d65,0x2120218f1c90d527ae4,0x1084566a31dbce3e72765,0x4a31b48af3a403,4552732494734,0x4228402e7a81125,0x100cb9e203874241bc2c0aba3d7,0x250801973c4070e84b8,3237029303865,0x40b8d487c68b9c9f0,0x4a10032e788211bc,71136445230,0x7428031ab1825,0x1400e52224f9a053,0xa050063563091dc72acdcb050123c,0x2518d58c24770b372c1407a7d89,5650975009444,0x2814018d58c24771cab372c14048,291374879572920,0x475ac9238623c,0x4228400c69848e1885a4,0x131ab184967da989,0x4240400c60e216,0x210e8142470c45ca8817ff6f60,0x108a10031aa183862247d51,0x4240400c60e224,0x94059954de817e5ee677,0x1a14a67cf2d681a926f,79680198464266086,0x140a01ab3248e188a951,0xa025831089f6b99e90f0cafe13e98ba0ba49fe,0x1400b0844fcafd85645745,0x50100b3218844fb5cea4f54a642a0c7f85c84fa62d856687,0x8480805190c4227dae7527b8a4202a0c7e6,291374879572872,0x84c7f967817ff68663e84b8ef97fc7765f3,0x1080a1a46611e0a00be5ff2cf5102f875cb522fbb257927fc77bc9,0x2114074d0d291c3308d5fe05f57b875cb64,0x12806a848ed585e15183e19d1,4552732493326,0x9403545822b2a70b2eb0c8e1ea65e6,0x100c6ac496542385976473e2d55,0x128031aa2c1159508e165d6191cfa6,0x140a00c6ac49654238e5597586473e,0x20100ac3ba973cd,0x2034a710ac3225cf466,0x5028031ab1259508e395685055d6191c,0x2814018d5892ca8471cab4282b65d75864,0x102c59517745cfa6,0x8145842a10bb25f73e,0x205982a70bac35325f726,0x8e814598242a11c2eb0d4c97dc]
def lit174 : Array Nat := #[35565319962110,0xa0508018d5992442f21508eb8,0x421d1006a8155081a473e45,0x421d1006a80d15595081a473e,0x406881a4f11945,0x1d0401a81420673c456e77f48f879fc,0x10874400c6a80d80556542069375c,0x84200650122aa0d26098755fc91ea45,0x108400c6a80d0915595081a4c3e,0x11d01ab081a41945,0x23a91032aed90e95f,0x477a705282f5048e8690bfe91f3f1b59d9eff2983a1,0x11d11ac148360bd4123a1a4c08ae77f2ffa47cf7c,0x2108035440a49825cec585e987,0x8eb490d258b1dd553166a95f,0x215e8d81e983c05f933324f,0x1087446a8c14826f469303da8c1ec77554c5cdfc05e45b35,0x210e88018d5182906c0122ab2a5ec0bc81a4,0x108402809155081aa73c7e45,0x210805078b0d091559538481aa73c7e,0x1090100a32215081aa5c1945,0xe41a2bc23543a3a54f3d05ce56,0x42100c8f161b004899c554e11aa073f6b877f0f38e8e9680e987,0x1087440323c586c01226715538481aa073f6b877f0f38e8e966,291374879572508,0x425046f9ac792453549c3fd6,74591969170570821,291374879572542,0x108740a30484554206ab01945,0x108a100c8f1690aa97a35580e8e966,0xe5552a45db57f20a89b39,0x819284554a6836cba45db57f20a89b,0x40c82455422aa5341ab0db2e9176d5940fe56,4552732493320,0x2074d832359356d2745,0x4a00c694611cd1e5feb2ed0b2bc664,0x94018d59904aca8c23191cd1f9565da1394d5b2bdc,4552732493368,0x2114201d36108aa0eaad9c645,0x2074a412a60c7f19908a6c0f,0x2500674a412a308e1668f2ff18664,5207644988171927,0x42280e9095357063f97fc67e,0x84564122baa3abaa95605f939,0x84b08e143ced13,0x422b20915d51d58d52bbe94e56,71136445208,0x7431a7bae16f151,21004412655484,0x1d074400c69eeb8,0xe853c3768abdc25,0x2120218f183c63aa157910dc,0x84808018a2443,0x421d11e18ea95164073c7803dc,0xbc78f6b1c3fd6,284545780817,0x1786133b93241b247,0x440287a86e310849e2e13f5132d6,0x4228400ca1e195de422673c58abdc,9310680606594853,0x8801943c40c42caba9291c56,0x4201e83049c66,0x4210032878d0ec7320621c2a48364,0x8e80f10e0727d9]
def lit175 : Array Nat := #[0x220143c31084b2aea265c3fd6,0x8403d060943fec66,0x8063c304e0aaff46aa9007932e1ff32c2b,1111506956,18210930727973,0x2508044c10e40935cdf747c,0x108402261c8127dd1b98d7b8b0c91e6,0x210110cc39024fba373331af7155,291374882859932,0x84508044c36f5718899de6055fb0bce,0x1d040223179356b1b0bfc,0x108a0223179689c6bed6661afead97,0x422808983155f901f699639b71db263d3,0x84501131818bcb44c80f1afdad6666,0x42404018eae25,0x1d0402263ab824e,5016755814,0x8e811304603a311f1624fd0c0aad1735,35477588282615,0xe8508044c75712df04bc,291374882859918,0x108a440226304b67182666,1401750694955,0x1080898230484764d7b89ac11af559589,0x10808a665673edc7,4552732544686,0x50284022c886ac48e,4552732544668,0x1d10284022c8868e,71136446010,0x74100898d50dc16cf39f81b2eadb,1111506968,1111506958,0xe820113c1c3b9c,74486417537609765,0x220113c33d070eec037c,0x108a10089e0e1901ee,0xe8508044f741c369c,17367296,0x3a14eb676d01ce5631,0x211423ac4213a18b9c,0x4a12852e79c3c,0x84508eb1084e862e,0xe850d638b449c55f40731,0xbab3ec78e3d3,0x4a89a4611ca069c5824f306d09cfd247,5244824892271879,0x12a2691847281a716093cc1b42739b247,0x2544d2308e5034e2d202fe849e60da139cd,151009939127,0x742a2691ac53281a71644dc80a823893aa6ff66,0xc4308b4e11fb34796f929fe,0x742847589a6c53281a73c,0x742a2b1469b2ec5731,0x2544d340ca08e5034e5412748e56,0x12865084a6b50113f805d87e,0x25082a3299344549a34a66b9dace1c044fefb7,0x12a2691941181a7024e91cda939e07e41,0x129d62691981181a7024e94c89fb5273c08089fff7e,0x12847589411c9a712b5b1273c0808efcefe99341,0x108a11d626915a1881a726,0x8423ac5408b4e118b37f9a3a0cb7e844ff387b5133814fe,0x422847589a45686206885c,0x8453ac5628d74fac5731]
def lit176 : Array Nat := #[0x3425c04a6d51abd32d67588b53df3d,0x10a8094d8d2d114d1b489f45,0x2025e253ec5afa459,0x1012f129e658b50a7fa4,550041635795,0x80850968e791ab97dd,0x80825904a6d532b7e356ced1e9f8dacf176d48efd8fe1ac23,17188801081,0x42a02635a11453d2d,4400333079869,17188801093,0x40a12e2a9a3555b26bcf2d,0x10284a7bed937d9b7a60fd4661180ccde4,67143754,0xa04346a84ec630e8898dd6a39,0x4040868d509d987c53746a,0x90a32f63054691ffd,0x2050970ceb612d135c6ae5ee,0x2810d1c0498625a4070edd5346ae5da3545,1049121,0x42c140e3042b348b364378538ebd33d,0x40084b882db86b49d19ed3217,0x80109710a18869ca33de,0x8010855c428632a728cf,0x2160a07182159a459b21bc2bd33d,0x1002b88259539657bc5ab,0x28182253c8b1c4354654ebdf,0x200425c4583bb710d60a5a5446,0x8016ca8fc83f,0x40084b8825b0776e32a72caf61e,0x400842ae214bd319539,0x400842ae35214bd3195,0x201d710783d13d7217,0x400842ae35214bd31,0x19909038c2d12e2095ce13d,0x13045a7904ae28b06b3a5,0x100212e2095c296951606,0x40084b885095c39,0x4008458ab8d54bd,0x2714b4f3bda53c8d2c10de084369606,0x4008458ab8d54,0x212071826690783090db06,0x80109ba41e0c2656c,0x664240edd2025927d200c6,0x40084dd20f0612c9395,17601067658805,68754170542,0x281c6344188c5f3,88169910171109,0x2818d11059eb925e3a5,0x4c6885a7b8e4b00a453,0x4008a6a222050c46,0x40396693488217ea5,49551020416934,0x4009629a88881431,0x4238c10d4881473a1a69d91a5,20437176805,0x100213421c251a69d79a5871,0x4230899366525ab,0x212043cc5cb20e07e333,0x84818d11d12bcc02a04ee4be6c8319,0x4240e31a23a251a7de9b3a979805409cdfee64,0x4008468851c251a6a939,0x4008468d6222051c1a6]
def lit177 : Array Nat := #[335770123581,0x138c1155c1975d4a64,0x2808e0cbaead2c3f71,0x4c11c3cba6adb67257,0x100211a35888814706,0x20042268c8659a767df22ac369624,0x100211a214709596639,0x4008468d6221471966,4308758191,0x80708a384acafabaea9e739,17601067650388,0x140e30a6888024c46,0x4009629a2200931,164085580262,0x4e31a20270e86,49551238282726,275016682037,0x4008458a2146d31,0x276898270daaff1511a972764405f226ce2,0x4ee1b7a5298cbdb,0x276898270daaff151125a973a9d91017e060f906,0x100211ae0851b55fe05f1511a9726,0x4008458a2146d,0x211c669e28a8b8056f84afe12e340ff664,0x9d56103fd9f1,0x428138c12ad3c5151700adc63fd425c6,0x42304619c49d14e053,4400266912276,17601067649133,68754170504,0x80108d799465dc50689e,41822854707556,0x1395bf11e9f8db6691f91,281617082433954,0x9c2696b900a830ae0987cd0d,0x138c12ad2d7273a506c5c24,0x10a04e304ab4f3a506a10d,0x100211e7b5c50615c03cfe31e7,281617082433968,0x130473a19857cad31e7,4400266913030,0x1002134c94784620d,275042516324,4400266913058,0x100213251ef8543676464,0x100211e74c947bec5150d,0x4008479ed714f857c624e1e771,68754170516,0x98268d07250d,0x138c12ad157a0911c06,0x89a42fd2f70d,0xb1ccc5bc09119a7a0c27e2,1074283914,0x80108b349f36e,4400266897572,0x8016c3342c02910003c63624f,0x2004b6c3342c02910017c01e31b,0x2004b6c3342c029105400f,0x10025b619a16014882a,0x40096d86685636c0290443,0x8012db0cc542b1b60148,550138652417,68754170274,26462211386629]
def lit178 : Array Nat := #[0x13b67b87b4996dc3,68754170276,0x1418467144486d1d,0x2830adb612ef786192177f4558,0x400961911e104835,0x400867f44ee91f,0xa0c2b4bbc6485d7d49,0x10025b61b17841688,1074283910,0x1002d25de9ebfa61f2ff22e,0x282ca3d2df18dbffd760bf06fb984fc29e2,0x8012db32cd3c8,16785686,0x1c140e2d4885d753d,0x4e304195575d4a64,0x3829110a0ae2bdf,0x1c140e30448a1882951621416c,0x38281c608914310baea52a32a762170,20477137381,35203985320911,68754121096,0x140e30b4448a6b8663d,0x5038c112286557a4c2262c,72093921312059421,0x140e10a19575446c,0xa071822450caa3a3f9d57a415,88033040546817033,68754121124,0xc08894e7d8f60ac87,0x200425433c83097341f539f4c1b1ef01d,0x8010950cf20c25cd07d4e7cdc698363dc27f0,1074283142,16785710,68754334244,68754121260,1074283144,68754123052,1074283172,18773208919319,137508243939,4297132741,0xc09c60894e5e73e98356182a79c754,16785674,0x332718224abb286df1a4,1074282888,0x8016d3282c8cf00f,0x40084198641cc3d3,563233635377382,0x5061112d8a480f207,275016419174,4297131549,0x3027308896d84afc6d51549e18,0x281c62580ca4d553347,0x281c60896c31dff1526a,16785670,4297131878,0xa0c2922ce57ff4b7c8,67142685,0x29350b327b1f99272df9a3932c466,0xa849f65689905c54f1f00f,262276,0x5038c2d49478d1caa61d3d,0x50399d7425c173dc4d1d89e1a0,0x1428d0a46670e97f]
def lit179 : Array Nat := #[0x4008a29b0d6f127,0x8011453609fcefe6b7,0x4008a786c1839,0xcca0722a5c3852308c8fec,0x19940e45312e1c1d88a46b111,4297230150,275023025708,0x40093475e817c8fe0,0x2004cbe2cc8fec5064,4297230168,67144221,0x503b44c49478d1caa6153d,0x2674f8053f9c9cd59a5,0x33281c8a650974e5c14f088de56ce1ec,0x2716d09649a2af0cc2aa68e2,0xc0b1cd2827dec8705,0xc0b1ccca12c9366786615a75fcadb5b96b260,0xa093cb0fd249ce32d25e30501,0x50a12c9e5e1bcad7de927019,0x140ea12c9e5e1bcad7de9270,0x131248ba4b6cd5760326f,1074307480,0x138b52c855e1a25543674053ce9b3f22,20970219629831,0x281c650964e26bc3275e260,0x19940e452da12cb87055e1a26c62,0x2674e4acf8053f9a5,0x140e45312e9cb429c78689c959f2c,0x9c650964f0d12b28202b8f,0x503914ca12caa7868959f12505f7a01,0x4e453284b2a9e1a2567c494141f7a,16786054,0x58e693c905e0914f5b21db96ac7,1074308640,1074308642,0x8093cb2d6daa4c6dca2ebf701,335784909173575,0x3c7d5ab283387a5,16786072,137511570383,16786080,35202965447763,4297236993,16786082,16786084,0x27651340f5619aad4,550045231495,550045230311,67144193,262282,70403153670983,1074364842,1049341,262334,4098,0x402844345a5eb1f31,0x239f693eea03ab58ff42af,275434275088,4303660548,0xa03af016af4e466ebdf05,0x11cf90b082c3df1d7c0029a368c,0x1008584161ef8ebe0,0x8e7c85841b504d9880301,0x5a4e00b4d04da00e5deb1fbd]
def lit180 : Array Nat := #[0x100a518421026aa51ff826ee,70545938190468,1076454658,5519283759020,17679038007966,1648086276,16819604,564372796883891,0x502b89021d5c4d2f339993e8,0x2815c49f1c843ab2d5e1119cce,67699341,4409162474402,0x3c7d3bfc0e99201929e8,0xa1c49f0581cd348e8,0xa00b27c72160734d17994fb8c807,68893163662,566051015279539,0x81205b0cc2807,1076455682,4333609806,0x4058420f0663631a3443b3,0x100420f0663631a345c23ab,0x200841e0d831b18d1a2e1,0x202d233bcc7cb11a2,16819620,0x8015c8953421f88e60,0x80150204e51bf696cf13932e33df817cedcc,0x200475172204e41b1bf6a2,0x64561908ea2a4531260,0x80b0c8475172246fda,7055079178408288,0x1a044f25f9f3b8a5de770,68893025192,0x3220a70d01185287fe2,0x644142386684aa0,5413513560,0xa07501fb634e4cb,0x50e0238648788139069edd318b93,0x287011c3243c409c834f62c0c,0x143808e19a102720d3d8b0,0x50e0238668409c834f62,0x28028470c121ae2adc6469e6,0x28028470cd0486b8ab8191a7,0x143808e19a102720da9c55c0c,0x50e0238668409c836a71570,0x80104e4e2a98c0bcc,72460042174490244,0x6441421a0d5992ff127,0x1910508e64b8c5af1dfe845f0e5dd061aa0a7b22,0x8050284334944a4c186a90ccaa959f47a,72233861879800992,4409153611426,0x282cc270c944b3adc55b26,0x23a779854d19ef49b7,4409153611430,68893025178,4400443050656,0xf88d25fc9c66,0x8c3b6bd2e2f345e8707d89,0x803497f21db5e99f7b8ab0de68bced0875cd70,0x46531b2ae743af267,0x211c30e81dd9defadcb,0x200c847325c6d84,1076453518]
def lit181 : Array Nat := #[4401101556384,0x143619297f3327acc,0x2014309912a52e7bf74c9f3f2c,0x100ae3c76184c895cba6,0x200c264e369aaafd0de813798e651715,0x80571e2fbb0c2643a4a9a371b5370,0x2005b0c1391efc98c0bcc,80021294,1076453508,0x5049b66696397a4d,0x20049369ccc2ad2c72901fa,0x40292ad6960a445a161c3814d,0x4028219222615dd,0x4028219222615,68893024806,0x2824dac72b4b6bfa4d,0x4048b8eda72c0af2b4acb6bfa,0x20149315a5222d0b69814d,0x80912e4fc725a2a5222dcfd9,0x8050497c7361ab15a2a53808b42c80ebd3,275572099293,0x202507c21fb0d6a01495515,1076453512,0x5028219272649f2c,1076453542,0x401909f7619b5c3532f705d,0x200cb084fbb0c941fdcf935330,0x8032c213eec32507f73e4d4c,0x5271c7c1ffaafec,0x4019f1d8649c35f30,73171694108586839,16819586,5509303494810,90251346792452006,17639166480922,0x6a23f58189593e7a3e1,8818308219039,1076453640,0x276b2b84156f8e9ebcd438a8,0x14047261a61f9b934a09f,0xa057083e083ae325e6,0x140a677f96220ecf9f67a8,0x8ef4dabc31d42fadcb,0x40411077a67de90b7866274e,0x100f5e198258501fa7de2,0x20148220eb86a09f,16819588,0x8063e5490c416be6,0x808352592438fec57de,0x200ca0d4964906b15f,16819592,0x4048625859b35e,16819622,0x40414b24f7f5e,16819618,0x40e0658507c4864d5b9a4cc57ce,0x276b5905218bde90bb55d659995fd0de17e1a89f21,262806,262788,4106,0x4090b568a3bb75,0x1219df94b3ed586b2db3,705233840617461,564515564111221]
def lit182 : Array Nat := #[0x81f16d1214b3ec15a,68755180068,68787143464,138985913828,1074799110,16793736,4400676971806,68787274522,1074801164,0x16df8ecf9dab7436adc3,0x1ca7def261e4cfeadb7,70438129395796,0x5b7f3e767da6bd89d2559f579,1074801182,16793768,262402,16794126,0x80cef83e6adc8adb,16794148,16794124,262408,262414,262412,33590335,4100,16909186,16810910,16810904,262670,0x402004c789a6dc3,0x404508b5d5b9e2b347,0x20101304d35305ad1,0x2040114acc4ac3f5d9,0x4020261e595305a,282027087792020,4406673246750,0x20101301e35305ad1,0x20101301e35305a,8807436985817,88002344842055,0x1008098d14c115d1,4406673246740,275417077945,564054175583700,275417077977,68854269460,0xb6fd148b6521c3190af06f,1075847960,4512444394238247,9024883063504757,8813346459759,4328565269,16810124,262658,16811672,262682,0x14a0265c6c0d4b9f,4104,4416653786833,0x808ac28a27daa975,0x4009461649c684b01,0x40094616481fda4e3,0x4051e4bb916cf1689f5989,1074349594]
def lit183 : Array Nat := #[262966,6383413074388595,0x276b0963bf89fe61f9a677,4410976043381,0x80604a02b6dd716ba77f,0x40302500415e74,282302093526393,1102742595841,4307588265,8645027911,0x5b7f70d34f65,262914,43447961461,8616716159,269272421,0x5c52c05c510f932f4,70588132254155,8616716455,33656155,262964,4108,16786740,262292,137533514490,67155065,0x4bde0290b95f86a47f37a,262324,8595123163,1049209,4098,16477,64,74,11715,11591,78,9987,10387,10707,10971,11187,11347,0x189977a1628d132195f97cdc,0xd8929708b2a88aad356ed,0x445a2642925ebe8056cd,0xa1624a5c22caa31772f58aafa015d,1213364865,0x142c494b84595462ef1df2d2f58aafa,0x21483f442c49465,0x189977a1629708a5ddc,0x8485d2a2307402432a75d,0x8482529fba544497e83a01,0x2142a16245b7a9a5b721,0x2142a162529fba02dbd5d,0x21190a824a7cfb780b7a,0x504949511514d7d6c094ca9db3e9eb,0x529511808654e9ef49,0x4241252e951125f9460812901,0x1b128efdea7bce43487743f6e6f,0x1090b128efa7bce43487743f734749,0xe882fdc816beb054d,0x10b442c4a53f74a96d6c77f86f43447eceb,71081985172,18196988210689]
def lit184 : Array Nat := #[0x90200fa6568aeac2d88dc297b42744fe4cf,0x9110890f020316154dd585b11b87e,0xa82411a2a5bab0a6dfa1,318048837878406,4969513091850,0x48c5016a876e35f1,362969176348,0xa9018b550ac2477812bf887e4,0xa9018b545eb856123bc095fe4,0x5480c59d6a2f5c2b091de064,0x1214c50201db984c48eec6705d1e1,0x90a135c402031675a864d,0x138401f4c8dd96d85051d,0x103640ce0bc262c6735,0x18277e8173279a0dc,0x120e10080c59d76466d85,0x150080c5a35d6a19b5864,0x2200b46d43a5321ff1,0x3108054723a5321fb90d,0x543a210080c5b34e466d1d,0x121402059d6a3c9802c45f224ccd5c,0x121488080c59d6a3c98cda00b40388be4,934596890335217,0x1a901f56d95d005f0a05c45e0ac6735,0x5481640bdc5279b327cefdc,4969513091846,77648642060,0x24483c9ae248df8,0x543324d79ab44eb73619e1ff6d59,0x48525de21990c6ad13ad411d,288453197,0x48525de21990c6ad13ad41,30657910361,0x543099f9b030881e4,0x48504332267bddf3561d,18957188,79236779229517,0x2201229af1b34e619e0ada9eb,309518668865,18743884990571,1169403786061,0x2218ca0337f89a59f7b44c6ed,0x221802402da9632d897d35,0x4430049956899f7b3ec6213c0532a7,0x2218028900a58cb62401642781c,0x88600a24b21bca,0xd480b2ed4877291a35eb32a7,76815962351036487,0xb0218020ab240f,0x8801cf6afde57efa40b1d,19809194804973,0xb0218020be240f,633894233756327,0xb021802c02720a52fa3b1242759,0x10122d99cc0905f450,0x2c08600a24025b33905820482e40f,0x2201514c042731b945b993dc,0x2c08600a24b21bce414960811d89,0x2c08600a24b21bce414960811d,77379667206,0xd5c310742fb0cfbe81ecfbed,1209057300,24207241020993,0x4810219689643f6e6f]
def lit185 : Array Nat := #[74989064244737,0x442f18aa69f2f064d9ecafdc453b1ede,0x5810c00bc62a9a7cbc099ec9b80f5c,0x2c0860010d146cbbca,0x9020010cb44e6f59,633894226479411,77379666318,1209057286,18891520,0x99928da9af1a20ffe6c33e4,2363450501611,0x240993ca05d4af0cf29d95d59,309518992961,724761834399065,0x29243da1962d822,77446379606402442,0x2409928b3ad4ba20781824,0x2408a3aaec0c14b3dfd1,0x90264a0cb3ad4bae6f,0xb0020ab23af,0x58132255aa010559,633894897730479,0x222892c530443ab3cdcefec5c,77379748258,0x162a318079f868dc807ff5c,77379748284,37578133856241,0x112aea3be1b21f61,0x44c94795aa5d293181c6c7a1d5c77dc,0x88602f413077,0x88664a0cb54720a5263038f43ab,0x4cc94196a8e414a4c6011c7a,1209058566,18891540,4836230721,0x4658b479e93462453822,0x522e5a3cfa56531017914e0a3f5c,4686648731018,0x44332089566aaf0e,0x72196a879e4cb29d135,0xb04b50f3cf9fa246b61c0c43affb0007dc,1209057724,0x445de98cf7b4a2ab,154759381679,18891526,295180,0x2274d1e28920fda9bfa6fe84a,18890772,0x1154d95f8ca49d14f047,0xf02b026caff946524f047,1209008782,0xa8805a3ff9f7a58a7836af504509,0x151795cb805a3ff9f7a58a7836af50,0xbce0052a5238a78311386a6af05a76,18890762,295168,295182,1209016976,18890890,295170,0x113a6859269441fa6fe84a,4612,4950117797390,0x48038490457bc]
def lit186 : Array Nat := #[0x1200e949052df45e7e59d8d,8924580070,0x580080f84cbcf1676f,0x2448068407e1240b5e099d,0x2448068407e1240b5e09,0x2448068407e1240b5e,0x6c0854099e124114b5ae5,0x4808a034e102d,4950117797392,0x3600f3c24e1b4f066693d223de89bfc,0x1b0201e7849c369dd832c799a5e,0x169f96a32e5ff45,0x42c266e1b83334b523e477cd5e1e3da6bf39719,0x4228079e9c1299ba686dd83334fca12da91f23bf197357878f6,0x1b022a401e784a66e9a1a6d3bb06669f96a47c,0x42c969f968bfe1e345,0x8592500f38241b821d369f96a447865ff9cbd2c01f6,0x10b240963b4fcb45ff45,0x10d0e9b43a39cbc01e01e3ff,77345590584,0x480b426589fce,0xb01692b428a1b505d9e6993f5,0x2c040692a651529389a0d07bc8d,0x100c990649fefc447e9,0xb0101a4a994549b4d271341a0c937bc,1087425466,0x84548068609fda,0x58080d26654ca2a4da69389a0fc790,897265056869657,0x16021199ffe025bfd9306e505d9f74b047,0x2c0423201a1827f49ffe03e16fc78fb260dc8d,1208524852,0x21140129d3a4579aeadb909e519,0x5808a00640e7a6ba8f5,0x2c04500320744f4d2c7ba8,0x42019e6710cd629f3b5f5,0x200c81c42ca1a267,0x1602112927600c81d13d34b1ee,0x21143206be44cc3b3,0x160228019039e9ae03f82de8,0xb01089493b00640e89ef2266,316807529424828,0x160249dea803207115c87a9b0,0x108740437a04d7e8ceeaab97,0x580875277aa00c81c45721ea6,4950117647262,0xb0114033cce9d699671ec7f,0x2c14321b44d31ee8,0x8894033ce75a91ba71ec7bb5f5,9987412965,0x2c0422524ec01903a26ae,0x2c04500cf340e28bceb522cac7f,0xd81143206b30ecfc,77345588238,0x2c0400c824f507cb51a9f5,0x58084754019049ea2e,0x4228025013d9827e,0x5808a90019049ec1c6766f5,0xb011520032093d8388ece6,0x1602112a40064127a8,0x200c8244d37a6d8f62,0xb0108e4952003209134de,0x190099408a613427cb,0x2108952004b32824d2c4533d09]
def lit187 : Array Nat := #[0x160211c92a40064126a8,0x10844a900309665049a3d09,0xa4ce40115269f7c62,1208524816,0x16023034e893072a40fa1,0x24045007609839509,0x36006129c2b7c16495119bd63d98a29ee,0x241400ce1cf60b349e619,378097873117,0x580b24c0d3a2793072ad27a1,4950117640104,79201882232073,0xd850033876c42aa935a71f19,4535591742941,0x2f31ccf2ed27a1,0x6c08a00670eda2215549f96,0x1b0a00670ed8855527e413d,77345588126,0x42280250dd945968b98f787ee57e58719,0x444540183626a8b98f7818ee,19800470562825,0x8072c926362b67b5bd,0xd811400c1a744d509297b03198a29ee,0xd811400ce1db44d509297b,0xd8222a00ce1d13545c818ee,77345588136,0xd811400ce1db44d24daac97b,0x6c08a00670eda26955256,0x46712506c4b7ed93,1133897471453,0xd8338724a0b64ee,1208524814,0x5808a00c297a6bd0de4b321a93d404c7bee,0xb084300c0d997e09e7203f476f,19800470824969,0x4815006708af800910cbc6acb19,0xb0114360a2ac7dd,0x4815006708af800a8978cf7e,4950117706286,0x320061290808ecc666,0xb08430065d7265f87476f,0x5808a1b00151dd,77345589160,0x3600338a36a927a447bd0ffa0d03ee,0x1b0019c4885966dad7e3d,0x420067127ff90aaeccfbdd,1208524830,0x1b022a400671ac1c5f7e,0x6c111590019c49ac08a74337f,1208524840,0x1b0228019c4946d7e410ffed40f3d,0x6c08a90019c49a55fa2,0x1b022a40067126957e,0x2548024d6cae5e2,18883200,657909132785550,0x480bad254bee42907bfe422,0x1b3a41178893feddca41f,7663896192409683,0x6c15ca6487e41146789ae09,0x1b05729921f904519e172ec7f9ae,0x241596843f2033c31fe6,81102951860668024,0x1eb4f90649985e7e9]
def lit188 : Array Nat := #[0x139008a62c204da6cf3f18f71ef,0x4028840d740b6,20376412491010,0x100e599ee98329db82df995cd7f047,1105141257729,0x13a26c9a45f855de1267,0x2a1c80e87bf45a2bb6,0xa0cf3b9c931,275557649780,0x20283ada110a63c07241,0x5c512665e131fd03e76f,0x80a1ab6844298f4101,275557649730,4305588277,0x20b30ca48110ceb1ff4,0x6619439a6408840575458,0x6621439a6408840675772,0xcc32877cd210092aea49d8,0x96bc6524088576eb985,275557646849,1076397058,0x82cc328849e54aa4e64858,0x414a194424f2a4c749921,0x416619493c191cca6cf658,0x129493c29967a09deea4c766e3578eef2,0x829432aa887d278cf719194e12cf7ffa09decc74,0x10598651093c67bd4aa4c858,0x414a19554424f19ef526331721,0xcca49e14cbfe59e77ba931d9357978d61645361,4305588225,16818704,25452928700568,5375656350217,0x5c3a2390b4e1a8167a,0x198e39210b8597531,0x2e4ca1c60e85a701c3,0x402880b2e2c31,396091689760,0x402881d0aed32,6184698577,0x2e2871c8e85c36a63e0,275557601458,4305587522,17618908353944,0x331c62d97142b25bf31,0x98b50be9eb0cf76b4996d93,0x5c21438c1d5b2e34812,0x102621430756cb8d20,0x5c214316cacad793d,0x5c21438c455b2e2ce5ad59,42025766895,0x5c28850e31156cb859b1,4305587570,0x2e14418907d1d5,0x5c2a621438c1d5ae95d1,0x5c21438e5a4756f99541dba7560,0xb854c47aa871cb4915c756f995d9252e9,67274805,7016067252376,275557429937,688714521993333,1076396210,16818690,0x828ca4473278c075e0893a29f4]
def lit189 : Array Nat := #[0x4146398359d6b1eca514ebef7d,0x20b30ca1922d9077d8,0x5438c91651265e8fa7bbad93,0x171438c9165179bdd207d3d,0x10143245945e78bdd20,0x9442877cd086e8b1,0x90a1c648b28bcf0c30105df5752,16818738,0x414639863d94c49eb514ebef7d,16818712,0x5c28838c92ed1,0x4850e3130eb40d30d0fabd7,0x48917675b36bd3,0x121438c916b976760,0x4a2143a2c5fa4c9f17676c5e6861,262792,0x10127e2477d64261950,0x3308130cb11cafaf37a,68888420504,1076381570,0xb85090329844bcdd1,0x6611e8994a6863de6bf15,0x2e15308f16fd68915865cd29,1076381592,0x2508213598beb991a04ceb670edb73d251a109,0x2508f084d662fae91a04ceb670edf6b73d251a1,0x254c23c2138168917eba4685e9899d6ce1db1ebf6b73d251,16818462,16818456,325898163608450,262788,1076461712,16819714,262808,16818320,16818336,16818310,262786,262800,16818592,262790,4106,68792887174,0x8017ca4fd950,1074888862,35220649659472,0x4408e309a55ce77826af6d,0x2204717acc262ab894abce7ccc1,16795138,8844637965715,1074890630,16795166,0x9f5c458e8930670,0x27d758c764c19a12,262424,16787344,1074800560,0x4278c45250d6aa,16793758,17609516913072,1100594807185,4299198465,16793744,0x2e097047190a95315b925ed]
def lit190 : Array Nat := #[0x440a2698515553c1dce4c05fa,404944586326448,0xdc1181b1a74b9c7a56fa,0x44b8238c0da08ed,0x20a25c118334103db9d6d34b84bfbdf6e73b,0x828970460c86d11a40f6fa09,0x8912fad57ad522fcb9c8ae783,0x222fac997d127e5ce903,0x113e456d95fcb9ec,0x10512e08e3064368aba,275025365157,0x221d10c86d1eabd375255109,1074799018,16793734,262402,17024030,1074856368,16794630,262416,275178101768,1074816944,275177855674,0x100478f5048131a6a52f6,70439172889234,0x130387c20cad4263619af4f6,1100612076394,16794014,350441626565878,0xb821db2c7b7129,16794032,1100613290285,0x443bf48a54a9b497f25,0x443064ea3f6a097f7c6be952,0x225c77e90fefa18962db73da,4299270665,0x8020d56c94b41,0x170458c453a65e7a76f,1074817718,0x224433430b44e57e1cbd58d7a0d2b8a61d2,16794026,67175981,262406,550316428111,67177298,1049645,4100,0x320f08801b32575a,0x40088505520070,0x40f82415484901,1344416538,0x27d70992714af2cc903f6,0x40090298a66063decf3,0x4009926814c533031ef,275292430480,0x119a428957861537e31f,0x2324d214486f55b056d4f07c392953505c2c57fa,6369526314269,0x80312a41195610a40f,0x401895208cab085,0x401895208cab0,4297273184,0x1254823080dba8fdb1a,0xfc148a684f2f422f,0x1f82f591b1342797a7a]
def lit191 : Array Nat := #[0x150952f8232a0da2cf109,0x2016e2a6f5aa23077,0x2016848b8beb7abebb134f7a,275292430506,4301444226,68096061,1089536538,68824952208,17026464,0x4019690f996477da4b1af5ed57de2b82b3d8,0x1f243f634963117afbd3ee5e3f9,4404796943002,0x2a27cc3559e73f8d09,0x202db1842b3cf74,0x27362424877e5def77,0xc49f3567e6a61c4662e263e9,0x40496d8c452137a,0x2079b62d494ba035a4e9bb09,17687526903666,68824952234,67210066,16826528,0x13a8f9a3612e4dd7c5370,0x20205e2683105696d272125542,1050157,262530,67211265,262544,67572896,6352711324957,0x2338a5c2d132f9e8337,0x41696271b1a9f3cfbc55a2684f11,16802970,0xa8678a6e81adcb8d1109,262546,262560,0x2338e0fd130cfb1a,0x2752b8fd478a6b44f0,1050121,4102,1061728,1052673,4112,4128,9047676370955683,1104452682001,0x18979167af5d3eedaf,0x10021505ba4895c68f82c67dd,0x406385416db2e7,0x40094a660b1505ba4b16af22cf19b895d416da3,0xc4a4f22cf75,4314268289,0x8090c851a41375,0x20343215ac6904d8ceda95f15,4314268177,552255770485,16852610,552226402983,0x101a584526d77607a,0x101a58449455006d27c1,0x4058459586683b,0x80d22ac224a2ad27,17257074965,4314268794]
def lit192 : Array Nat := #[0xdc9104cc1e22b31,14796034831,0x37488e8b3e6fd409fd21f,115594016,60632650056702,1806156,115496480,1806144,1806176,1893919220179,231191311,7224701,28221,28837906,3691088363,450578,7040,115641422,461660401,115639392,451346,7052,110,11303,11499,11507,11515,11523,10839,10943,10895,11211,11379,311123164797,0x233c842b52230df6,0x40dd19e6c0856a56ea2bed23,0x12119e4215a92d136,0x201043ba33cd81178c56a4b56,0x101c195cf60552c2b,0x100873746792ac0be,0x80430e4c3182ca49,0x80470315146bd6,0x2010d30e4c33c982ca,41486469993,72206265508089730,0x5200869872618a9d,0x148021872618ab04582,92327443525912966,0x587342b00841519,0x1218710d0ac0213e,0x12187264342b009601,0x101b425aa9cfab0d536b2f,0x8042eb6f1b6012c9313b2673,0x1020218710d0a41096,0x9144b1fef57d,0x1008e10d0aed05c02a3c265cb1feb90d,0x1008e10d0aed4105c02a3c45265cb1fe,4513417408891137,571263453097749,0x813279cac02a387c49897d95,52851725379855,0x4080861c4342904142,0x4080e21a61c40a,0x4020c686a09444]
def lit193 : Array Nat := #[0x5202038c20c5a61c,0x402062ac09615fb4,0x407ba1ac08485,0x4021eea6462ac084,0x8040c579f16ef4,72206829540125442,1087194469,4518204293424710,1107573347829,72206650074801534,17628575859713,0x8043db04224979f66266,0x8015af0447a87863df,0x100c21eea64150d36084,0x4021878150d0a410a8fb80121,0x4021878150d0a410a8fb801,0x4030861e990543429042a3e,0x407bc2dfbe968a2e6,0xa4010f20178c29298301,0x100d5e402a2266ed0d,0x40808790282a126266,270036336,0x8011b8c678e1a87b6447,0x148080e30861e43429042,0x2019d20c5546bc644,0x100861e2aaf5a2e66,0x148080e30869878a,92332649397556888,2164329563,80281922,0x804703140a7884,669406174713082,92327447518890374,0x5202038c2045a,1076922626,0x403085d42413a01,0x4021b50aa25ae76d9c0ce65a77b,0x40308215d6de10904eb0,0x100c208575b6642413a,0x9934420ca48ecca4a,0x100e308215d6d990904,72801218732181104,0x201847084943c9f9fa,550865853694,5635537682972,68923140358,0x100e3089101267121,0x2011c45722b2a82eadb25e7c0ce631f,0x403087ba99904,0x10089255637c3b79fb03f,0x80430f49c5ccaac6d0a26,88055276296,85803786323466,0x2706f8b4a53e15c5542b1,0x4e310df1694a7c696ae15c4b5542,4518228443816216,70597319434628,2200357085287,0x201c12d0cc2bf114a,90163524966022,1408805077594,0x27048c20eaca4a,0x100c9a41841d596acb42,0x27288c20eae2b1]
def lit194 : Array Nat := #[17653123400068,21494604347714,0x4038c091bc2988a,22540940515590,0x403144064d5aa844,1375863692,1108141323588,8717246647,34807785471,0x20404b427dc44239,0x408097a6284fb928c442,8884822484847,21497870,0x80a60a6b015915f54dcd1dc,0x202d82d1b4d0ac817bc,0x4068da6d8aa473,0x52014e9649a63d6c14d0acb18545d5,17264030093,0x520146844d08a,5635334316290,88052098692,269771013,0x2028f89a15845f81,0x2028b57be30bda29a7e708a,0x102050c19ae5615969,88055267738,4419724394628,2158461223,5635335809282,0x10141a2100be4cb31,0x1014122be8078d11,17678523763274,0x405221100f1a40311,69056743556,8632443567,35242269522922,1410861346,69058240932,1375863558,0x4043a5628055565a4e8a70d,0x2021d2b789402aab2d270d,4525865292136789,4419796607242,0x2028d04b50d43c3c9,4432746094724,0x8012805cbe30acfc9427701550d,281663279874154,0x400941a0af79697c617967e4a,0x80a046e32da1a87b65ff655d,88055285378,282894736063812,1375863834,565734301559748,69058234626,0x102a11a3653b3cb93a5,0x1014ab44429db270,0x20295688853b017c47ec9,0x40510ab46210a4a,0x80a1922d429bfc9,69058234628,1078310165,0x40510aa2a0a4a,21497868,0x81574ac9970882661779a4f1a787]
def lit195 : Array Nat := #[4316090626,35358335091729,0x4025593eeb31af,67438916,0x80a546e32fff8f16c6d08479f,1104593333399,67438914,335904,88050548870,0x46445980900d21c2ab66,0x40191166024034870a05ad,45188975,2289500771,0x401911660ead0900d70a,0x407571e0c4869,0x10065d5c5838c0900d,0x40c12d11662b42aa68f2efb016d5c,1375789826,21497990,0x200c88c1c64550ecdc29a,0x200cb888c1c64480ecc870a,0x202abab899108905ff69,21496716,0x101b462128882c23fe42,0x103044598113b7915e291c,335886,335878,0x2008b64a8b23c3402,5248,0x47461025884ab3a2d,0x8c204b58b0bcd,0x11d38610259cc0ab18,0x474e18409669cc0a,0x11d386c51027569c,0x8e8cbab1054ac0df4,0x11d18409652dd93e7cd,8037546302938458,8037637974721141,31397023338754,0x7218489668a73a,1341117958665,502345893504650,7849154586010,0x721848968129c39,85866204645969,0x723861225a04a,31397022605941,83954966818,335819878724,0x721a742ea12f5a0e761c9b6,0x1c86a0280ab0e5c,0x8ef13a1425f665d224e2a8a721,0x23a03c5073b32e82b037,0xe403c5011cbdb32c49e6,0x721a4680a94ac077e72f6c77f,0x11d01e28397b665d1666,0x390d234054a5603bf397b6,0x47680ac535cfbd37352ee4d3,0x1c8691a021e3956603bf39,313603107492982,0x723a74205513bd90b8db0a09fb165,0x6f616c58f6fb7,0x7238691a0268a,0x1c869d692111fb4]
def lit196 : Array Nat := #[0x402b070265787c,0x80a0498885ea,0x101431e110b819f4642e783,94732148949517,370047456834,0x56c26404b5806,24947737035616,24785222632461,0x8182abe915cb46,396426123168672,311772861,0x201582025caa9192fc,0x40b9204fa6e2914eadd,0x2b118288097243027d253716a,1512606724,23634480,0x9814421d470c5f265909b4dc,0x403028843a741689381bc,0x158c0a210ea38498abca9dc,0x563028843a76a8289384d,658276468316,0x400a20d82890658bd,0x42a120ec5cc99f2,0x8015120cb07b007b9,0x562883028840d828,0x563028843b754,0x2605108751c40c2e6d8b826b,0x158c0a210ea24e20617356ce1db6e7d8ca9dc,0x562883028840d,5920749791364,564351938379292,92511715490,0x4008744b345e1bc,0x15821d11492d4dd97d,0xac1283a269638d0b823270f24839c6,0x2a09678f05b11fc8d778a537,0x5a0a61343a0a170464,0x5a20c0a610e81c,0x400a660f6419e,0x400a6a817267583d906,0x400a660f641921,5951417944060831,0x801283b502b1264913,0x1002984aac0d710560f64,396386870248352,0x15825074449c112d21e126c,0x400843922d19ee3c,0x56282507443927045e4b642105,0x15825074449c11792d21487fcc9bb38,64506813555299,0x5410e4aa4be6537,0x5a2825074439392728445e4b6421,0x402a610e49caa4c86,0x168a0a610e4e49ca111aa4,387086357241,0x5a28c0a611291c,0x100809411262ac86,0x402880941d112918eab6a,1512603780,17217024505,0x8051066c91e1dc,0x158808649881eab5e666c,284825102857,0x158809431192398eab6a]
def lit197 : Array Nat := #[5920749792654,23634434,0x80431a5033d8374f9fc,0x4020c4343a08a819e,4415302430396,5084219784751393,0x158831010e822a06,0x4020c4343935745ca5b7b04d7e,0x5620c4043a08a8,378794910214178,0x100c43499c467be535cfbfc,0x5a310d0e99c467927e,0x4020c42c98678f7a7c,0x98c28f26c49c3cf0a8a7b5,0x2d10621a1d625ec1667119e,0x40404051ba8193c,396387096258566,0x163439e35b94d73ef61f9f8fe,0x8041886875897b0599c465e,0x15985067a497d35b5,0x2010259e789a8c7cd778ae37,6193548379040,0x5620c4048581796460d,0x5620c40439279646,1512603934,0x908090bd4421b21,0xb2bca210604392ea2,4965299470764,86082253351839,0x8042021c9c974a0c77b21,0x158a21060439392e86,23634436,635004146271875,77579497132,4408921361806,0x158a20c60c460935b9e,4512400842419106,0x201484a8c137204fc,764278859585,0x202c4afc137204db5eb9f,0x14be0935523ce2af,0x5628831031192f824d6ead51,369288,67280030,6050564124,0x10004212a05f9606,653187264026893,1103993346984,0x2d1416900cdcb0751,0x2d1416900cdcb07,1512579360,0x805280b4bbd03dc,70543296501773,0x6c08e52439dc40b4d,23634052,0x2000cae4e52cf9d13d807c946,0x100c01d855e0a7393a0f0f26e7cb3ee5c,0x800214aa0fc17272967898e74946,23634080,0x8052977a079fedc,0x20148085b283a3373d80d,6063170989548678,369282,4619709]
def lit198 : Array Nat := #[24536673055,134390071,5639694775,2386757,30401,3584007,236144401,2240567,23966097,5812625,2271691,289950,88389,2706197,34555166669,733590487,2271675,765517713,765613969,17212514903,2271667,3253987,576347,16907625,6446629,31532541,16863741,1450590,25798005,824184741,783262951,3223615,557049705,5132553,2927375,2927391,2926867,115045,2926163,2925739,2280261,74310515,3974451,183030743,1429930,4352549,527651,2960659,134793215,3352447,3352971,104773,715421537,17396168545,17245676247,8318305,572517729,2723653,714013011095,81651491,183025959,3843983,6882838023,27657]
def lit199 : Array Nat := #[25035597079,0x84eb2efb1e78f09685f5932d6572e7,970855,249279303,86110351,1946996,76869639,80343095,346702165,3810931,3810987,688903485,715301983,134390879,176698271,191370295,5830105,136093831,134344677,4306954351,4336380015,134610709,134390463,134394855,191365999,135373375,176693823,1033938785,1159761,657074255,2622257,2500667,135377815,176698263,666230779031,782780329,176693447,135372999,782782377,95710163,2750277,919439,462260,1841169,37109943,1159845,1159785,5719657,6936905727,4597181,19671410767,32843225,218351209,6991433119,4108351,32067993,95350179,747734,2493253,105310579,791095,135373767,176408385,2140899]
def lit200 : Array Nat := #[576227,2810809,738500,1488964,143900641,20804,7357665,47219575,47219111,2047300,173014340,142641085,1475773,1311849,152552553,142786409,4563919735,368944,142733245,4042943,666216100767,3295085,1417277,3745347,665652945463,78079279,6053555183,1482813,4966572911,70033,755983,2239915,2861003,47270858,2650077,560411,3196909,99693,2696451,87550451,73691511,2413385,4008435,24528106479,125293,665692856887,101574735,91908879,2239247,77787151,82964583,2347005,2709357,77393935,0x50754b7604d3e5de3af,2385917,84078703,6206047578675,456945902901,164546563,0x4f62546229e39,39815554783,73590068953,672506759043]
def lit201 : Array Nat := #[0xad40f1d2a69e513,0xb852ed1f20a0c7,47369623,3025202624,0x7c5456448062d09,0x1201fcd882d0e452e86d03240f,0xc4ca949e8aabbd38e5bf,164333627,0x108aa9ebb20172839,0x58d02a805c1835344d9,0x1498d027805c1835344,0x16022aa7805c0d45,0x5263409e017060d,5827897737850991,20000030,5772921483948135,0x4aa908793822f20b7748070dad,1280000434,20000006,20000050,0x98b2124fe74470,312500,0x3714155f3822f20b8201c346,0x52bad4a096f9c,90543844794518,0x26253c0393880bad,0x2918953003ab728b19d,19997314,0x526196ea129459c,0x5259619796ea184f96bca516,0x2528055e2b07a9,0xb1e14a3c039455bab07,0x58c1f0a51e0005ca2c6a,0x29318263e14a3c000e480b,312458,0xa4636ad4cc5f096f9c,0xa4c18f2dd6ba309ff1a998bf1ef096,1515144584365,47186479,312450,5821714643644288,0x2940f2c27cb5ed7369409,5797429639462934,5661208348606,94930732190,4882,0x9811c424ec6f5,1275683456,20937112084890,0x981143b7092046572,1275683464,19932554,19932544,19932552,311446,19931802,19931784,311434,311438,4866,19401754,19965312,19965338,1311791206962]
def lit202 : Array Nat := #[0x98b66cdfe548,311958,311962,5110891086,79857673,311944,4874,79692374,79693833,311324,4864,4872,4898,76,345,10555,10611,92,90,401,11555,11319,11435,10911,10855,11267,88285379399114537,0x422115e71414946,74459711159993637,1074301110,275027825046,0x1f023a210681970,88018469285254985,0x4088610d8a9b6d7affaeab03,281628019550752,9101173362351,0x4d5e41c5a24c5241f,0x400881289a455,0x12d124409b890c2a05f7,0xf871688c3d2204dc484950,0x100e12861e92c7d717525,0x6899f4be69c3,269363693,1074301062,25710112,68756719894,18178642615845,16785954,1138929782352,16785974,16785926,17375520,11085828937,142340312751,44117467493,90352573379024,262280,1049157,0x949c7832d1ba8aad750,0x25aea2a01fc9358d,16785806,0x10873e9179a3cd3e8,67143353,2272206299627]
def lit203 : Array Nat := #[16785808,262278,262286,4098,0x80422beb19c6,0xa88a0a70f0e43e98781,4304244409,16813454,262710,0xa94a0571a683a49,23109251438576,0x2a08752c6c1ab1b7,1100646408405,728986967786,68790281248,72131915264203874,68790281744,0x8021cae73555,4413753490829,16810886,1410566560,0x403b8819b64658,5776980641968,0x150ea5e268876c99,275161944089,0x5410e8542064ab0,0x2a110b3493c80640b4ac99,16810896,5919843317270366,67243545,0x542043b835aa6,262670,0x7c114501aa70,0xa8c22a3b177,0x40511ac133c6de0,0x54123be80dd489a0b399,275432514637,275432514713,1075908260,16811066,35358542949856,262672,4104,77382526889847,0x40410485f9e64b4d,0x4040613a1d15554161,275958021709,1077963582,1103834666337,4311854105,16843180,263174,4112,0x8cc20c0de07e0b3,16804670,0x2a0c5a31d15c94961,262572,4102,64,96,9719,21006852,287752,0x4613c5e51855615d]
def lit204 : Array Nat := #[0x1c17da00ad12a792,4548371441840,0x201c27c42c1a9b157e5,4548371441800,71068303778,1110442246,0x4200e110588c20,0x422500e12a416230,1275137972,118312944702,17350660,0x4c0105d4a5972,1110442376,2838820780,17350662,30288130609266,271104,4236,0x10b8c52945010919898549,18142271246866,0x42004189485936c,126770915726,70868034184,96637936812,386551387940,96637938194,0x44e1a6734526f,1107313034,1107313032,1511098254,17301766,1107313166,0x4210f502dfd11bd,17301768,270340,70868569230,1107321354,1108903438,17301896,69062927762,1107321486,17301898,566897761168139,6185095890062,0x10147184946e2b2ef05,96642123282,270342,7936246606,0xdca201a2b33705,270346,0x76510a2c665120e,0x3720a22a2317705,270344,4224,70968902308,1108886026,270616,17326372,270724,270730,270756,4230,1082421,4228]
def lit205 : Array Nat := #[4385109,4234,66,92,12391,12811,473,477,112,497,4520,4490,1147953,73481245,18366496,286976,4484,1146929,4480,70,82,421,303116,9062914126721319,4272564436809,1143474234,17866784,279168,0x2b8f092d110159a4f4e74,4362,401,461,11983,13219,68,377,4106,4154,64,11307,11147,108,11543,78,124,285,11671,457,11723,493,501,341,409,12043,11887,10771,13123,465,10803,413,98,11991,469,11895]
def lit206 : Array Nat := #[96,13227,12007,13131,116,309,13243,425,12695,481,100,12267,12339,106,437,281,417,10987,12983,369,12407,11739,12215,12827,345,12635,505,397,385,11839,13079,1]
def litRead (i : Nat) := ((if i < 6592 then (if i < 3264 then (if i < 1600 then (if i < 768 then (if i < 384 then (if i < 192 then (if i < 64 then lit0 else (if i < 128 then lit1 else lit2)) else (if i < 256 then lit3 else (if i < 320 then lit4 else lit5))) else (if i < 576 then (if i < 448 then lit6 else (if i < 512 then lit7 else lit8)) else (if i < 640 then lit9 else (if i < 704 then lit10 else lit11)))) else (if i < 1152 then (if i < 960 then (if i < 832 then lit12 else (if i < 896 then lit13 else lit14)) else (if i < 1024 then lit15 else (if i < 1088 then lit16 else lit17))) else (if i < 1344 then (if i < 1216 then lit18 else (if i < 1280 then lit19 else lit20)) else (if i < 1472 then (if i < 1408 then lit21 else lit22) else (if i < 1536 then lit23 else lit24))))) else (if i < 2432 then (if i < 1984 then (if i < 1792 then (if i < 1664 then lit25 else (if i < 1728 then lit26 else lit27)) else (if i < 1856 then lit28 else (if i < 1920 then lit29 else lit30))) else (if i < 2176 then (if i < 2048 then lit31 else (if i < 2112 then lit32 else lit33)) else (if i < 2304 then (if i < 2240 then lit34 else lit35) else (if i < 2368 then lit36 else lit37)))) else (if i < 2816 then (if i < 2624 then (if i < 2496 then lit38 else (if i < 2560 then lit39 else lit40)) else (if i < 2688 then lit41 else (if i < 2752 then lit42 else lit43))) else (if i < 3008 then (if i < 2880 then lit44 else (if i < 2944 then lit45 else lit46)) else (if i < 3136 then (if i < 3072 then lit47 else lit48) else (if i < 3200 then lit49 else lit50)))))) else (if i < 4928 then (if i < 4096 then (if i < 3648 then (if i < 3456 then (if i < 3328 then lit51 else (if i < 3392 then lit52 else lit53)) else (if i < 3520 then lit54 else (if i < 3584 then lit55 else lit56))) else (if i < 3840 then (if i < 3712 then lit57 else (if i < 3776 then lit58 else lit59)) else (if i < 3968 then (if i < 3904 then lit60 else lit61) else (if i < 4032 then lit62 else lit63)))) else (if i < 4480 then (if i < 4288 then (if i < 4160 then lit64 else (if i < 4224 then lit65 else lit66)) else (if i < 4352 then lit67 else (if i < 4416 then lit68 else lit69))) else (if i < 4672 then (if i < 4544 then lit70 else (if i < 4608 then lit71 else lit72)) else (if i < 4800 then (if i < 4736 then lit73 else lit74) else (if i < 4864 then lit75 else lit76))))) else (if i < 5760 then (if i < 5312 then (if i < 5120 then (if i < 4992 then lit77 else (if i < 5056 then lit78 else lit79)) else (if i < 5184 then lit80 else (if i < 5248 then lit81 else lit82))) else (if i < 5504 then (if i < 5376 then lit83 else (if i < 5440 then lit84 else lit85)) else (if i < 5632 then (if i < 5568 then lit86 else lit87) else (if i < 5696 then lit88 else lit89)))) else (if i < 6144 then (if i < 5952 then (if i < 5824 then lit90 else (if i < 5888 then lit91 else lit92)) else (if i < 6016 then lit93 else (if i < 6080 then lit94 else lit95))) else (if i < 6336 then (if i < 6208 then lit96 else (if i < 6272 then lit97 else lit98)) else (if i < 6464 then (if i < 6400 then lit99 else lit100) else (if i < 6528 then lit101 else lit102))))))) else (if i < 9920 then (if i < 8256 then (if i < 7424 then (if i < 6976 then (if i < 6784 then (if i < 6656 then lit103 else (if i < 6720 then lit104 else lit105)) else (if i < 6848 then lit106 else (if i < 6912 then lit107 else lit108))) else (if i < 7168 then (if i < 7040 then lit109 else (if i < 7104 then lit110 else lit111)) else (if i < 7296 then (if i < 7232 then lit112 else lit113) else (if i < 7360 then lit114 else lit115)))) else (if i < 7808 then (if i < 7616 then (if i < 7488 then lit116 else (if i < 7552 then lit117 else lit118)) else (if i < 7680 then lit119 else (if i < 7744 then lit120 else lit121))) else (if i < 8000 then (if i < 7872 then lit122 else (if i < 7936 then lit123 else lit124)) else (if i < 8128 then (if i < 8064 then lit125 else lit126) else (if i < 8192 then lit127 else lit128))))) else (if i < 9088 then (if i < 8640 then (if i < 8448 then (if i < 8320 then lit129 else (if i < 8384 then lit130 else lit131)) else (if i < 8512 then lit132 else (if i < 8576 then lit133 else lit134))) else (if i < 8832 then (if i < 8704 then lit135 else (if i < 8768 then lit136 else lit137)) else (if i < 8960 then (if i < 8896 then lit138 else lit139) else (if i < 9024 then lit140 else lit141)))) else (if i < 9472 then (if i < 9280 then (if i < 9152 then lit142 else (if i < 9216 then lit143 else lit144)) else (if i < 9344 then lit145 else (if i < 9408 then lit146 else lit147))) else (if i < 9664 then (if i < 9536 then lit148 else (if i < 9600 then lit149 else lit150)) else (if i < 9792 then (if i < 9728 then lit151 else lit152) else (if i < 9856 then lit153 else lit154)))))) else (if i < 11584 then (if i < 10752 then (if i < 10304 then (if i < 10112 then (if i < 9984 then lit155 else (if i < 10048 then lit156 else lit157)) else (if i < 10176 then lit158 else (if i < 10240 then lit159 else lit160))) else (if i < 10496 then (if i < 10368 then lit161 else (if i < 10432 then lit162 else lit163)) else (if i < 10624 then (if i < 10560 then lit164 else lit165) else (if i < 10688 then lit166 else lit167)))) else (if i < 11136 then (if i < 10944 then (if i < 10816 then lit168 else (if i < 10880 then lit169 else lit170)) else (if i < 11008 then lit171 else (if i < 11072 then lit172 else lit173))) else (if i < 11328 then (if i < 11200 then lit174 else (if i < 11264 then lit175 else lit176)) else (if i < 11456 then (if i < 11392 then lit177 else lit178) else (if i < 11520 then lit179 else lit180))))) else (if i < 12416 then (if i < 11968 then (if i < 11776 then (if i < 11648 then lit181 else (if i < 11712 then lit182 else lit183)) else (if i < 11840 then lit184 else (if i < 11904 then lit185 else lit186))) else (if i < 12160 then (if i < 12032 then lit187 else (if i < 12096 then lit188 else lit189)) else (if i < 12288 then (if i < 12224 then lit190 else lit191) else (if i < 12352 then lit192 else lit193)))) else (if i < 12800 then (if i < 12608 then (if i < 12480 then lit194 else (if i < 12544 then lit195 else lit196)) else (if i < 12672 then lit197 else (if i < 12736 then lit198 else lit199))) else (if i < 12992 then (if i < 12864 then lit200 else (if i < 12928 then lit201 else lit202)) else (if i < 13120 then (if i < 13056 then lit203 else lit204) else (if i < 13184 then lit205 else lit206))))))))).getD (i % 64) 0
def litA : Array Nat := #[0xe00845080032018028860fc1e83c0490580544201d00800c3c82d0161c8370850ec004438770e21c03986f,0x15627cee914224404800f21342647c8f61e829c5309c1ea3c0770ea13022c778e61e23a0760fd1f83a4738ed,0x2804808b1142043fc7f1672924e89a1322085989e1382344e49a91721642884100266414a511b29640489965,0x36a6b4cf98730a6d8d59822fa5cce41c7370690d119c336610dd1b73405c8b896d2fc5e8c197f3425a4ce97b,0x41c819019fe3f67e0fb1f53e279d17a2d434849009e046a86d02a043c27791621c3c8775171f43ca77119233,0x4ac9552a24e482935442794e89812fa524f49c1482835049f537a6e4da9b1352644c2a792ea7c4f694d27a6b,0x58eae15b2b16d2da1b2b3f63cc2d7dac36c4d5da2ac6582cf5923095eabcda7342678c7570b63692ced68b43,0x2082184202a5707f8810f01d4061b7b6e3e83f8760720500980303a2000e0740fc0083980b0140041c00006e,0x2cc278460880e8ae1262464845a03c1dc3345f8be16a1d42704d1da2f42a0450761f83b04209810c1c8730e8,0x3c44488136e690c196f2c65745e8b5168220d59792c03fc930f01dc3b45987f34e3e8401b23623bcda15c0fc,0x2023b5b636a6b8cf19231e5e4ad950342674c707e8e96e4d594737053cd91a72906c41cdb436e6e81c437801,0x13a03dbab65356684c18ab0f2da5b1a4f3ba1cdb7ad133a5fc638851da264458e90ee21c0580700a05400803,0x336d259eb1d4f65f584ad54ba93474b3b5e65edb2ae11ceda52785904edbdb1b7503a594248195a20b41486f,0x6ded8d9dae13ca774bf8ef0f2c253d97d26ab44f098326644c8aa5d49e404749651da2147e87710e1cc37871,0x4a6934ce99b692c7584a612f65e4578ad676d0d79ae12fa59db4b6549e5a5b7b636ea31c55ad1116594748e7,0x61ab8d6a99d336c2d26b4968697529b575e6cf5279156d2d9570b096c676dbab3b3badbc809335a244c76965,0x49e5e56aa413c2dcd79ae155e804ffb57692d0d8eb6567a934be96b2cec25b4b3b336d8cb2ad16ea5a5b797b,0x6aec241c8066e6d958eae17c2b4e23ad504f2c5b4b3b02e93c0ab6300af7401c497bf2bd68a4d002dd5b7cb3,0x5a0a402c557e2e0568a4f03a05e2db8309200e26beb13221e5d87302b2f62bbed002fbc4286f0e32fe5ccb7,0x5aa94d028fd63a9846389f1121e5c8b8f71a2b44d89d11a1de2d8ab10e264458850e61bc38c5d7e731e62cc3,0x1d8c4d84ad13be59cb28e87f6e75cd93322640c779112023b5ffccd1d71a47f8e98d63f473c6d80300e69cd1,0x5cab6568c0b73ed458fb0d2ca4d48b8ed742d8dabb3d2823fc7e8e922640c8a8e726644480cd38df0166bcd5,0x338668bf3ab752d456a99f33a64cc097f2de5b5d697b8ee5f4b59693365e606c792cf03cb2cdf8f704670ce3,0x6c6d159db1d616c24d097d2cb20dd7b716ded95a49af2f338e0cbb16d2674bf9ff3366ae42c1b90f07673ce5,0x91f22db4b654be97508a059f2d4500c2567a93520a0f3fedbda1a436aed8e48c1f9e324e14c279ef22676cef,0x5c6b8527c3585ed65abb4968ac756aa4d6ced95b1b5d4bb0adb9b716d2b4e4cad1a072564db756df4167dcf9,0x676c598aa9952e94d0897f2f84a07e06f96edcdb7b5d6669310c9f436a59800ca952a9d134a5f2934361fb75,0x6a2c3d842d45a6890f29c018e2142481d016005b22743c24cc16b62628c34cd8e70de00d85a4d6121655b027,0x49e22c3bb11546a54808ff0e21bd699131da5a5878c761a66d859e56a2934b3b093fe77c998853c276cee8e7,0x1121d66acbd976a94ff82726626c42caf52a5ec75ce39c2c347f8e76a2b4d519db2cf37d85cd1986c24cda4d,0x4993d5a8ae15a67f8fab631fa1c8ff97b2f5345ba97f5a4669a194b4f61b8cd87300a9ad84b6946693400b6f,0x1ce3a659b746c65f8b4804656c24bfa6a95e1c1a4b6e6ae7fc37ac7686b483726b3fc01538a336deda526801,0x1fe3f438b6e2d2d359dac04e0cadba25d0e001563ad24d69c5abb684669a8ffb65692d8c3706f6eada526801,0x6123f03824e3e8c3186b6e6d21b9792e149e66d9d24d6d0cec7e9fe4985a5bab743ead8d198716cadbc37801,0x5701b99e9da1d844d63a4e202d5d70b63674dd15c8fd6d0ced19b49334db83824f6ea7d5b499b498d9437801,0x5a69487335657293c3b2d7612c956399a5c2769261dc3ea7d1bab746ae39c3b9dd6743b5b2b6f0dc8cdb4801,0x56f3457a8fd0e0cf18f9da1db355b49f4466dd1b1a4f3b8ae4739f56ae7759db3d0ecda03bb754981b9b2801,0x1d8da19e901678c2d791fe0e0d0d268765a6d94733090e293d2606e5c2d90eeb6f68a7703bb69466d8c37801,0x6563a1b736856c7d4bd08600259979a6f6e92fd690fe67659d63969692b81abb651cc21db1b750e200037a4d,0x676b4c808ff5729f637b6e4dedbdb4ab86ca59d691f52d239dba0e6612b1d702e13fcdd438b570ded8c0024d,0xde5a668c6b65644c890fd6287d15db695a4b4db732549e1c5b2b496aedd59db7458e7f8732e03ea00126b63,0x1cecf57296964a7d0eeb685a40059d8fc498d25270713fcd9569b6e6d2b1c7e86f49e398001f55c0d8dabb75,0x90ed24cd8ec0dc774ed3746d2938bd8ed676675261dc3ea3f400ae13e8dbd27ae0334dd5ab8001cc1c437b63,0x4baae19d37490a930ed3683ea5ed5c9675e890c008fd336da4fa19a6ae3b4ee8e60e200170b096eadb9b186f,0x6167d0ce1673365ecb7b3e3b8674ed06e1fa975218736ac3b4eeb5d000dd000ae16dec24cd0716861bc73363,0x5a67d001b5c5721d875b3c61259889b746d21bda4a4f0ee7755c073334d74008e76ae7d5b71dc6ea00170b63,0x84e1b837b080e4cec0031d1da39929aa23b444c9cb5c4b8dd12ead55e67d43bb750ecc24eeae167439cfa001,0x5c6da5a417957709d210ed1d01c5271a12ce975848ff0dcb547e8e96e800179b3b0dece8fa1dd2f6005baae1,0x10f2e4ee9da2ce211ba0ed5c23fc37ae23341c4004df5a4b4c383176169353d8e64983f4fa17b1ceb8c00b75,0x1d2c7c760993ea59ccd8e70e277489b0b5c476971a4e1da1b93d86f6e8d0d278002f6399260fd5aa7d000b69,0x3fc6744ec836849ed211b92273843896763e5e87e97b5a876dba9695aa0047e17f0de931b48e63e8d0c0019b,0x4a6870ff1f33c040479a5240444c758e70e71dc7f8705827d8bf06f10a000b39684d85fc371f72d2004fa343]
def litB : Array Nat := #[0x740e41782b01a5fcbd9692d04d48b8fe1e23a0738af15a2ac550a71382644a88e11a2083d85e0b8164260450600981201f03c0487e8ed1d223c4605b04e038b29001cc0a4140180280004e8981161d41c02003805c0b00a,0x37a6acd199e334648c397f2fa5ecb49682ca5389911b20c4107d0f81e63ac708d019c334628bb15e2b4518a21282484708a3c477cd091622a44c841031fe324640ae1542a05289d136770ed19d336464889072043f8638b3,0x5c2b4535a6a4ba94d27a4d49886908205404804f99eb3d266cb61622c055ca614227a4ac9191d238440ff9f82e45c0b71692bc540a212924a41c819582ac538a19412764dc9692824c4788a912212418ff1f42d45a0a6945,0x310600bc1742decf572ae35c2b4968a7d4f69bd27a4d498815012013ac73ce49c337c6b0d41a532a648c818930c5dcbb16c2d65a8e91d03806bcd31753b06f0cf19a32e5b8b41d43726b8d51a331a5f0bc97039c728e31bb,0x4ae9412223d44a8810a1e96c6d599eb3c676c7989ae15a4b456326a4bc949262424688c11320a3e694d27a164207e8fba28448874ff9ef3be76d0ca0f41281d011f93e47a0f31e24528790ba15426821001e33b489d0fa11,0x62cc358630b614c25842fb5eabcd792ec5c4b55692d1586aed5bab3562abd4728a512a1942a7f4bc95d23a45626bad6f2b854aa8d4aa924a29112123f5c0a51462724a09312323d5089f934a654c497121a9952e9dd38a63,0x5aeaf157aa66eadcda834c694c998b314608bdd772d4590ae552aa46ded75a5b3e5ecb9969ac2566ac1572a76dcd91ab35169aca9862d5592b015daba564a8950348688ce992b1f638c35802fa5e8bc972ae45c6b616b2cb,0x5809a92f25048c818fd1f63c8788f01b432c5f8b9132224440830f41542a04e09a1101d0050086eadd1b4b686c8d71ab218420808f319e334650bc16e2d43b84c0760580716f2d2558931211f83b8768d61922f85e8b4166,0x3044a0880f01802a98b2f25d8b616b27c4d49a1312544648a1091de35c6b0ca1802e45b8a1132228448560a269cc798e3145e8b51692c6584b01562764a49412424444c840fa1a03245b08b0ee0e0c196f2ba4c0978ff178,0x2704a88d118208d79ad33c648be9762d65a8b213c2764dc8c916212408808fc1f6380680ca1782dc528841066e8dc19d31e638c598a2d85a4b295627c4d8919212102f8451ac2c24c0949221e43244a1ae3425e89e92f1f2,0x5acaf15926240c40c7c8ef6c0d698b30a600bb16a2d2584ac1522964ec9111321c434849021f83ec7d08a9091eed119f314610b81632c05749a9300f56ccab9492744a48908b9051e2d61a83485f4bd16f2b8544a5121113,0x1c236c6b8c916a2bd8fb115fabdd74ae351aa0d37a6b41e724c39852824e4788ef15a23c0880d6dad9da6b1d61ac0544a7f4fa9ed3893513e235b5b49676c3d84af55ceb95709e138e3d4668b31261fc3d8176e6bcd2e965,0x2ae5148e917096d2d9fb15602b6541a6d41e6dcbf85d09e0d417823042dc5abb45656c4d88afb5ce9bd309e50b607da6b415c6b4d3ea6b3c2684c193926a46c8a9136dad9d87b0b5ca94da1b1f61abd4ce93309a0c5b9b6b,0x30e55ca59051eedb5b5b67622bad74a854da9ad32a5341e814f49a12d245c7887f6e6d35a1b1f63ac4d87b0d602bd544a7f4e2904ef9ab33a614bc9411fed95a4b0b5e6b9d72a6f4c24e48d9031ea1edbab695c69f50097b,0x4ca95d07a073ea7a4e39711b628595b15602b9d41a5f4827fcf39df2da334648b313224c46b716ced45a6b3f61eb4d3ea053e2794f097f2d627447b6d6d6d5d36a6b402684c1b1f626c2d7aae34f6775b9b3d61ab952ead5,0x4da95d0d9c735a52db8b2b62ac4580af75d6b656ba6b4be9551fa0536e6ac9c91b1eadadaeb4b61ebed73ab955e98507b6769ad0592ad33fe68482b3f63e90cef9352223fc7eb5168abd572a0122edcd89a412063c477b1d,0x5eeb653ea6f4aa94521a2d43a854fa9ef36e645b8b6b69ab5d61ab9566a8d4aa5f422684c19716dad2d36a1b42683cf9b67626b94f899d6bacad92b155eab4d3da5d4a6794efb5168ac3571a6b4c2814bf96d682cfd8fb0b,0x4d68f507a013e67c4ef99d31e634bf97b2da5a48a9132064047f8ef1da3ac7488910e2143986f07602a26c4b6f2d45a1b1f62ac4d79a5d4a67bcf097d1fa26c4c8750e20a40380088af6dbeb7b67a774b28280320600a002,0x34266cbf96b26a4cc8a91322241c798ef1da39c6388a1081e43b0750dc16403c4f70ee156ba614ba95529a3f47a774ce97d2f659c819011fe3f4758e91562744d88b1121dc13819016f95c4ae35c2b55009df2d259443072,0xe41c03745f6a2ced86ae55aeb4561ab755e9ed36a5f4aa93d26a254367c4f79e735a674cd9712da5a4a093523645c8a913212404748e711d305fab1f62ac2d84af55c6a8d35a45426794d79a132a3fc54875626bcd75ae1,0x8cee5dcaac1572a954aa7b4ea9b530a5d4aa94d22a0f4027fcfb9e53c6784ee99b32663cbe96f2d65a4a011520a4107e0f11dc39a67ccb8caff5ccaeb5c2b555baaf54690d1f9f53e67c4ed9792684c88b114224408800f0,0x1eae95a2b43656c3d84ad358eaed53a7d4d697d26a4948a90d19a1f42e84504a05406804ff9692ce52ca294325246c849071e736db7b65692c758aafb5e6bbd71ad7586acd37a654ba9049c93720a3bc75b69676c5d85af5,0x4da9ad2fa5d4a693523a4142684507a054027fcfb9f53e67c4f29e33c277cee9b635c6b4d59a1340654c89822f85e8b89702d85a8b44756c6d5d92b1f63ac5d8ab1361ac2d84af35d6b8d6bad3582ae55ba6148a90ced9aa,0x602bed79ae55c6b856aa7b4e29bd36a1a43284d08a0f40a80cf21e33c2778ee1c73726c4d199f3065c4b796b2d259e40c7d76adcdb3b5d6b2d2d99b2b62abd569ad141c805001fe3ea7ccf01db36e6d4d696d9d704ddbb75,0x3ee7c4f51e091b08ddfbbb772dc595b0f602b9571abb4f49b130a604a894927a4c46686d0ca033e73d5bab49676c758baf35dab5569ac156eabd3525c4a293922a2d786f05aeb5968ac958fb15626c3585b095a2ae5589f5,0x6ccd91a9b5169ad1da0b3f642c11813005f6be17b2f55e8bc96cac3576ae55729e528a4136a634ab0dde6b74676cad93b2563ec4d87ac75829ed35a5fa030c5e7b4b686cf58bb0b612bcd76ae55ae98529c9778adad8ab0d,0x36c6a8d019f338640bd1762e45c0b716c2ce528a01372684cc808ff1fc3f4758c7130228448850ee1d684cab882da5acb5766ac817929b4ba9712924f49a9011220e4067c8f09df3ba76ced1a133a66cbc96a2d039debb71,0x6a6d31a5340674c758c2f55ccb9560abb564abd54a953d677cd513424c1dc148156acd21a234267ccf1692ba572acd53aa3532839001e93ce670c830c5dcb896c2d6562a94f91dd6ccd5d8b311614bb1722e057097127240,0x4ca9652297d2d6454818eb15e1d5a6b4b692d15a1b4167ecf59db235129fd38a694c695cf599f2f6524788ef13a21c39b2560aa6d3ea6f4da95528a43482845019e336a6b4bcaa74f6984f4aa54d697d299e71d22adaba5d,0xde164248470760ac0e81b01201400bfb6ded4da2b3f52e9a508a0335a5b4a181500736e66ccb98f3165bc017dafadbab69692d0d9eb0f4be864cf9379a72fe58c0d7bef75ab9e73c6774bc911966ced53a513ca784ef8c7,0x2063b44587103133661cb7912dd1b435d6b2d5da131f4be7d0ee1692423b07482000941681cf998b2edf5b716e0c3d86ae0432774740e614c1c0004ed90ad896aad456e9c527a2f3c044c4cba56749b037ce52fc40529b0b,0x5129f53424f438800c99661e227403cdf61eae50d14a200cf59dae01fe2200b2839a2b55081140e6c798eb0c5f64484d019628a913025d45e7d4818e66e2784be28d2f445970ab74c27818a9681fa3a1bab2588eb4c38901,0x2d65a08b9051da1ce6aae25c0b4d342454347e0db19d33640e59c47816c7d6b4df96ed5984ab73c2778ee0765f6980bf11213b3de68b252fe404733515ea59c748e73fc3a144b3d602b0cfaab83e8d64b34f90089b92f17a,0x4086dcbe9039f32259f33c63ac717ba894828a4f01da2f7355a6af34fa869009131d227648ab93ba3b07302d6a2b1d3d9671ced75a5ae740a7fcb33646c4784b6ae033ab54db112486b4d5bab86aeb94800ff5a4669a4901,0x48476ce39792ce4c8829031da1d002ce59a315d41a5336d38d722e04d0674b6cb7922bed6a9dc2fe3fda8b43656c558a30d4d43c0393251f8d657ab6f5a53559e17b0e27fa42a433e921cb4ae55a6c7d5bce73bb1ac74309,0x816dc5b6ad64d49784f8985f6b552724144e05270b4967ccf55c2683365ee7bc7b5a44e47f8ef132d75a1aa248677c81871678c5d7296b1eaaed4a22990a59cce9135c07788db143fc40529c791faced2e9660e1345b7363,0x6e4c558a2f229e4e09ab6c6b0d0d95b1c5c2b814a1128f2dbd72a262cc45c808f9132bd13022723e1c5210ff966ce9722d55a4b01352436e6c9586b013bcb0d5c2a21d8978bdcdf108668ff30958e938b3b511ccd2489ad3,0x3464d4784c58d6d89a4af55c8ae92917a1f839c46073806c35842d245c778cd97b2683b66fcb767cc716aab84d67fc89900132bcd522433e859c99a6a4ba684ceae53ea2119dae39a2dd5ba3735c0c7529a4245e768b48fd,0x15601db9b726ced916a2a24d68ccff18725338d952b94a51dda5aed4ba83cd59122023f4554f78debd483b51602bed8fa5e3345fd86a6a49937d8aa892f85bd699f41d2d15299f72fc3fdacab849e66c0aaf256f21db4b3d,0x8d2dadb435c678c393fa6e3ca400750aa9ef1b602af25aa778c90858eadcdab16b2243cc74c476e2cf544a684672fe4297a2d0db5350fe6b29adb932b62e840c106e9be7fdaeab74ba5998a8eb10ead80ab250ef30c39b49,0x42040c7f08569ab653da5f4a6918cd11502ad5972aa24e29ad2e9dd1da3ac3a0193bc6b4bd0e913a1c16a96f2ce3f039c8763e6743ba4c3fe5989ab68570a0c374576dec257096b2f64055d0e700293919a6a6031b5aeb3d,0x40277c7f8e911740643c0d6e4d658e2d95307fcbe9030dd38e6fc658ae9a90816b2ce4c883b485f6bd55b99a1d81c00b8159872dd2119b26ac515d99d202ae8898ed6e8b90ee0e80e73455ca5e63e76919b0d570ad8bdb51,0x5ceadd379b6a031e5b2ab64ea94ced8ee13a1c27db1c5eac5d722524203f874099116d359e2e65705992f0fc5caaed21b3a5aaa88ff1699a2d758a96757289e61b685a6908898e90e6d599eac764ac7c0ab6e2dec266fcb7,0x8aed21a131e62eadd1999c2f0dad9db0d6189592924111723e3cad74da908bccf79871b579a834aa3b1a1afb5cab4c372e33fc5ac49c7b8df1957a8fe1f894c748770e738d9e24f02a5a4ee0ff5aa5f4b791349c41d63b25,0x3b65fcbe97920e2119faa449e21c383694d6979211692cc40c7f87293315df6a5c4a4930bd4f96d0d71792d54ee904f09a11fcdc5a11fe1f82652716b226445b29156aeae0fa8ec678c540ab6e574b895dab91d2dd5b6877,0x63ebed7bad54bc9590fa132241c40c50396f1ada6b2b5e6aed522a24aa8408a914016b9571a4c3244e49a8856b0d0d8b2f5430814998ed108dc5869de2d246d8aae049c7f9b433d4a683e36b651e61ba42b0b1160098baf2,0xf3385b43676bacf586ad35749ed3424d3b85acb34b38aebd4d099a2ae3f67cc915f4b5d291de2761c001c3f62eb8d2793810b34d30a043fcd9551a41108cad85af25769548db734a81cd579df2d2908bd9676d2d20894d1,0x34660c898fc1ee1cc0b81500739668aba4f69b535a4c38e5fcb68fe0f32f5aeb2b5ca9a92199d11494cd11a020f11db3b6561ab5d2697d9231953425e3c2404ff1da336abd2e4e16b8c758bb0b3be5a66fcc31d866873308,0x2b2be3bb5c5769b5352474825f4b49120ef3de74afa4d8950cd99213200a70c83686979211e42d03a0428730072f5a12f55b27d499cd35aeb514124f2cc21a62c655e6938f110163e3f87e2d56d2674459fe0dc5e8898e9,0x40a76cd79ab30a5f4a59011fe3be6fc775a6980fb9f6266444838f71dc27c458848ca985009cf36e684ce8e80ee1ca62c256ead956028349a79039ce163caed3d1b92f25ac0ac8326a3f26999a68ab513596f0e094d21169,0x802d1571ae258e9ad3121d4387fcfb1df334654c296d29a4a08a911220404770ab0e73e5ba3684d89a9299e11fc2283a8174f49b5302523ee7747f86e9671ad85ac249a7d4bf11b1d83a4740870ec1c1a6b1e41e769b9a12,0x506a093e27a4d49853021b41c800f59e73ca784d599d32a650c99922dc5b4b592923a46c8a0e616a27c4e89c1162103b8740e209c0c81602a01a7ccef88efbd8f2bb43484cff98322c4487e8ed0e40525fcb38d6dcd6a285]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (11 * ((x >>> 1) % 32))) % 2048) :: litDecode p q n (x >>> 6)
    else if x % 4 = 1 then ((q >>> (11 * ((x >>> 2) % 64))) % 2048) :: litDecode p q n (x >>> 8)
    else ((x >>> 2) % 2048) :: litDecode p q n (x >>> 13)
def litList (i : Nat) := litDecode (litA.getD (i / 256) 0) (litB.getD (i / 256) 0) 27 (litRead i)
def db (i : Nat) := litList i

/-- Incidence columns and binary digits of the initial clause lengths.
The recovered trace is a search aid. Every antecedent is checked by `W93Rup.run`. -/
def recoveryIndex : Array Nat × Array Nat := Id.run do
  let mut occ := Array.replicate 1295 0
  let mut planes := Array.replicate 5 0
  for i in [:13216] do
    let bit := (1 : Nat) <<< i
    let row := db i
    for lit in row do
      occ := occ.modify lit (fun old => old ||| bit)
    for pos in [:5] do
      if row.length.testBit pos then
        planes := planes.modify pos (fun old => old ||| bit)
  return (occ, planes)

def differenceBits (a b : Nat) := a ^^^ (a &&& b)

structure SearchMask where
  allowed : Nat
  falsified : Nat
  counts : Array Nat

def falsifyLiteral (occ : Array Nat) (state : SearchMask) (lit : Nat) : SearchMask := Id.run do
  if state.falsified.testBit lit then return state
  let mut planes := state.counts
  let mut borrow := occ.getD lit 0
  for pos in [:5] do
    let old := planes.getD pos 0
    planes := planes.set! pos (old ^^^ borrow)
    borrow := differenceBits borrow old
  return ⟨differenceBits state.allowed (occ.getD (opp lit) 0),
    state.falsified ||| ((1 : Nat) <<< lit), planes⟩

def recoverHints (occ : Array Nat) : Nat → SearchMask → List Nat
  | 0, _ => []
  | fuel + 1, state =>
    let candidates := ((List.range (5-1)).foldl
      (fun live pos => differenceBits live (state.counts.getD (pos+1) 0)) state.allowed)
    let conflict := differenceBits candidates (state.counts.getD 0 0)
    if conflict != 0 then [conflict.log2]
    else if candidates = 0 then []
    else
      let j := candidates.log2
      match (db j).find? (fun lit => !state.falsified.testBit lit) with
      | none => []
      | some lit => j :: recoverHints occ fuel (falsifyLiteral occ state (opp lit))

def hints (i : Nat) : List Nat :=
  let matrix := recoveryIndex
  let initial : SearchMask := ⟨((1 : Nat) <<< i) - 1, 0, matrix.2⟩
  let state := (db i).foldl (falsifyLiteral matrix.1) initial
  recoverHints matrix.1 1295 state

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
def slice6708 : PLift (Slice 6708 6732) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6732 : PLift (Slice 6732 6756) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6756 : PLift (Slice 6756 6780) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6780 : PLift (Slice 6780 6804) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6804 : PLift (Slice 6804 6828) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6828 : PLift (Slice 6828 6852) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6852 : PLift (Slice 6852 6876) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6876 : PLift (Slice 6876 6900) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6900 : PLift (Slice 6900 6924) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6924 : PLift (Slice 6924 6948) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6948 : PLift (Slice 6948 6972) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6972 : PLift (Slice 6972 6996) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6996 : PLift (Slice 6996 7020) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7020 : PLift (Slice 7020 7044) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7044 : PLift (Slice 7044 7068) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7068 : PLift (Slice 7068 7092) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7092 : PLift (Slice 7092 7116) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7116 : PLift (Slice 7116 7140) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7140 : PLift (Slice 7140 7164) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7164 : PLift (Slice 7164 7188) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7188 : PLift (Slice 7188 7212) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7212 : PLift (Slice 7212 7236) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7236 : PLift (Slice 7236 7260) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7260 : PLift (Slice 7260 7284) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7284 : PLift (Slice 7284 7308) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7308 : PLift (Slice 7308 7332) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7332 : PLift (Slice 7332 7356) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7356 : PLift (Slice 7356 7380) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7380 : PLift (Slice 7380 7404) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7404 : PLift (Slice 7404 7428) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7428 : PLift (Slice 7428 7452) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7452 : PLift (Slice 7452 7476) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7476 : PLift (Slice 7476 7500) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7500 : PLift (Slice 7500 7524) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7524 : PLift (Slice 7524 7548) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7548 : PLift (Slice 7548 7572) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7572 : PLift (Slice 7572 7596) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7596 : PLift (Slice 7596 7620) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7620 : PLift (Slice 7620 7644) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7644 : PLift (Slice 7644 7668) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7668 : PLift (Slice 7668 7692) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7692 : PLift (Slice 7692 7716) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7716 : PLift (Slice 7716 7740) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7740 : PLift (Slice 7740 7764) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7764 : PLift (Slice 7764 7788) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7788 : PLift (Slice 7788 7812) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7812 : PLift (Slice 7812 7836) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7836 : PLift (Slice 7836 7860) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7860 : PLift (Slice 7860 7884) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7884 : PLift (Slice 7884 7908) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7908 : PLift (Slice 7908 7932) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7932 : PLift (Slice 7932 7956) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7956 : PLift (Slice 7956 7980) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7980 : PLift (Slice 7980 8004) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8004 : PLift (Slice 8004 8028) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8028 : PLift (Slice 8028 8052) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8052 : PLift (Slice 8052 8076) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8076 : PLift (Slice 8076 8100) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8100 : PLift (Slice 8100 8124) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8124 : PLift (Slice 8124 8148) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8148 : PLift (Slice 8148 8172) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8172 : PLift (Slice 8172 8196) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8196 : PLift (Slice 8196 8220) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8220 : PLift (Slice 8220 8244) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8244 : PLift (Slice 8244 8268) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8268 : PLift (Slice 8268 8292) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8292 : PLift (Slice 8292 8316) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8316 : PLift (Slice 8316 8340) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8340 : PLift (Slice 8340 8364) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8364 : PLift (Slice 8364 8388) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8388 : PLift (Slice 8388 8412) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8412 : PLift (Slice 8412 8436) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8436 : PLift (Slice 8436 8460) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8460 : PLift (Slice 8460 8484) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8484 : PLift (Slice 8484 8508) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8508 : PLift (Slice 8508 8532) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8532 : PLift (Slice 8532 8556) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8556 : PLift (Slice 8556 8580) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8580 : PLift (Slice 8580 8604) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8604 : PLift (Slice 8604 8628) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8628 : PLift (Slice 8628 8652) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8652 : PLift (Slice 8652 8676) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8676 : PLift (Slice 8676 8700) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8700 : PLift (Slice 8700 8724) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8724 : PLift (Slice 8724 8748) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8748 : PLift (Slice 8748 8772) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8772 : PLift (Slice 8772 8796) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8796 : PLift (Slice 8796 8820) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8820 : PLift (Slice 8820 8844) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8844 : PLift (Slice 8844 8868) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8868 : PLift (Slice 8868 8892) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8892 : PLift (Slice 8892 8916) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8916 : PLift (Slice 8916 8940) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8940 : PLift (Slice 8940 8964) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8964 : PLift (Slice 8964 8988) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8988 : PLift (Slice 8988 9012) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9012 : PLift (Slice 9012 9036) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9036 : PLift (Slice 9036 9060) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9060 : PLift (Slice 9060 9084) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9084 : PLift (Slice 9084 9108) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9108 : PLift (Slice 9108 9132) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9132 : PLift (Slice 9132 9156) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9156 : PLift (Slice 9156 9180) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9180 : PLift (Slice 9180 9204) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9204 : PLift (Slice 9204 9228) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9228 : PLift (Slice 9228 9252) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9252 : PLift (Slice 9252 9276) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9276 : PLift (Slice 9276 9300) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9300 : PLift (Slice 9300 9324) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9324 : PLift (Slice 9324 9348) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9348 : PLift (Slice 9348 9372) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9372 : PLift (Slice 9372 9396) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9396 : PLift (Slice 9396 9420) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9420 : PLift (Slice 9420 9444) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9444 : PLift (Slice 9444 9468) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9468 : PLift (Slice 9468 9492) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9492 : PLift (Slice 9492 9516) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9516 : PLift (Slice 9516 9540) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9540 : PLift (Slice 9540 9564) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9564 : PLift (Slice 9564 9588) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9588 : PLift (Slice 9588 9612) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9612 : PLift (Slice 9612 9636) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9636 : PLift (Slice 9636 9660) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9660 : PLift (Slice 9660 9684) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9684 : PLift (Slice 9684 9708) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9708 : PLift (Slice 9708 9732) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9732 : PLift (Slice 9732 9756) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9756 : PLift (Slice 9756 9780) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9780 : PLift (Slice 9780 9804) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9804 : PLift (Slice 9804 9828) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9828 : PLift (Slice 9828 9852) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9852 : PLift (Slice 9852 9876) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9876 : PLift (Slice 9876 9900) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9900 : PLift (Slice 9900 9924) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9924 : PLift (Slice 9924 9948) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9948 : PLift (Slice 9948 9972) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9972 : PLift (Slice 9972 9996) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9996 : PLift (Slice 9996 10020) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10020 : PLift (Slice 10020 10044) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10044 : PLift (Slice 10044 10068) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10068 : PLift (Slice 10068 10092) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10092 : PLift (Slice 10092 10116) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10116 : PLift (Slice 10116 10140) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10140 : PLift (Slice 10140 10164) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10164 : PLift (Slice 10164 10188) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10188 : PLift (Slice 10188 10212) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10212 : PLift (Slice 10212 10236) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10236 : PLift (Slice 10236 10260) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10260 : PLift (Slice 10260 10284) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10284 : PLift (Slice 10284 10308) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10308 : PLift (Slice 10308 10332) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10332 : PLift (Slice 10332 10356) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10356 : PLift (Slice 10356 10380) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10380 : PLift (Slice 10380 10404) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10404 : PLift (Slice 10404 10428) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10428 : PLift (Slice 10428 10452) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10452 : PLift (Slice 10452 10476) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10476 : PLift (Slice 10476 10500) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10500 : PLift (Slice 10500 10524) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10524 : PLift (Slice 10524 10548) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10548 : PLift (Slice 10548 10572) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10572 : PLift (Slice 10572 10596) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10596 : PLift (Slice 10596 10620) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10620 : PLift (Slice 10620 10644) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10644 : PLift (Slice 10644 10668) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10668 : PLift (Slice 10668 10692) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10692 : PLift (Slice 10692 10716) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10716 : PLift (Slice 10716 10740) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10740 : PLift (Slice 10740 10764) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10764 : PLift (Slice 10764 10788) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10788 : PLift (Slice 10788 10812) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10812 : PLift (Slice 10812 10836) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10836 : PLift (Slice 10836 10860) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10860 : PLift (Slice 10860 10884) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10884 : PLift (Slice 10884 10908) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10908 : PLift (Slice 10908 10932) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10932 : PLift (Slice 10932 10956) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10956 : PLift (Slice 10956 10980) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10980 : PLift (Slice 10980 11004) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11004 : PLift (Slice 11004 11028) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11028 : PLift (Slice 11028 11052) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11052 : PLift (Slice 11052 11076) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11076 : PLift (Slice 11076 11100) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11100 : PLift (Slice 11100 11124) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11124 : PLift (Slice 11124 11148) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11148 : PLift (Slice 11148 11172) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11172 : PLift (Slice 11172 11196) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11196 : PLift (Slice 11196 11220) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11220 : PLift (Slice 11220 11244) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11244 : PLift (Slice 11244 11268) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11268 : PLift (Slice 11268 11292) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11292 : PLift (Slice 11292 11316) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11316 : PLift (Slice 11316 11340) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11340 : PLift (Slice 11340 11364) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11364 : PLift (Slice 11364 11388) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11388 : PLift (Slice 11388 11412) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11412 : PLift (Slice 11412 11436) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11436 : PLift (Slice 11436 11460) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11460 : PLift (Slice 11460 11484) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11484 : PLift (Slice 11484 11508) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11508 : PLift (Slice 11508 11532) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11532 : PLift (Slice 11532 11556) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11556 : PLift (Slice 11556 11580) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11580 : PLift (Slice 11580 11604) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11604 : PLift (Slice 11604 11628) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11628 : PLift (Slice 11628 11652) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11652 : PLift (Slice 11652 11676) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11676 : PLift (Slice 11676 11700) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11700 : PLift (Slice 11700 11724) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11724 : PLift (Slice 11724 11748) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11748 : PLift (Slice 11748 11772) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11772 : PLift (Slice 11772 11796) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11796 : PLift (Slice 11796 11820) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11820 : PLift (Slice 11820 11844) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11844 : PLift (Slice 11844 11868) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11868 : PLift (Slice 11868 11892) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11892 : PLift (Slice 11892 11916) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11916 : PLift (Slice 11916 11940) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11940 : PLift (Slice 11940 11964) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11964 : PLift (Slice 11964 11988) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11988 : PLift (Slice 11988 12012) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12012 : PLift (Slice 12012 12036) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12036 : PLift (Slice 12036 12060) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12060 : PLift (Slice 12060 12084) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12084 : PLift (Slice 12084 12108) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12108 : PLift (Slice 12108 12132) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12132 : PLift (Slice 12132 12156) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12156 : PLift (Slice 12156 12180) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12180 : PLift (Slice 12180 12204) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12204 : PLift (Slice 12204 12228) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12228 : PLift (Slice 12228 12252) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12252 : PLift (Slice 12252 12276) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12276 : PLift (Slice 12276 12300) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12300 : PLift (Slice 12300 12324) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12324 : PLift (Slice 12324 12348) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12348 : PLift (Slice 12348 12372) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12372 : PLift (Slice 12372 12396) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12396 : PLift (Slice 12396 12420) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12420 : PLift (Slice 12420 12444) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12444 : PLift (Slice 12444 12468) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12468 : PLift (Slice 12468 12492) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12492 : PLift (Slice 12492 12516) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12516 : PLift (Slice 12516 12540) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12540 : PLift (Slice 12540 12564) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12564 : PLift (Slice 12564 12588) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12588 : PLift (Slice 12588 12612) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12612 : PLift (Slice 12612 12636) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12636 : PLift (Slice 12636 12660) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12660 : PLift (Slice 12660 12684) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12684 : PLift (Slice 12684 12708) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12708 : PLift (Slice 12708 12732) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12732 : PLift (Slice 12732 12756) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12756 : PLift (Slice 12756 12780) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12780 : PLift (Slice 12780 12804) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12804 : PLift (Slice 12804 12828) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12828 : PLift (Slice 12828 12852) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12852 : PLift (Slice 12852 12876) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12876 : PLift (Slice 12876 12900) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12900 : PLift (Slice 12900 12924) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12924 : PLift (Slice 12924 12948) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12948 : PLift (Slice 12948 12972) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12972 : PLift (Slice 12972 12996) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12996 : PLift (Slice 12996 13020) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13020 : PLift (Slice 13020 13044) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13044 : PLift (Slice 13044 13068) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13068 : PLift (Slice 13068 13092) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13092 : PLift (Slice 13092 13116) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13116 : PLift (Slice 13116 13140) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13140 : PLift (Slice 13140 13164) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13164 : PLift (Slice 13164 13188) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13188 : PLift (Slice 13188 13212) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13212 : PLift (Slice 13212 13216) := ⟨sliceOfCheck (n := 4) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 6708 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 13215) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice6708.down slice6732.down) (joinSlices slice6756.down slice6780.down)) (joinSlices (joinSlices slice6804.down slice6828.down) (joinSlices slice6852.down slice6876.down))) (joinSlices (joinSlices (joinSlices slice6900.down slice6924.down) (joinSlices slice6948.down slice6972.down)) (joinSlices (joinSlices slice6996.down slice7020.down) (joinSlices slice7044.down slice7068.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice7092.down slice7116.down) (joinSlices slice7140.down slice7164.down)) (joinSlices (joinSlices slice7188.down slice7212.down) (joinSlices slice7236.down slice7260.down))) (joinSlices (joinSlices (joinSlices slice7284.down slice7308.down) (joinSlices slice7332.down slice7356.down)) (joinSlices (joinSlices slice7380.down slice7404.down) (joinSlices slice7428.down slice7452.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice7476.down slice7500.down) (joinSlices slice7524.down slice7548.down)) (joinSlices (joinSlices slice7572.down slice7596.down) (joinSlices slice7620.down slice7644.down))) (joinSlices (joinSlices (joinSlices slice7668.down slice7692.down) (joinSlices slice7716.down slice7740.down)) (joinSlices (joinSlices slice7764.down slice7788.down) (joinSlices slice7812.down slice7836.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice7860.down slice7884.down) (joinSlices slice7908.down slice7932.down)) (joinSlices (joinSlices slice7956.down slice7980.down) (joinSlices slice8004.down slice8028.down))) (joinSlices (joinSlices (joinSlices slice8052.down slice8076.down) (joinSlices slice8100.down slice8124.down)) (joinSlices (joinSlices slice8148.down slice8172.down) (joinSlices slice8196.down slice8220.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice8244.down slice8268.down) (joinSlices slice8292.down slice8316.down)) (joinSlices (joinSlices slice8340.down slice8364.down) (joinSlices slice8388.down slice8412.down))) (joinSlices (joinSlices (joinSlices slice8436.down slice8460.down) (joinSlices slice8484.down slice8508.down)) (joinSlices (joinSlices slice8532.down slice8556.down) (joinSlices slice8580.down slice8604.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice8628.down slice8652.down) (joinSlices slice8676.down slice8700.down)) (joinSlices (joinSlices slice8724.down slice8748.down) (joinSlices slice8772.down slice8796.down))) (joinSlices (joinSlices (joinSlices slice8820.down slice8844.down) (joinSlices slice8868.down slice8892.down)) (joinSlices (joinSlices slice8916.down slice8940.down) (joinSlices slice8964.down slice8988.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice9012.down slice9036.down) (joinSlices slice9060.down slice9084.down)) (joinSlices (joinSlices slice9108.down slice9132.down) (joinSlices slice9156.down slice9180.down))) (joinSlices (joinSlices (joinSlices slice9204.down slice9228.down) (joinSlices slice9252.down slice9276.down)) (joinSlices (joinSlices slice9300.down slice9324.down) (joinSlices slice9348.down slice9372.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice9396.down slice9420.down) (joinSlices slice9444.down slice9468.down)) (joinSlices (joinSlices slice9492.down slice9516.down) (joinSlices slice9540.down slice9564.down))) (joinSlices (joinSlices (joinSlices slice9588.down slice9612.down) (joinSlices slice9636.down slice9660.down)) (joinSlices (joinSlices slice9684.down slice9708.down) (joinSlices slice9732.down slice9756.down))))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice9780.down slice9804.down) (joinSlices slice9828.down slice9852.down)) (joinSlices (joinSlices slice9876.down slice9900.down) (joinSlices slice9924.down slice9948.down))) (joinSlices (joinSlices (joinSlices slice9972.down slice9996.down) (joinSlices slice10020.down slice10044.down)) (joinSlices (joinSlices slice10068.down slice10092.down) (joinSlices slice10116.down slice10140.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice10164.down slice10188.down) (joinSlices slice10212.down slice10236.down)) (joinSlices (joinSlices slice10260.down slice10284.down) (joinSlices slice10308.down slice10332.down))) (joinSlices (joinSlices (joinSlices slice10356.down slice10380.down) (joinSlices slice10404.down slice10428.down)) (joinSlices (joinSlices slice10452.down slice10476.down) (joinSlices slice10500.down slice10524.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice10548.down slice10572.down) (joinSlices slice10596.down slice10620.down)) (joinSlices (joinSlices slice10644.down slice10668.down) (joinSlices slice10692.down slice10716.down))) (joinSlices (joinSlices (joinSlices slice10740.down slice10764.down) (joinSlices slice10788.down slice10812.down)) (joinSlices (joinSlices slice10836.down slice10860.down) (joinSlices slice10884.down slice10908.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice10932.down slice10956.down) (joinSlices slice10980.down slice11004.down)) (joinSlices (joinSlices slice11028.down slice11052.down) (joinSlices slice11076.down slice11100.down))) (joinSlices (joinSlices (joinSlices slice11124.down slice11148.down) (joinSlices slice11172.down slice11196.down)) (joinSlices (joinSlices slice11220.down slice11244.down) (joinSlices slice11268.down slice11292.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice11316.down slice11340.down) (joinSlices slice11364.down slice11388.down)) (joinSlices (joinSlices slice11412.down slice11436.down) (joinSlices slice11460.down slice11484.down))) (joinSlices (joinSlices (joinSlices slice11508.down slice11532.down) (joinSlices slice11556.down slice11580.down)) (joinSlices (joinSlices slice11604.down slice11628.down) (joinSlices slice11652.down slice11676.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice11700.down slice11724.down) (joinSlices slice11748.down slice11772.down)) (joinSlices (joinSlices slice11796.down slice11820.down) (joinSlices slice11844.down slice11868.down))) (joinSlices (joinSlices (joinSlices slice11892.down slice11916.down) (joinSlices slice11940.down slice11964.down)) (joinSlices (joinSlices slice11988.down slice12012.down) (joinSlices slice12036.down slice12060.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice12084.down slice12108.down) (joinSlices slice12132.down slice12156.down)) (joinSlices (joinSlices slice12180.down slice12204.down) (joinSlices slice12228.down slice12252.down))) (joinSlices (joinSlices (joinSlices slice12276.down slice12300.down) (joinSlices slice12324.down slice12348.down)) (joinSlices (joinSlices slice12372.down slice12396.down) (joinSlices slice12420.down slice12444.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice12468.down slice12492.down) (joinSlices slice12516.down slice12540.down)) (joinSlices (joinSlices slice12564.down slice12588.down) (joinSlices slice12612.down slice12636.down))) (joinSlices (joinSlices (joinSlices slice12660.down slice12684.down) (joinSlices slice12708.down slice12732.down)) (joinSlices (joinSlices slice12756.down slice12780.down) (joinSlices slice12804.down slice12828.down)))))))) (joinSlices (joinSlices (joinSlices (joinSlices slice12852.down slice12876.down) (joinSlices slice12900.down slice12924.down)) (joinSlices (joinSlices slice12948.down slice12972.down) (joinSlices slice12996.down slice13020.down))) (joinSlices (joinSlices (joinSlices slice13044.down slice13068.down) (joinSlices slice13092.down slice13116.down)) (joinSlices (joinSlices slice13140.down slice13164.down) (joinSlices slice13188.down slice13212.down))))) i lo (by omega)) 13215 (by decide)
  have he : db 13215 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof
namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,22,23,24,25,27,28,35,36,37,38,39,40,41,43,44,52,53,54,55,56,57,58,59,60,69,70,71,72,74,75,76,86,87,88,89,91,92,103,104,106,120,121,123,124,137,141,154,155,156,157,188,291,292,293,294,295,296,297,298,299,300,301,308,309,310,311,312,313,314,315,316,317,325,326,327,328,329,330,331,332,342,343,344,345,346,347,348,349,350,359,360,361,362,363,364,376,377,378,379,380,381,393,394,395,410,411,412,413,444,445,461,564,565,566,567,568,569,570,571,572,573,574,581,582,583,584,585,586,587,588,589,590,598,599,600,601,602,603,604,605,606,615,616,617,618,619,620,622,623,632,633,634,635,636,637,638,649,650,651,652,666,667,668,669,670,683,684,700,701,702,703,717,718,734,837,838,839,840,841,842,843,844,845,846,854,855,856,857,858,859,860,861,862,863,871,872,873,874,875,876,877,888,889,890,891,892,893,894,895,905,906,907,908,909,922,923,924,925,926,927,939,940,941,956,957,958,959,973,974,975,990,991,1007,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1127,1128,1129,1130,1131,1132,1133,1135,1144,1145,1146,1147,1148,1149,1150,1151,1161,1162,1163,1164,1165,1178,1179,1180,1181,1182,1183,1195,1196,1197,1198,1212,1213,1214,1229,1230,1246,1247,1263,1383,1384,1385,1386,1387,1388,1389,1390,1400,1401,1402,1403,1404,1405,1406,1407,1417,1418,1419,1420,1421,1422,1434,1435,1436,1437,1438,1439,1451,1452,1453,1468,1469,1470,1471,1485,1486,1487,1502,1503,1519,1656,1657,1658,1659,1660,1661,1662,1663,1673,1674,1675,1676,1677,1678,1679,1690,1691,1692,1693,1694,1707,1708,1709,1710,1711,1724,1725,1726,1741,1742,1758,1759,1775,1929,1930,1931,1932,1933,1934,1935,1946,1947,1948,1949,1950,1951,1963,1964,1965,1966,1980,1981,1982,1983,1997,1998,1999,2014,2015,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2223,2236,2237,2238,2239,2253,2254,2255,2270,2271,2287,2475,2476,2477,2478,2479,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2767,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4357,4359,4360,4361,4362,4363,4364,4375,4376,4377,4378,4379,4380,4381,4391,4392,4393,4394,4395,4396,4397,4398,4408,4409,4410,4411,4412,4413,4414,4415,4427,4428,4429,4430,4431,4443,4444,4445,4446,4447,4462,4463,4477,4478,4479,4494,4495,4510,4511,4613,4614,4615,4616,4617,4618,4619,4620,4630,4631,4632,4633,4634,4635,4636,4637,4647,4648,4649,4650,4651,4652,4653,4654,4664,4666,4667,4668,4669,4670,4671,4682,4683,4684,4685,4686,4687,4699,4700,4701,4702,4703,4717,4718,4719,4733,4734,4735,4750,4751,4766,4767,4783,4869,4870,4871,4872,4873,4874,4875,4876,4886,4887,4888,4889,4890,4891,4892,4893,4903,4904,4905,4906,4907,4908,4909,4910,4920,4922,4923,4924,4925,4926,4927,4938,4939,4940,4941,4942,4943,4955,4956,4957,4958,4959,4973,4974,4975,4989,4990,4991,5006,5007,5022,5023,5039,5125,5127,5128,5129,5130,5131,5132,5143,5144,5145,5146,5147,5148,5149,5159,5160,5161,5162,5163,5164,5165,5166,5176,5177,5178,5179,5180,5181,5182,5183,5195,5196,5197,5198,5199,5211,5212,5213,5214,5215,5230,5231,5245,5246,5247,5262,5263,5278,5279]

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

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),false),((6,7,9),true),
  ((6,8,9),true),((3,4,5),false),((10,11,12),true),((7,9,10),true)]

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
def source1280 : PLift (SourceSlice 1280 1344) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1344 : PLift (SourceSlice 1344 1408) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1408 : PLift (SourceSlice 1408 1472) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1472 : PLift (SourceSlice 1472 1536) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1536 : PLift (SourceSlice 1536 1600) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1600 : PLift (SourceSlice 1600 1664) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1664 : PLift (SourceSlice 1664 1728) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1728 : PLift (SourceSlice 1728 1792) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1792 : PLift (SourceSlice 1792 1856) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1856 : PLift (SourceSlice 1856 1920) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1920 : PLift (SourceSlice 1920 1984) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source1984 : PLift (SourceSlice 1984 2048) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2048 : PLift (SourceSlice 2048 2112) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2112 : PLift (SourceSlice 2112 2176) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2176 : PLift (SourceSlice 2176 2240) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2240 : PLift (SourceSlice 2240 2304) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2304 : PLift (SourceSlice 2304 2368) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2368 : PLift (SourceSlice 2368 2432) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2432 : PLift (SourceSlice 2432 2496) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2496 : PLift (SourceSlice 2496 2560) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2560 : PLift (SourceSlice 2560 2624) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2624 : PLift (SourceSlice 2624 2688) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2688 : PLift (SourceSlice 2688 2752) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2752 : PLift (SourceSlice 2752 2816) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2816 : PLift (SourceSlice 2816 2880) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2880 : PLift (SourceSlice 2880 2944) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2944 : PLift (SourceSlice 2944 3008) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3008 : PLift (SourceSlice 3008 3072) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3072 : PLift (SourceSlice 3072 3136) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3136 : PLift (SourceSlice 3136 3200) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3200 : PLift (SourceSlice 3200 3264) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3264 : PLift (SourceSlice 3264 3328) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3328 : PLift (SourceSlice 3328 3392) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3392 : PLift (SourceSlice 3392 3456) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3456 : PLift (SourceSlice 3456 3520) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3520 : PLift (SourceSlice 3520 3584) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3584 : PLift (SourceSlice 3584 3648) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3648 : PLift (SourceSlice 3648 3712) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3712 : PLift (SourceSlice 3712 3776) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3776 : PLift (SourceSlice 3776 3840) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3840 : PLift (SourceSlice 3840 3904) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3904 : PLift (SourceSlice 3904 3968) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source3968 : PLift (SourceSlice 3968 4032) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4032 : PLift (SourceSlice 4032 4096) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4096 : PLift (SourceSlice 4096 4160) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4160 : PLift (SourceSlice 4160 4224) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4224 : PLift (SourceSlice 4224 4288) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4288 : PLift (SourceSlice 4288 4352) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4352 : PLift (SourceSlice 4352 4416) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4416 : PLift (SourceSlice 4416 4480) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4480 : PLift (SourceSlice 4480 4544) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4544 : PLift (SourceSlice 4544 4608) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4608 : PLift (SourceSlice 4608 4672) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4672 : PLift (SourceSlice 4672 4736) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4736 : PLift (SourceSlice 4736 4800) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4800 : PLift (SourceSlice 4800 4864) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4864 : PLift (SourceSlice 4864 4928) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4928 : PLift (SourceSlice 4928 4992) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source4992 : PLift (SourceSlice 4992 5056) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5056 : PLift (SourceSlice 5056 5120) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5120 : PLift (SourceSlice 5120 5184) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5184 : PLift (SourceSlice 5184 5248) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5248 : PLift (SourceSlice 5248 5312) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5312 : PLift (SourceSlice 5312 5376) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5376 : PLift (SourceSlice 5376 5440) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5440 : PLift (SourceSlice 5440 5504) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5504 : PLift (SourceSlice 5504 5568) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5568 : PLift (SourceSlice 5568 5632) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5632 : PLift (SourceSlice 5632 5696) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5696 : PLift (SourceSlice 5696 5760) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5760 : PLift (SourceSlice 5760 5824) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5824 : PLift (SourceSlice 5824 5888) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5888 : PLift (SourceSlice 5888 5952) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source5952 : PLift (SourceSlice 5952 6016) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6016 : PLift (SourceSlice 6016 6080) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6080 : PLift (SourceSlice 6080 6144) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6144 : PLift (SourceSlice 6144 6208) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6208 : PLift (SourceSlice 6208 6272) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6272 : PLift (SourceSlice 6272 6336) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6336 : PLift (SourceSlice 6336 6400) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6400 : PLift (SourceSlice 6400 6464) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6464 : PLift (SourceSlice 6464 6528) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6528 : PLift (SourceSlice 6528 6592) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6592 : PLift (SourceSlice 6592 6656) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6656 : PLift (SourceSlice 6656 6708) := ⟨sourceChecked (n := 52) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source64.down) (sourceJoin source128.down source192.down)) (sourceJoin (sourceJoin source256.down source320.down) (sourceJoin source384.down source448.down))) (sourceJoin (sourceJoin (sourceJoin source512.down source576.down) (sourceJoin source640.down source704.down)) (sourceJoin (sourceJoin source768.down source832.down) (sourceJoin source896.down source960.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source1024.down source1088.down) (sourceJoin source1152.down source1216.down)) (sourceJoin (sourceJoin source1280.down source1344.down) (sourceJoin source1408.down source1472.down))) (sourceJoin (sourceJoin (sourceJoin source1536.down source1600.down) (sourceJoin source1664.down source1728.down)) (sourceJoin (sourceJoin source1792.down source1856.down) (sourceJoin source1920.down source1984.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source2048.down source2112.down) (sourceJoin source2176.down source2240.down)) (sourceJoin (sourceJoin source2304.down source2368.down) (sourceJoin source2432.down source2496.down))) (sourceJoin (sourceJoin (sourceJoin source2560.down source2624.down) (sourceJoin source2688.down source2752.down)) (sourceJoin (sourceJoin source2816.down source2880.down) (sourceJoin source2944.down source3008.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source3072.down source3136.down) (sourceJoin source3200.down source3264.down)) (sourceJoin (sourceJoin source3328.down source3392.down) (sourceJoin source3456.down source3520.down))) (sourceJoin (sourceJoin (sourceJoin source3584.down source3648.down) (sourceJoin source3712.down source3776.down)) (sourceJoin (sourceJoin source3840.down source3904.down) (sourceJoin source3968.down source4032.down)))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source4096.down source4160.down) (sourceJoin source4224.down source4288.down)) (sourceJoin (sourceJoin source4352.down source4416.down) (sourceJoin source4480.down source4544.down))) (sourceJoin (sourceJoin (sourceJoin source4608.down source4672.down) (sourceJoin source4736.down source4800.down)) (sourceJoin (sourceJoin source4864.down source4928.down) (sourceJoin source4992.down source5056.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source5120.down source5184.down) (sourceJoin source5248.down source5312.down)) (sourceJoin (sourceJoin source5376.down source5440.down) (sourceJoin source5504.down source5568.down))) (sourceJoin (sourceJoin (sourceJoin source5632.down source5696.down) (sourceJoin source5760.down source5824.down)) (sourceJoin (sourceJoin source5888.down source5952.down) (sourceJoin source6016.down source6080.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source6144.down source6208.down) (sourceJoin source6272.down source6336.down)) (sourceJoin (sourceJoin source6400.down source6464.down) (sourceJoin source6528.down source6592.down))) source6656.down))) i (Nat.zero_le i) hi)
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

theorem semanticToH1
    (solve : ∀ g : Coloring, Packet g →
      g 6 7 8 = true → g 7 8 9 = false → g 6 7 9 = true → g 6 8 9 = true →
      g 3 4 5 = false → g 10 11 12 = true → g 7 9 10 = true → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch
  obtain ⟨h678, h789, h679, h689, h345⟩ := hbase
  obtain ⟨h101112, h7910⟩ := hbranch
  rcases solve g hp h678 h789 h679 h689 h345 h101112 h7910 with h | h | h | h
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1 := by
  apply W93Bridge.semanticToH1
  intro h hp h0 h1 h2 h3 h4 h5 h6
  apply W93Geom.finiteOutcome h hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
