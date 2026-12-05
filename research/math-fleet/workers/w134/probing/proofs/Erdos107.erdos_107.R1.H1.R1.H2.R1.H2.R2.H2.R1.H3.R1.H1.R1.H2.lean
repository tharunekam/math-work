import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Credit: @tharunekam. Finite H2 of @paulogeyer's reduction (upstream PR 168678).
   The abstract 17-point theorem is due to Szekeres and Peters (2006). This is a kernel
   certificate for the specified 16-point step. The geometric clause rules are reused
   from the verified W40 work. The incidence search follows the W126 sibling proof. -/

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
def geoInverse : Array Nat := #[0,0x801c06000000140400c020040000000,0x1003c0e000000340c02c0a0240000000,0x19060170581505013048110000000000,0x701b068000000000000,0x23088210801f0781d000000000000000,0x27098000002509000000000000000000,0x2c0ac2a0a42800000000000000000000,0xb8000b40000000000000000000000,0,0xbc000000000000000000000000000,0x30000000000000000000000000000000,0,0,0,0,0,0,0xec3a0e4380dc360d4340cc320c40000000,0x1144410c42104400fc3e0f43c0000000000,0x4b1284912047118000000000000,0x14c521445013c4e1344c000000000000000,0x16859160571585515000000000000000000,0x1805f1785d1705b00000000000000000000,0x188001840000000000000000000000,0x630000000000000000000000000,0x19400190000000000000000000000000000,0x19c66000000000000000000000000000000,0x1a000000000000000000000000000000000,0,0,0,0,0,0,0x731c8711c06f1b86d1b06b1a8690000000000,0x7b1e8791e0771d8751d0000000000000,0x8420c82204801fc7e1f47c000000000000000,0x8c22c8a2248821c8621400000000000000000,0x93248912408f2388d00000000000000000000,0x97258952500000000000000000000000,0x9a264980000000000000000000000000,0x9e2749c26c000000000000000000000000000,0xa12809f000000000000000000000000000000,0xa328800000000000000000000000000000000,0xa400000000000000000000000000000000000,0,0,0,0,0,0,0xae2b4ac2acaa2a4a829ca6294000000000000,0x2e0b72d8b52d0b32c8b12c0af000000000000000,0x304c02fcbe2f4bc2ecba2e400000000000000000,0x324c831cc6314c430cc200000000000000000000,0x338cd330cb3280000000000000000000000,0x348d1340cf0000000000000000000000000,0x35cd6354d434c000000000000000000000000000,0x36cda364d8000000000000000000000000000000,0x378dd37000000000000000000000000000000000,0x380df00000000000000000000000000000000000,0x3840000000000000000000000000000000000000,0,0,0,0,0,0,0x3acea3a4e839ce6394e438ce2000000000000000,0x3c8f13c0ef3b8ed3b000000000000000000,0xf93e0f73d8f53d0f300000000000000000000,0x3f8fd3f0fb3e80000000000000000000000,0x40901400ff0000000000000000000000000,0x1064150440c000000000000000000000000000,0x42107000000000000000000000000000000,0x42400000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0x449114410f4390d4310b42800000000000000000,0x4691946117459154511300000000000000000000,0x47d1e4751c46c0000000000000000000000,0x12448d22485200000000000000000000000000,0x4a52849d26494000000000000000000000000000,0x4b52c4ad2a000000000000000000000000000000,0x4c12f4b800000000000000000000000000000000,0x4c93100000000000000000000000000000000000,0x4cc0000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0x4ed3a4e5384dd364d53400000000000000000000,0x5013f4f93d4f00000000000000000000000,0x14551143509410000000000000000000000000,0x14952147518000000000000000000000000000,0x5354c52d4a000000000000000000000000000000,0x5414f53800000000000000000000000000000000,0x5495100000000000000000000000000000000000,0x54c0000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0x56157559555500000000000000000000000,0x15d5715b569590000000000000000000000000,0x589615815f578000000000000000000000000000,0x5996559163000000000000000000000000000000,0x5a56859c00000000000000000000000000000000,0x5ad6a00000000000000000000000000000000000,0x5b00000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0x5c9715c16f5b96d0000000000000000000000000,0x1765d5745cc000000000000000000000000000,0x1795e177000000000000000000000000000000,0x17b5e800000000000000000000000000000000,0x17c00000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0x605805fd7e5f4000000000000000000000000000,0x6158460d82000000000000000000000000000000,0x6218761800000000000000000000000000000000,0x6298900000000000000000000000000000000000,0x62c0000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0x63d8e6358c000000000000000000000000000000,0x6499164000000000000000000000000000000000,0x6519300000000000000000000000000000000000,0x6540000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0x6619765800000000000000000000000000000000,0x6699900000000000000000000000000000000000,0x66c0000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x6759c00000000000000000000000000000000000,0x6780000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x67c0000000000000000000000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1a7699a5691a3689a1680000000000000,0x6bdae6b5ac6adaa6a5a8000000000000000,0x1b76d9b56d1b36c9b16c000000000000000000,0x6fdbe6f5bc6edba6e5b800000000000000000000,0x715c470dc2705c00000000000000000000000000,0x729c9721c7718000000000000000000000000000,0x735cc72c00000000000000000000000000000000,0x745d073dce000000000000000000000000000000,0,0x7480000000000000000000000000000000000000,0x74c0000000000000000000000000000000000000,0,0,0,0,0,0x1d9761d7759d5750000000000000,0x77dde775dc76dda000000000000000,0x799e5791e3789e178000000000000000000,0x7b1eb7a9e97a1e700000000000000000000,0x1f17c1ef7b9ed0000000000000000000000000,0x7d9f57d1f37c8000000000000000000000000000,0x7edfa7e5f87dc000000000000000000000000000,0x7fdfe7f5fc000000000000000000000000000000,0x80a0180000000000000000000000000000000000,0x8120300000000000000000000000000000000000,0x8140000000000000000000000000000000000000,0,0,0,0,0,0x20b82a0982207818000000000000,0x8461083e0e8360c000000000000000,0x8621785a158521384800000000000000000,0x87a1d8721b86a1900000000000000000000,0x22388a218821f0000000000000000000000000,0x8a22789a25890000000000000000000000000000,0x8b62c8ae2a8a4000000000000000000000000000,0x8c6308be2e000000000000000000000000000000,0x8d2338c800000000000000000000000000000000,0x8da3500000000000000000000000000000000000,0x8dc0000000000000000000000000000000000000,0,0,0,0,0,0x23f8fa3d8f23b8ea398e0000000000000,0x91e469164490e4290640000000000000000,0x24f93a4d9324b92a4992000000000000000000,0x95e569565494e529465000000000000000000000,0x9765c96e5a966580000000000000000000000000,0x98a619825f978000000000000000000000000000,0x9966498c00000000000000000000000000000000,0x9a66899e66000000000000000000000000000000,0,0x9a80000000000000000000000000000000000000,0x9ac0000000000000000000000000000000000000]
def geoRuleMeta0 : Array Nat := #[298027,355438,875632,2010225,4789290,4808780,5051499,5106862,5631153,9246728,9263111,9266249,9282698,9301131,9350317,9528362,9547917,9804970,9827435,9874605,10103982,11203697,13727850,13757483,13806829,14019593,14036013,14278860,14558315,14611598,15152209,18195531,18228429,18490442,18526222,19035279,22667338,22686862,22950027,22999117,23226506,23245005,23506094,23786577,27145228,27245741,27455565,27703438,28014737,31667310,31930542,32454769,36091054,36370606,36665489,40843410,45055123,4772107,4829454,5124367,5890321,9531666,13773074,22684949,76424462,76707086,77193487,78035217,81160464,85304590,85669138,90353941,148026638,148514063,149337361,152483086,152990991,153533713,157463825,161641743,162756885,219904271,220640529,224572690,228817171,238271764,291102990,291436814,291976465,295861519,296434963,305642771,322419989,363248915,371931411,380598549]
def geoRuleMeta1 : Array Nat := #[438759695,439860498,447970583,76354873,76411181,76638510,76936494,77200686,77561137,81132847,81738034,90108209,94302514,99859765,148863283,158006579,166671669,224308530,228782388,246922550,368015670,435386678,510884153,1221732654,1222049070,1222556976,1223637297,1226224943,1226765618,1230978352,1232321842,1240168756,1261944117,1298103601,1302265138,1307557174,1436724530,1442037045,1508604214,1580152121,2367007020,2367094063,2367650098,2372037937,2376006962,2381264179,2398320949,2452027701,2514922802,2519397685,2582590774,2653615411,2666757433,3512660271,3513185585,3517099314,3522115890,3530241333,3588385074,3592877363,3610754358,3727076658,3732389178,5803818294,5874564402,5879593274,6962003258,5468,6483,7507,302546,8532,582066,9555,10579,10607,11636,126355,9301491,12660,5648883,22870,24918,303506,25942,5055926,26966,5073359,5908950,27990,5057999,6729174,77753842,29046,76394992,80835059]
def geoRuleMeta2 : Array Nat := #[30070,77247986,40279,41303,43351,43379,9808343,44375,9301423,9874903,148811251,45399,9351599,10088887,148009458,152760819,46423,9532846,9909711,10941879,149353970,156923378,47479,149092851,157514227,57687,59735,60759,13774263,219573747,61783,14070192,15135191,62807,996755,14087599,14874071,220116466,224589299,63863,220150258,225393139,64887,225115635,76119,77144,78168,18477496,79192,18511311,19330520,80216,19102136,81272,93528,22688216,95576,23000536,362755571,96600,23230927,24082904,97624,1490324,24346040,371654131,109912,112984,27720120,114008,28278200,127320,129368,130392,32226744,144728,146773,162133,179545]
def geoRuleMetaAt (i : Nat) := ((if i < 96 then geoRuleMeta0 else (if i < 192 then geoRuleMeta1 else geoRuleMeta2))).getD (i % 96) 0
def geoRuleLow0 : Array Nat := #[0x8c310621302508a0930a6248290910a22108208220410840901082200800401000,0xf6ffd9ff603d5ff502a00908240088021808001f807d81d5f7501b806cfdb1f10804000f802000600000,0x86a0868286808642864064a064804a8048a0467e463e44a04480428042001fdf0ca00a8004a004800280020000800000,0xa90154802a3095182a8bfd4602a2fb517ea8afd4582a2bb515ea8a1544fea281513da89f5448ea245511fa8905447404400000,0x97e469124190a408862287e20204611885f1804208422080060100100800,0xa6166164064162061e4a148146346145f4412612402202011e10a1081061041020000001,0xd81a832fd008851021f2c2580a792fa604889011f21f4408784f85f0c010002000,0xfffbfdef6f7d9ef5fa1dd86f5ddd76f5bdd6ef5b9d6e01b5d20785fe07f01dd07781bd00f80200078000,0xdcae6e50b7281b93e651f120f8903c45fe21ff10878840041fe20ef106f83ffc1ffc0fee87e74103c05fe010f007f0003c0000,0xc4a584828164656360614445434041252320210704020300,0xc7830c68f122c287020a64e951234084304040c001,0xff797c7dfe2f077e834098c8a43208fc4a22118843c1f028080600,0x8fe3d8861e87e1c875fe7f1e0779dc2047f184431043f088200841c00800,0xbfef810fa013fe7f4f01e13bc77cee1dd380704df1bc0c21041f82103e07400001,0xad1567eb4159dacf566eb39582ac055f6afd57cab0d58aabf560aaed57aab824011f0878004000,0x88e2188a0580e01799e4789e0719c4709c018c4408c24084200140300400,0xfaffd74c005c22e016f87c23c01df0efc7783bd1d10e8c74039e11087843ba1820c005f82f8000,0xa829e9fe809f67e9f2609765e8861d86c61178410fc21088200781c00800,0xb80f11e03a33c4780e21c237e700d09a233e680c19813045fcc017d2fc08801000,0xdfeeffb7bbbdedee6f0777fbbdd2068033fd9fcceee76f3839bfcce998088024011f0878438000,0xa98283e990263e988261e900a4008ffa3fc807a0028001ffe7f81fde7f01fbe18f861c087c21d0770000,0x9a014d00267c533e099e14cf02674533a099cf4ce0a6701337e99b14cd8266bd334299a04ccfa66453320998f0880844000000,0xe0b7ed7f43cff3d705836057f5f9635855f5815e511425013e4912000800,0xc0908df2be37c2f89001e33c2788ef9e038a70ce09bf0cc1181302404001802000,0xcfd677f3c19decee66e733f99dccde66703b7dabdfdef6f797a0bce5e6af0177cbbd0900440000,0xf2797c7e1e37138bc2e1f010a652290c4a23108180e04028080600,0xed1f685908a845322190cc86623221908c48622310110880c40420110004040240030010004000,0x87b43b29d27f25f25c25d25b23c23d23a23b22021e21c0df0bf09f07f05f05b03e03a000,0xd05a0332662cbf982614a2905202304448851021f2404401802204004408001000,0xff7bdfef779fff7f7ddc376fdbff6f0dbc16e886411104421107c241088420308041ff0104021007c000,0xb9bf5cdfee6c97365b9b0dcd7ae6bf7344b9a2dcd06e67e622322219088c804240032000880003c461e000f00877fc3bc00000,0x805001ff28348490d20241440879001fe3c8788f01de0c40881001e03e01001000,0xf1ff873c35de0eee19f48fc43d130097844021e02f010407c03f01e00e803c01c00e8068036000,0xa0e8098a639825e8922288e2187860108431002208c200841e07c0400800,0xf813e00f79fde5f78fdc6f71fdc4f70e223880dfe77f8de047715dc37011bc76e95ba310880200008000,0xcbff17fa1ff43ff87bc97f91ff23ff47bc888110021fe43c087790e1a1c1437e0ff810001fe03bc070c0de8000,0x97e4290e409063f89222880e3308c328c83188631785f108430f83f00800,0x807e01c800dfff7f8dfdf7f0dfc17efc641100c4010ff421d08041fd07801df0774041008401d0000001,0xbff7f2fec6188308e1042183effdfebe37c2f7deea4044080d001e33be6fc0e000,0xde06f04cc6463222910c882263122890c446221031810c082025011008c04201f0028008006000,0x9023e8fe3d88a238861f874601845f17042100410fc230841f0080300001,0xfee98f8c7e43e210108483c41f20e08fc43e21c10d88003fc1ff0fe07f43f603e0100078038000,0x888621f887465f1188441110843f10f424108fc24008f423c088405f00fc03d008401f007401c0008000,0xccef66717334b999e22118990c484624211102088144406220102118088c040802030100008040086002300020000c00000001,0xa45a27a25a238458258068056456256236056035e65e45e55e34003e03c73c32041e4000,0xbefdf06f7f7bdbddde86f3f79dbce5e0af015dfadfd6f6b7759faced66eafb57baafd576ab6000,0xf12788bc41e1ef02f80bc01dfeef2f78c884242112088844021e011008c04001e00f8010004000,0x8f8a3e38f823e18f7a3df88061e1877a1c287021be18004000f883e30f803de0f701e207781c206f8000,0xde00eef8777bfbbc1dddfeeef773c3b9c1dcdfee687733fb7e1dbefedf776f7fb7bddbbe8888440021de20ef18777c00000001,0x80120027ff9e427889e207809e007789de07779c427009c006f89be06f79bc46f09bc008880220008000,0xff87fe2ff83fdeff7222087fe2007f85fe27f81fde7f71e207801de2777dde07779ddc7705dbf0800000,0xddf06ef7b7785bbc0dddeeeefb7745bba0221111080484422021100087f8084402220101808100404020000ff0008800040000,0x886e20087f61fe87ee1fc87861df877462010083fe0ff020007f81fc07841e207801de076c1dc0080000,0x90023fd88061ff88021e1878a1df87821dd877840110083ff10001ff08001e107881df07801dd0778000,0xfef17f78ffbc1fde1feef7f77fc001e001ef1077803bbc5dde3eef077787bbbddddcedf1f6f87b7bddbdcede076ef840020000,0x8080a0200807f6002080001fffc7ff81ffde7ff702420088802203088002201087f80420008800221008080200008040020000000001,0x8840110805210124203484009080520ffa220344402880050ffea1fe243fc687f850fefa1fdd08400088000ff101fe003fc207f78010000000,0xd81a82804c094120230440600b01502804c0901101001c0300500800c010010000,0x8f023a086020007f01fa07701da07601d607501c006f01ba06e01b4018005c00f003a007801a00600000,0x84010701fe03fa07b00ef01dd0220043808000fe01fa03b007000de01ba034006700cd01980328008000e00000,0xde206f0837801bbc0d240691034481a220d00067a033c819e20ce106700337819a80cd2066883340199c002400110004400000,0x8168203808080201c08068048201200047c01168043800968023800870021a002080080001f0005c00168003800080001c0006800000,0x911024240908023fe088902220087f821dc0871021c0086f80a4402080044401090042000ff803dc007f801dc006f800240008000000,0xccf2066788333c0199de0cce306670833380199a60ccd2066688333401999e0ccce0666683330c199820ccc00665f8332f81997a0121300009800044000000,0x8982220820206081020208001e007781c607101c207001a606881a0067819a0198026008800400080000,0x90023e088021e08001fe07e81e007781dc07681d806f01ba06e01b6068019e0668198008802000780000,0xcd419a0245048808d411a0226044a08901110144022801140220036006a00d0013002500480088008800100000,0xbde05ee02f6c17940bbe05de02eec16000aff057f02bbc15dc0aec056f02b7015b60aca055f02af01576010e00078003800000,0xa44084608440826082406460644062606240606060406000444042403e402240204020001de01bc00240006000400000,0xaa028a0a2028609a02660988240032008a022008601a006601880460108040009001e002000600080000,0x8e68202207e801f9e07e681f7802088080001f7806000178005de0170005be00f8003de00f0003be00e80039e00e68017e0008800000,0xdc0006df8836fc01b7dc0dbe106df0036f7c1b7bc0dbdd06de6836f301b7800dbbe06dde8108c8024640121000890803fc001fdc0021000090800004000000,0xe60396088021e08001fe07801de07701da07001be06f01ba06e019c0668196060017e05e817800080000,0xc8c11a02330448088c10b0214042608440a201340266049009181130208040c019802400460050009801100000,0xbff05f882fc017de0bee05f682f8017be0bde05ee82f70179c0bcc05e582efc177a0bbc011000480021e001000078000400000,0xf783c00ef82620908240088021e080820007f81e207801de07681b806580620108040008001e00080000,0x844108020f028204c40980120023e0444088010f0204040408000ff01fc03f40180020003e0040007800100000,0xefd077703bb41dd60e1e0707038341bfc0dfd06f6834bc1a3c0ced0675833681992012f008f00434005e001e00070003400000,0xfef07f703fb41e400f10078783c001dfe032001100083c0262012000880043c020000ff0018800840040001000078000400000,0xd0419802410462087c0a081310260048008f81110220043c02080310060008000f80110020003c001000100000,0xd9f006cf783677c1b3bc0d9d006ce78367381b3800d9bf06cdf0366f01b3560d99a0178000bbbc05c2202e00016f780b77803c0001def00eef003778000000,0xb3810001f003de077c0ef01d0039e07380e081c0037e06f80de00ef01be037806780ce018002fc05f00ae00000,0xeff077803bbc1dda0e3107080377c19da0cdc0665804c40244012100900043c006200220010800800020000f00010000400000,0x8108204008080201e08008200007ff81fe407f881fe007f781fda078801e1e078001dfe01900041e008780200007f800400007800000,0x9000118002200043de087780980012ef023bc00c00017780200003e2007c000f7801de00200003c00077800df001bc003400067800ce000000,0x8200042000400003fe003fde03dde03dc003dbe03dbc022000200001fe001fde01dde01dbe01dbc01c0001be001bde01bc001bbe01bbc01b9a000000,0xa2828809a8268093024a092022a08a00cc02b00aa022808801b006a01a004c0128048011002200080000,0xff83fc0f883e00f783dc090022008781fe07f01e007781dc07081c006f81bc06e81b8010002000780000,0xed1076803b3c1d9c0ecd0700037c01bde0de006ef81088062202110100808000222010200808040001de001100010000400000,0x8bc117021d02a0050009f8130025e04b808f011d0220043c087010d007e00bc017001e003a003c007000d00000,0x88801107821200421e083fc107f0200f03ffe07ff80ff68110f0201e03ff807f680320004400084001078010f001fc0008000080000f000000,0x80000f8001ef003dde077bc0ef001ddf03bbc04000078000ef001dde0380006f780ddf01bbc03400067800cef019c00337c066f00ccd000000,0x9bbf04ddf026ef4135de09adf04d6f026b381359a09abf04d5f026af41356009aaf04d57026ab41355809aab04cf78267781339c099cd04cdf0266f4000000,0x84781086814400265e0490009180122f0243e0487808978111e0221a0110001178021f0043c004bc008f0010d0005e0007800070000d000000,0x83fc0990812210242204840088801100021fe04084080881010020020400007ff80fee00642008840108001210022000400007f80010000000,0xddd106ee803773c1bb9c0d211068808344001a0000cfef06780033bbc19dbc0ce11067000337bc19bbc0cd0006677833378044220121100108800400000000]
def geoRuleLow1 : Array Nat := #[0xccc19183220466088c11102130424084409981230244044c0890111020000cc011802200260048008800100000,0xf7783c000ef803bde0ef003bbe0eef02000078001de0077781c0006f781bc006ef81bbc0680019e00677819c0066f819bc0666800000,0xc4440180880300100600000bfffc17f8802ff0005fdfe0bfbc017f7782feee0442200844401008801ffff03fddc07b77408888010110004220004440000880000100000000,0x3600001a80000a8000052000028000013800009800004600002200000d000006400003000001700000b0000054000024000011000000026aaa7f33553f999a9fcccccfe66663f15553f,0xdc06d83680e6063031014c0a4051021810808204001980c806202f00f803c01c00300100040000,0x910242090022a08a0226088821c08680a2020006201800460108040007001a0028008001800400080000,0x80820007f00e403100c202900a20280084020808001f8064018805c00f803c007001a006000400080000,0xaf82a00a7829c0a0027e09f027a096023608500e003000be028009e027008001f807c01e805800600000,0xd9f06cf036741b380c7c063c031dc0c200510027f81040080003ff01f780fb8062002ee017000b7c05bc00dd00660004000000,0x90011f823e047a08b010d817002c0057c0a8013f027a04b007f00fc00e0017c020003f007c00f4016001c00000,0xfee83d7a06d781b5a06d600c42029080a2002108082202080080001ff806200178805e00177801ba0066800420008800200000800000,0xfef0319814cc0a44043302110104406440311018180c08060200df006f000cc004600220009800480022000300010000400000,0xa91028660a11828440a09828240a088264409888260609810260208f7821de086f00c660208800660011800440001800040000800000,0xbae005d6802eb3c1759c0bacd05d5e02e630171780b89005c4782e2381711a0b88c05bb4014400082000400001ff780c40005e0002ef001777800400000000,0x8b80116f820cd0402208004100001ff103fe007f840ff001fdf03fbc07f3403088050000822010000180002e1005c000b7c000880001000000,0x807c10070200003ffe07ff80ef601ddb02660048c0090f8113001bfc037b0068f80cff019fc033f40676003300043e0047c00870001f000000,0xdabe064ef0326c8193620c9b0064d78326b80a444042220209101044406444030220180900c044004440012200088800088000240001100001000004000000,0x88002088081982026080902022080000c88021980844019980628018980624007800088001a000660012000280009800240008800000,0x8666086460864402a66028660284402666026460264402626026240262202444024060240402402021de01fde01fbe01fbc00a660004400002000000,0xe6f0039bbe0e6ef0399de0e66803999e0e6670397780e55e0395580e55583799c0dd7783759c0dd5e0373de0dce783739c0dce683737801000002000007778000000,0x80088200020800001ffe207ff801ffde07f8001fdde07f7081fdc007f6f80a4220210880820001908806022018008060000010880022200080000022000008000000,0x8f80023dde08f00023bde08eef82222208780021dde08700021bde086f0821bc0086ef821a00086778219be0866f02199a0288880822202000000222000088000000,0xa979d054bc502a5e24152f020a9780054bbf82a5df8152efa0a977c054bbc82a5de008622203211100188880084440040220020010010000004444001e22000f0100078000004440000000,0x9a0266099024a0920242088820208001fe07a81e807981e407881e007281c807181c206e804200880000,0xf783dc0f603b60e5026008f820007f81fc07e81d8065818005f817c05e0060010003e008001e00700000,0x83c0680065e0620061e061c03f8021e021c021a01f801da01d800800060005e0040003e003c0020001e001c001a00000,0x9dd04e6026f4137809b104d8026bc135c09ad04d6026841340099f04cf02674133809990110804840220002100088004000000,0x83c1010201040007f807f00ee01da037806e80ce008400c801880220042008000900110020003c001000100000,0x80882020080102002080001ffe07f701fba076701d9a076101d820180003dc0080001dc006f801bc0009000220008000040000800000,0xa1e0840081e07fe07fc061e05e005de05dc03b8021e01fe01de01dc01da01b8019c019a0198019600400020001e00000,0xeef03ba00ee783b9c0e5e037780dd603756088001e0006e70199c05e7017780580015e00577815a005678159c0566815780080000000,0x862208400066220622206202062000220001fbe01e0001de001dde01dbe01dbc01d9a006220042200400002220020200200001e2001e0001de000000,0x89ef044f002277c113bc089d0044e78227381139a089bc0444d81f3380f39c079cd03cde01df380ef780779003bc781de380ef1a0778c03bc581dde0000000,0xfdf07ef03f741f98061001ff80fb805fe02ee017000b7c05bc01ff007f803b801be00de006e80330017a00bc005d8004000000,0xa100283e0a080281e0a070263e098702600097f825fc08f6021d8086e021b6017f0023e00878021c007f801fc007e801d8000f800000,0xf5f783d79e0f5e703d79a0f5de00a400021000081de01900006000017f8005fde007f7801bde006ef801bbc006e7801b9c006e6801b7800100000200000778000000,0xa1982688099a0266609920264609910246609110242809098242408800200007f801fde0109000660011800440009800240008800000,0xfdde07ee803f73c1fb9c051000208001000007fde03100017f780bc0005de002eef00777803738019de00cdf0066f00333c0199c00ccd0065e000400000000,0x8800021fde087f0821fc0087ef821e0008777821dbe0876f021d9a0298880862202100002000001888004220010000022200080800200000788001e0000778000000,0xbb99b05dccd0110888066444004222001911000c488006224003111001111000844400404400201200100880048880022220010110008000003c44001e0000022200008880000440000000,0xa80a60a408a08808608206206004404204002a02802602402202000a0080060040020000,0x83c107020003fe07f80fe81f003de07b80f601db01d8037006d80cd0198032c0180020003e0040007800e00000,0x85e0202208008200007f881fe007f781fc207f001fbe07ef01f9a07de01d7a075681d58016f8039a006f0019a005e801780008800000,0xf23079103c841e200554022180d50068603320121808900446022200a1804400086003300190008c0044002100080000400000,0x98f8261c0980025fe097f023d80876021b8086d80c600218005fc00f60023e00878021c007f801fc007e801d8001800040000f800000,0xc8881811030120602204044080000f0001de003844070080e0001be2037c006f780dde00444004880088800220002400044000100001000000,0xccdf0666f033334182220c00005f8882fc0017dde0be0005ef002f77c179be0bccd05dde82b334158000abef055f002af7c157bc0abcd00888800444000000,0xeeed0776e83bb701c4400e10f0707f837fb41be400df1006f87837c001bdfe0defe06f768378001bbfe0ddfe06ef680d0c400440000ff0001000003c000000,0x8198204608110202608090202208000088801a2006660122004680119804480111804440099802460091002280089802240009800000,0xf0210780883c0401e0040f00107800010cc8066640323201910808cc8044420213201091008484004420012100088800440000420001000001000004000000,0x8708821c00086f8021bde086f0021bbc02911008444020888062220180880202200800001e0000778000444000910002220001100002400008800004000008000000,0xc88411990223204442084c81091021210266404884089081110020420404008000033200442004840088801100004200040000100001000000,0xc9ad0064d678326b381935980c9abb064d558326aa81933980c99bc064cdd83266b81933580c99ab064cd0032667c19333c0c999d064cce010444006022000111000008800000400000000,0x8000f881ef0244044808881020202040007880ef01c2037c06f00330046008800980120022000c001000100000,0xe020700838001bfe0df206f8837c01bdc04320190808c804440221010880840024201020080804000042001100080000400000,0x9910246609110242809098242408800200007f801fde0119804440109002240088802000019800460011000260009000220001000000,0x91082020080001ffe078801dfe077881de0077781c20070001bfe06f801bde06f701bba0110802420088000420008800200000800000,0xcff006780033b7819c220ce01067000337c419be00cdef066ef0333c4199e00ccef0666f00cc88046440221100991004488022240111100088800400000000,0x8910222202aa808aa0222006aa01a280688019a80668019980488011a0046601128044801118024800918022a0088800220000800000,0xd0c81999033210486408c8411190222204442050c8090800432004420084401080012100220004080080801000004200044000800001000000,0x800001e0000777781bdde05ef7817bbc05e7781799e05e6701600005780015dde05700015be0056f7815bc0056ef815bbc056778159bc0566801599e056670000000,0x999824660911022660891022240222006660122004660111002660091002280089802240019800460011000260009000220001000000,0xf6eef83dbbbc0f6e7783db9be0f6e6f03db9a00f6e6783db99c07fe6f01fd79c07f5de008600001900000060000010000003e00000f780003dde0008000001dde0007000001be00006f780000000,0x86ef021bb802910008440020878064400188780601e0091000221e0081000201e007ff001e1e0077f001dde007770004400009000021e00010000020000078000000,0x9178243c08a00225e088f8223c08870088001978048001178043c00978023c00880021e00870005e000f8003c00078001c0006800000,0x81008820400208100002022220808000201e220807808201e00021888806622201908880062220010888004022001000800400000088880020220008000001e220007808001e0000008880000000,0x87780021ddde087700021dbe00876f7821c000086f80021bdde086f00021bbe0086ef7821bbc0086eef821bbbc086e80021b9de086e6f821b9bc086e68021b99e086e67008200000080000000000,0x28040002603000240300006020000402000020200000010000000f79bd3ff59bd3ff57bd3ff39bd3ff37bd3ff379d3ff379b1ff35bd3ff359d3ff359b1ff19bd3ff17bd3ff179d3ff179b3ff179b1ff15bd3f,0x90081200c230204603054080a80c14020280304c080980c1202024030140401808020100202000020000233f2a67e548fca19f9023f2045e3,0x4806030080501006020080400808000080000d13cb2279634f2a89e54d3ca99f9524f2a47e548bca2279044f1869e30cfc819f8c24f2049e3,0x9180644018a0062601890062201220006800198004800117fc440010ffc2800097fc24000880021ff0200005ff010000200007fc0000,0x2e0302c0402a0402a0302804028030260402603024040240300e0200a0200001000008abe5689e548be5489e546be5469e5467e528be5289e526be5,0x8100a02028000888001a00066011200046011100444000a0002601090042400088042200020000601010040400008040200000040000,0x8c081180c15018280404c080980c12020240301c040000400006abe5d13cb2af9644f2c6be58d3caaaf9545f2a89e54d7ca9a79533f2a4be5,0x1abf9744f2cafe58dfcb1a79557f2a6fe54d3ca93f9524f2a47e548bca3378c56f18abe3113c81b78c35f1869e30cfc819f8c24f1847e4,0xd807a80b401e8029807280a401c8028c071809601aa025006a009301a602480690087008a010c0210041008000,0xc0100a01006010040100201000008afe4689e4489e4469e428fe4269e424fe424de424be4249e4247e4245e40cfe30ade20abe308be3089e306de2,0x8bc071700d6101ac00354806a880d5001a8203500069900d3101a60034bc069700d2d01a4403484069000d1f01a3c03474068e00c030000000,0x88000a180131002600048c009100121002400044400880010e00086000c4001800023000440008400100001100020000380001000010000000,0x2ae0428e042700426e0426c0426a042500424e0424c0424a0424804246040160100e0100c0100a0100601004010020100000af3e4acfe48f3e48afe4,0xbfc011180222004200083c010180200003fe007bc00f68012300244004400080000ff001de00380006f800de001ba0008800080000f0000000,0x88880002100008268805922016466050a201026803099810248030918102440300a0080240200880800001000000f32c53c4314cf2c52bd314af2c52b3b148f4c5,0x400000a2a796689e59a1f964a9e5922796487e591a796467e59197942a9e40a2790287e409a790267e3099790249e4091f8c245e4090f8c029e2009f88023e2,0xa280688029a80668029980a66019280648029180a46019100a44018a80628028980a26018900a24018880a2201028000600008000000,0x9381024e0309300c24a0409280c2480409200c2460409180c2440409100c02c02000004000009aa796689e59a1f964a9e5922796487e591a796467e59197942cbe3,0x89200a2280288900a2220288200a2020288000806800012000046000110000280100a000024010088040080100200000600001004004000008040020000000400000,0x9a00c2660409980c2500409381024e0309300c24a0409280c2480409200c2460409180c2440409100c02c0200a00802402008808000010000026ade59a3796687e5,0xcbff20023ffc6008bff0ffe10041ff500098012ffa3ff440087fd0001fff10001ffc30005ff07fe08000ff8000,0x910806400018f08063c0018ef8063ba01880806200018788061e0018778061c2018700061be0186f0061ba018688061a00186780619c018668061980100080000000,0x9401024e0409380c24c0309281024a0309200c2460309100c0320200b00802a0200a0080240200880800001000002acde5a43f968cfe5a337968cbe5a2b7968abe5,0xd801a8034004a0090011ffe2ffc3ff5400a0013ffa5ff48008ffd1000a0010001ffc2ff840007fe08000ff8000,0x8700061a00186780619c018668061800185f80617c0185e8061780185800615e0185700615a018560061560185000613e0184f00613a0184e0061360184d00400000,0xe88039e00e70039a0088802020080001e20070801c0006f801bc0068801a000678019c006080180005f8017c005e0002200008000000,0x91a0124660400d00402c0100a8040280100900402201000003131e4b44792cf1e4acc792b11e4ac3f92af1e4abbf92ad1e4ab3792911e4a43f928f1e4a33f928cde4,0xca00aa00a800a6008a0088006a006800640062004a0048004600440042002a0026002400220020001e00040002000000,0x9180122002360046a0088c00a2001360022c00448002b000460008a00110001b000350004c0008c000b0001500026000480003000020000000]
def geoRuleLow2 : Array Nat := #[0x92d0124b20492b8124ac049250124920492381248c049228124880400d8040340100c80402c0100a8040280100900402201000002f31e4bc4792f0fe4b3c792b33e4,0xa080262009080240008f802220088002020080001fc007e801e20077001da00708008200188004200100003e00088002000008000000,0x8d0c0a12201023301804802008c04010808000008000005ea98abc431578762acf0c556a58aaccb1558962ab0ec555e98aabcb1557862aaccc552a58aa3cb1545962a8aac5,0x4200008245402c6a8058d100b1a18142650184aa0309500812280c2440204860408d40611a0102330204660308c80801280802301004202000002000002453f2c687e5,0x1229f96355f2c68be58d0fcb1a1794265f184abe40957c612a78c253f204a7e30917c8122f8c243f20485e408d7c811af8c234f18467e408cfc611978c231f20049e2,0x950052380e4601c8c02914052200e44014860390c051b80e370146c038d8051a80a3401c68028cc051900e320104a010900211804210080000,0x88000309980611300c22401840c030810060f300c1e40183c4030780060ef0080660000cbfe011000013000024000047fe0087fc003000005ff000800000ffc000ff800000,0x8d00811a00c2330184640300a00401280802401004602008404000004000004f0de5961bcb2bb796566f2cacbe5921bcb23b796466f2c8cbe59193cb22b796455f2c8a9e5,0x88031002100c2008000f805f00260148029001100a20040028000f009e00380270003008401080008041000000,0x84400308780610e00c21a0184000307f8060fe00c1fa0183c0030778060ee00c1da0183b0030758040400000600000bc000177fc01000001e00003800006ffc00cff800000,0x83c0100001ff003e0007bc00f700120002200043c0080000ff001e0003bc0077000ed001c00037c006f000dd001b80008000080000f0000000,0x8dc0811b80c23602046c0308d40611a0102330180520200a0040128080240100460200840400000400000512fe59e5fcb3c3f96786f2cd2fe59a1fcb33bf96597f2cb0fe5,0x840100060003e017c00f005e003a017400e005c00220040028000f009c0138006804d0018012c0008000008000,0x83840507000a0de0100880000d00201a000033008048010090000118040230000440100880000a000013000024000010020020000030080060000080200080400100000000,0x9080240008f8022400880021e00870021a002900084002080080001900062001100042000f8002400088002000078001c00010000000,0x880010f802100041e004c00097801200023e0047800880010f00200003fc007f000fd00060000bc00100001f0003c0004000078000e0000000,0x8e80811d00c2390184700408e00611b81023701846c0308d4060150080290100500200940401200802301004202000002000002898f2d12fe59e5fcb3c3f96786f2cd31e5,0xb802c00a806a00a006800980660090022018800e013800c002804a002004800180460010002010800000,0xf801effefffde00bbff7002dffda00b3fefffdeffbbff6ffe8000fff9e003bfe7000dff9a0030005ffcaff8000,0x83c00507780a0ee0141c002837c0506800a0cf01419a0283000505f80a0be01417a0282c00505780a0ad0141580282ac050550080210000200100400000080400000800000,0xe6802420088002000078801e00077801dc0070801c0006f801a200680019e00670019a00600017e005f0017a005e0017600080000000,0xa98028600a1002460091002420089802240088800a600218008400198006400118004400108004000098002400088000600010000000,0x8e1c091bc81002b0080540100a40201400402500804801008c02010804000005173e4a2a7c9454792899f25131e4a25fc93dcf927a9f24f51e49e5fc93c4f92787f24f0de4,0x8040100001fe003e4007c400f8001e2003c2007800099001220022400408008080100001e4003c40078000e2001c0003780066000310000000,0x880010f8021e0041a0080000ff801fd0026000480008f8011e00200003fc007f000f0001de003b400180002f000400007c000f000100000000,0xd14c4a1b288c3551186a8230d14481a1890342120068220000420000834530286c8030d50061a1810342020068020000020000028ba62d154c5a2a58b44d31689862cf74c5,0xe18061b30103650206ca030d90061ab0103560186aa040d54061aa00c3530206a6030d18081a2810345018688030d0c081a10100350100680200c8040000040000068a9e5,0xd10061a181034202006e0200d40401a0080330100640200c404000004000006f0be5d617cbab2f97564f2e90be5d1d7cba32f97464f2e8c7e5d157cba2a797452f2870be4,0xc4400588780b10e0100a4010108020208040410000440100840201000402000003e000048020088040110000200100400000780000e0000040100040200080000000800000,0xd0401988033000482008c401108014100262004c0009080120002220044000878004100062000c000108002000022000400007800010000000,0xd58081ab00c3550206aa030d50061a9810353018690030d1c081a380c34602068c030d14081a280c344018686040d080801c0080340100660200c80400000400000712de5,0x820080016200600160005e015e0042014200400140003e003c002200200120001e011e001c011c001a00020000010000,0xc77c038ef0071d000e39e01c738038e680710000e1fe01c3c0038778070ee00e1c001c37c038680070cf00e19c01c334038600070bf00e17c01c2f40385e00400fff800000,0xe00401b8080340100660200c80400000400000712fe5e25bcbbcb797786f2ef0be5da5fcbb4b797687f2ed0de5d9dfcbb3b797597f2eb2de5d61fcbac3797585f2eaefe5,0xc78058f0071d0163a01c70058e0071b0163601c68058d007100162001c3c038700b0e00e1a02c34038600b0c00e1601c280585007090100000,0xc0017806f005c01b801080610040018000f801d002201440080050001e013c007004d009a00300008041000000,0xc384038700070df00e1bc01c374038688070d000e19e01c338038668070cc00e1960100c3fe01080002000003fff00440000800000fff801e00003bfe000800000ff800000,0x880021e0081002020080001fe0079001e20078001de00770008400190006200110004200100002400088002000078000400008000000,0x88401100020f00402007fc00ff0013100242004800088801100020200400007f800f1001e0003bc00188002100040000440008000010000000,0xd1e009a350134680268cc04d16809a2c8134580200740100e40201c0040370080680100cc02019004000007371e4e6a3c9c5c7938a8f2714fe4e263c9c4bf93896f26f71e4,0x988026000978024200888022000878021a008080200007f801fa0078801e00077801da00208006200108002200080001e00008000000,0xb80016f80211004020080000f8801f0003de0077800e8801d00039c004040080000f1001e0003bc0068800d00019e003040060000010000000,0xd1e409a3c01003b0080740100e40201c0040370080680100cc02019004000007793e4eb27c9d5cf939c9f27373e4e6a7c9c64f938b9f27171e4e2a7c9c547938a7f27133e4,0xc000179802f2005e200bc0011980223004440084c0109002110040600808010080200003de004cc00898011200222004000009000110000000,0x11540822a0104540188a6030104040000040000079b4a5ef694bde5297bc952f5b4a5eb294bd64a97aba52f572a5e7694bce4a978da52f194a5e3254bc5d2978b952f170a5,0x90a0308cc0408ca0408c80408c80308c60308ac0408aa0408aa0308a80408a80308a60308a403008c020086020082020000010000008f09e50909e408c9e408c7e408c7e308c5e3,0x8ae0308ac0408ac0308aa0408aa0308a80408a80308a60308a404008e02008602008202000001000000912be58f2be58f0be58f09e58d2be58d0be58cebe5092be4090be40909e4,0x844802844602842802008800006801006800006601004801004800004601004600004401004400002800002601002600000801000800000601000600000401000201000200000000,0x8c80408c80308c60308b00408b00308ae0308ac0408ac0308aa0408aa0308a80408a80308a60308a40408a403008e02008602008202000001000000912de58f09e58d2de58d2be5,0xc7ff88030ffc6008bff10021ffc20083ff0001fffa5ff48008ffd0ff9fff3bfe18002ff840007fe08000ff8000,0x88020188000186420186220186200185fe0185de0184220184200184020184000183fe0183e20183e00183de0183c00183be010041ff002200002000001fff0002000001ff000000,0x91004091003090e04090e03090c04090a0408f20308f00308ee0308ec0308d20308ce0308c60308b20308a603008602008202000001000000936fe5934fe5916fe5914fe5914de5,0x881c02868002866002865e02864002863e02863c0284800284000283fe0283fc0283dc0283da02006000005e01004001004000003e01003c00002001001e01001a01000001000000,0x95740495720493b4048fb4048f94048f74048f72048f70048f4e048cec040082010000009791e49591e49571e49391e49371e49191e49171e4916fe49151e4914de49131e4912fe4,0xac6230ac42300ac2200aa2200a422000021000020b12a05af0805ad2a05ad0a050b2a040b0a040b08030aca040ac6030ac40300aa0200a40200000100000099b28597b28595b285,0xa44401a44201a26601a26401a24601a24401a224010085ff0066000065ff0064000046000045ff0044000043ff0042000041ff0025ff0024000023ff0005ff000400000200000000,0xaec030aea040aea030ae8030ae6030ace040ace030acc040acc030aca040ac8040ac6040ac6030ac40300ae0200ac0200aa0200a40200a202000001000000b12be5b129e5af29e5,0xa20001a1fe010082000081ff0062000061ff006000005fff004200004000003fff003e00003dff0022000021ff002000001fff001e00001dff001c00001bff0002000001ff000000,0xcc00120002300045e00880010f8021e00280004c000978011e002200043800868004000060000bc00100001f0003c0004000078000e0000000,0xb08030af0040af0030aee040aee030aec030aea030ad0040ad0030ace040ace030acc030aca040ac8040ac40300b00200ae0200ac0200aa0200a40200a202000001000000b36de5,0xcfff98032ffc8008fff18022ffc40087fea0013ffa6004bfe8ffd10021ff10001ffc30005ff07fe08000ff8000,0xa3de01a3dc01a3ba01a3a001a39e01a39a01a39801a22001a20001a1fe01a1e001a1de01a1dc01a1c001a1be01a1bc01a1a001a19e01a19c01a18001a17e01002000001fff000000,0xa40200a202000001000000b78fe5b58fe5b56fe5b38fe5b36fe5b34fe5b18fe5b16fe5b16de5b14fe5b14de5b14be5b12fe5b12de5b12be5b129e5af8fe5af6fe5af6de5af4fe5,0xac801ac602ac601ac402ac401aa802aa602aa402aa202aa201a8802a8602a8402a8201a8002a8001a4801a4201a1a010080000600004000020000000,0xa42202a40202a40002a3e202a3e002a3de02a3c202a3c002a3be02a3bc02a39a02a37802a22202a1e202a1e002a1de02a1bc02a19a02002201002200000201000200000001000000,0xccc01990024300466008c801118022200286004cc00990004300066000c8001180022000420004c000900011000200000c0001000010000000,0xd28440d0c440d0c430d0a440d0a430d08440d08430d06430cec430cea4300ca4200c2420000410000400d28240d0a230d08240cea230000200d28040d0603000000b9b085b7b085,0xd28040d28030d0e030d0c030d0a030d06030cee030cea0300ce0200ca0200c202000001000000d16be5d14be5d149e5cf4be50d6be40d6be30d4be40d49e40d49e30d2be40d29e3,0xc46402c44402c44202c42402c42202c42002c24202c22402c22202006401004401004400004201004200002401002400002201002200002000000401000400000201000200000000,0xd6c040d6c030d50040d4e040d4c040d4a030d30030d2e030d2c030d2a030d28030cee030cec030cea0300d00200ce0200cc0200ca0200c202000001000000d78de5d58de5d56de5,0xcc4202ca4202ca2202ca2002c84202c80202c80002c44202c42202c40202c40002c3fe02c3dc02c22002c20002c1fe02004201004200002201002200002001002000000200000000,0xf34a25f14a25f12a25f12825f126250f6a230f4a230f48230f2a240f28240f26240f0a240f042400ea2200e82200e622000021000020f126050f48030f040400e802000001000000,0xf12c05f12a05f12805f126050f8c030f6c030f6a030f4c030f4a040f4a030f48030f2c040f2a040f28040f26040f0c040f0a040f040400ec0200ea0200e80200e602000001000000,0xf2e040f2c040f2a040f26040f040400ee0200ec0200ea0200e80200e602000001000000f58be5f38be5f36be5f369e5f34be5f349e5f18be5f16be5f169e5f14be5f149e5f147e5,0xe3fc02e26002e24002e23e02e22002e21e02e21c02e20002e1fe02e1fc02e1fa02e1e002e1de02e1dc02e1da02e1d802006000004000003e00002000001e00001c01001c00000000,0x112a24112824112424000020116803114603112804112404000000f9ac45f7ac45f78c45f78a45f5ac45f58c45f58a45f56c45f56a45f3ac45f38c45f38a45f36845f34c45f34a45,0x8c60246300e3140918a038b601c5a80e2d009168038a60245281229009146038940244901000001189e48c4f1c5a78e2cfc7149e48a4f1c51f9228fc7145e3,0x9b511cda08e6cc49366239a5124d288e69049348239a3124d188e68846124220911100008400041388049b401cd980e69009346049a201800002354491aa23,0x6eb3005069c00a58c00bb47005ca38036d1801724f59a8050ad40205620102b0c081568030ab301855900c0284040000010000004e6a01427500813a80309c40204e200c270c08138603]
def geoRuleLowAt (i : Nat) := ((if i < 96 then geoRuleLow0 else (if i < 192 then geoRuleLow1 else geoRuleLow2))).getD (i % 96) 0
def geoRule (i : Nat) :=
  let h := geoRuleMetaAt (i / 24)
  let w := h % 32
  (h >>> 5) + (geoRuleLowAt (i / 24) >>> (w * (i % 24))) % (2^w)
def geoLiteral (offset a b c s : Nat) : Nat :=
  let word := geoInverse.getD (offset + 16*a + b) 0
  2*((word >>> (10*c)) % 1024) + s

def geoInput (i : Nat) : List Nat :=
  let k := geoRule i
  let t := k % 32
  let v0 := (k >>> 5) % 16
  let v1 := (k >>> 9) % 16
  let v2 := (k >>> 13) % 16
  let v3 := (k >>> 17) % 16
  let v4 := (k >>> 21) % 16
  let v5 := (k >>> 25) % 16
  let c := geoLiteral 0
  let u := geoLiteral 256
  if t < 8 then
    let s := t % 2
    let j := t / 2
    let fst := if j = 3 then c v3 v2 v0 s else c v3 v2 v1 s
    let mid := if j < 2 then c v3 v2 v0 (1-s) else c v3 v1 v0 (1-s)
    let lst := if j = 0 then c v3 v1 v0 s else c v2 v1 v0 s
    [fst,mid,lst]
  else if t = 8 then [c v4 v3 v2 0,c v3 v2 v1 0,c v2 v1 v0 0]
  else if t = 9 then [c v5 v4 v3 1,c v4 v3 v2 1,c v3 v2 v1 1,c v2 v1 v0 1]
  else if t = 10 then [u 3 v1 v0 0,u 2 v1 v0 0]
  else if t = 11 then [u 1 v1 v0 0,u 4 v1 v0 0]
  else if t = 12 then [c v2 v1 v0 0,u 1 v2 v0 1]
  else if t = 13 then [c v3 v2 v1 0,c v2 v1 v0 0,u 3 v3 v0 1]
  else if t = 14 then [c v3 v2 v1 1,c v2 v1 v0 1,u 2 v3 v0 1]
  else if t = 15 then [c v4 v3 v2 1,c v3 v2 v1 1,c v2 v1 v0 1,u 4 v4 v0 1]
  else [c v2 v1 v0 (t-16)]
def lit0 : Array Nat := #[10923,89577,20073,73065,27885,28401,21237,21753,89597,2334819,884843,901235,671867,688259,3057517,3158893,2859155,2334875,884899,901307,671939,688331,2334955,884979,2367739,901387,672019,688411,792038,791526,766182,765670,6950,5170,5938,6834,6706,672051,688443,2367811,78193,29809,817396,27252,18548,901459,672091,688483,108849,74033,672123,688515,16437,17461,90421,2400683,770483,32373,76149,786891,803283,606683,17017,90489]
def lit1 : Array Nat := #[2400763,770563,2433555,786971,803363,606763,2794043,2892387,2400875,770675,2433667,787083,803475,606875,794054,568262,768198,18758,5126,22086,5894,6790,6662,794574,5134,768718,5902,6798,6670,787139,803531,606931,770779,30845,30333,27510,820982,6070,19064,27512,6072,787187,803579,606979,787235,607019,803635,607035,607043,17025,18561,2925411,705387,2466683,918403,820107,721811,623515,2794411,3351499,2925547,705523,2466819,918539]
def lit2 : Array Nat := #[820243,721947,623651,796612,593348,770756,22852,5124,600516,22084,5892,6788,6660,797120,26944,26688,26432,5120,771264,29248,28992,28736,5888,29760,29504,810688,6784,6656,2765701,77189,918603,820307,722011,623715,705643,772058,20314,7962,20058,7834,797402,18042,824570,5562,19324,18044,5564,918659,820363,722067,623771,71993,22073,71997,22077,798718,772862,7230,820451,722155,623859,820475,722179,623883]
def lit3 : Array Nat := #[722195,623899,623907,2457409,87361,2644801,2465605,104773,2698053,100609,110849,120065,121089,101705,111945,122185,102733,112973,123213,103761,114001,124241,2569989,3016453,3314437,3326725,100617,110857,120073,121097,101645,111885,3318541,122125,102673,112913,3320593,123153,103701,113941,3322645,124181,106390979,799688,619976,773832,628168,5128,22088,641480,800194,26946,26690,624066,26434,5122,774338,29250,28994,28738,5890,641986,29762,29506]
def lit4 : Array Nat := #[24601,24089,16409,104817,71133,88545,28901,25321,21229,87537,23926,7862,7734,23670,28280,828152,21880,29562,28282,21882,71157,88569,28925,804419,673355,118133,2270819,801788,775932,17788,18300,919211,804531,673467,2827971,919243,804563,673499,919267,804587,673523,804603,673539,673547,17017,22137,837407,22657,3326849,114053,116101,2860859,3102601,3203977,2893635,3104541,3205917,2926411,3106701,3208077,3811155,106784603,646086,652742]
def lit5 : Array Nat := #[16710,6790,5894,4870,17222,7046,6918,17478,6150,6022,4102,26692,16708,6788,5892,28740,17220,4740,7044,4612,6916,29252,17476,6148,6020,4100,3352443,2860979,2893755,2926531,3811275,83345,16529,3215137,3111713,89377,2893883,2926659,661462,6550,669654,5910,4886,26690,16706,6786,5890,28738,17218,4738,7042,4610,6914,29250,17474,6146,6018,4098,936067,821387,690323,666342,24422,662246]
def lit6 : Array Nat := #[3844275,2959547,936131,821451,690387,83349,16533,805848,779992,30040,28504,29016,2959667,936251,821571,690507,2959699,936283,821603,690539,936307,821627,690563,821643,690579,690587,2402743,3877323,2992595,952795,83237,16421,625135,5950,6974,6078,4158,27177,28201,24617,5018,5914,4634,6938,6042,4122,5160,6824,4776,7080,6184,66861,68909,69933,3877467,2992739,952939,952963,2992779,952979,952987,2858801,2865969,305]
def lit7 : Array Nat := #[702408,715208,716744,718024,16968,21320,21576,27720,4872,702922,717258,719050,21066,27466,27978,4874,107829,2888501,309,16974,21326,27214,4878,21582,27726,21072,27472,722896,4880,730832,27984,2906937,2893625,2939705,26944,810432,16960,784576,712640,725184,724672,21312,766912,769472,772032,24384,21568,792256,794816,797376,661696,67997,19613,84285,3357501,19517,107506443,2887425,3361537,3053313,3363585,108865,2847553,3355457]
def lit8 : Array Nat := #[5932,4396,839404,120225,723950,763374,19566,30318,107440955,3844931,2501451,3844947,2501467,2501475,721602,721090,720578,17474,786370,18242,6146,811714,7426,4738,807876,722628,722116,782020,17732,689092,27204,2896649,2898697,28504,808920,28760,783064,6170,4762,115981,3237645,3134221,73133,29869,100658071,103902103,2879249,24757,19125,3877899,6172,4764,73145,29881,3877931,24765,19133,24769,19137,73157,29893,107703419,94268603,104328387]
def lit9 : Array Nat := #[101018819,730826,734410,734964,2186021,2192165,2163493,2167589,124201,2298665,2263849,2235177,3977755,2392877,2405165,2358061,127277,823939,823947,824011,80966347,80114387,81294035,80179931,81359579,80245475,10923,0x1183b20c05ef32ff2,0xb8f9124a47cd011f68ef,50183005975990,81481057846906886,0xc87ddcea7723748af2b748daf9d2,5714711862004519,0x90a6bc754b110201e6c6,0xc87c84ec98103850,0x1d1c2641358802ed2d7fc,1621225305974,32007042268509,0x90a6bcc69c3ef7164e61b81667e4ad9c8180,0x74665b39ad6c0dfc,0x1022cd41e4b2e90f,96921352127357,0x81166a1da90f79,6822635199862,401696425716563,0x210cb3bf20199e613f93d477fea2822d67e4a3,0x5e4e9532125b6,0x5b69590e42c77f,5714717230713031,0x704518d2da5654,0x269f7a259fe98b50e,0xbb9c21235255,0x1a967fbd0b35f19,2417716090224,0xaddc603e51c,0xf8fca256da,0xa0a0bd7635c89e8,0xd4c2bd6215f19,0x1195ef0af019655ec6f,0x8c002cafe7565ecdf,52611082305,0x7e575ebf131ed9de547,377925703249765,186681737256]
def lit10 : Array Nat := #[68313231,71131623,71721455,72737443,73163487,126441,128489,4105047,75949099,76473387,76473403,76014643,76866611,76866619,597240,600312,597752,598264,76964999,78636339,81978675,81978747,1000763,2598203,20308,1017155,82109763,82109835,78832971,2663755,2663827,78898515,82240851,82240923,82306395,82306467,82372011,82437555,79357387,624075,19513,2481977,32313,1033691,624332,627916,624844,628428,6412,80504367,79980063,820767,81061531,2729827,86345,2586441,88393,2828147,2597713,87377,83584943,83191719,83847079,84207643]
def lit11 : Array Nat := #[84666451,84731995,837723,837731,2663169,94465,94561,2665217,2679653,92417,95493,2665313,92513,97541,675304,677352,86698291,87910839,87976383,88041927,88107471,3189231,543215,543247,88238583,559607,88304127,2173439,2173471,88369671,723463,723495,2206255,22153,2774921,88795707,2809745,2850705,89975491,740035,740067,28821,111001,91613955,27281,29341,717292,2871201,2879381,90172123,2881433,3582723,871131,20125,5932,113057,723950,27285,27289,110865,29201,936867,2881301,19989]
def lit12 : Array Nat := #[2917165,23597,23601,2919325,1035407,2534551,2270113,92577,116133,27301,94637,26285,721115,770283,803115,116145,27313,77291971,94645,26293,2269715,721467,983643,770659,2335363,23145,25193,852667,94649,26297,2270075,123325,22717,984011,98753,24257,2335747,5802,18794,6314,7850,21354,853059,2368635,1017003,820419,123341,22733,984403,98769,24273,2336155,5798,6310,7846,21350,32358,853475,2369059,1017435,820859,23573,32277,79125]
def lit13 : Array Nat := #[98773,24277,2336563,5784,18776,6296,7832,21336,32344,853883,2369451,1017819,821243,5944,8120,19832,5790,18782,6302,7838,854123,2369707,1018083,821507,23581,91908795,92695259,92891875,2369971,720090,720602,721114,721626,2888485,2890533,724194,724706,725218,725754,726266,2906957,1018347,821771,5928,8104,19816,6426,5948,5924,8100,19812,735452,735964,736510,1316928,1946209,7500385,1282706,1282186,1282734,20514065,1463558,1462534,5852681]
def lit14 : Array Nat := #[33878018,1742134,1741110,1593520,1609904,1090416,1090672,1090928,1678128,1380182,1249110,1298710,5127441,1384513,1253441,1122369,5128473,344968,1250376,1247816,260771272,185859400,1233160,1691912,46657800,5013320,178973640,181071816,183169480,5112109,737607985,738132309,22630657,19488001,328832,327808,330496,330624,1310793,1310841,1310941,41944927,329140,1311860,564074765,347570,314802,282034,1871561,1987218,2003082,1593482,1609866,1090378,1090634,1084053,1675948,2020014,1381893,1250821,1119749,5116165,1384517,1253445]
def lit15 : Array Nat := #[1122373,5129497,344966,1250374,1247814,260771270,262869958,1233158,1691910,35856326,5013318,178973638,181071814,183169478,640415497,738153737,22630665,22882569,1986578,42332178,42397714,42430482,42463250,42496018,33704079,33704087,1063490,1593472,1057346,1626114,1642624,1081493,171556981,171688053,171819125,172081369,172212441,1678080,56774592,43285248,56775616,43348014,2019374,43413550,33709038,173916233,174047305,134842185,174309497,197659031,174571741,156221565,20147558169,345524,314646,279988,1279092,160278431,5139837,19492221,1377120,1246048,1114976,5115161]
def lit16 : Array Nat := #[6768720,296322,297090,369282,377474,1573445,2064969,435330,1201282,1365122,1092609,1093125,1090569,4346121,1091137,477846,477976,478114,477466,477596,164261838,164262350,164262862,164219351,164219359,187333582,176019790,187288071,220890062,176548174,177075790,4484,5124,180214340,180476484,189449156,189449668,143108895,166234919,166382532,166234935,191549380,181525316,181656388,181781673,143993695,4581878631,1186892,1219660,1515404,1758348,7031813,6114313,6114369,6114501,160159665,160161713,160163805,1791380,1792148,1482324,1546004,6178900,5336660]
def lit17 : Array Nat := #[6319700,5404756,1563304,6244712,6847821,1812709,1650526,5533534,1683550,6209997,5601886,19524889,19788193,4724021,4855093,4543029,5641501,298630,306822,339590,355984,2014800,501520,2000976,296320,294946,303130,303132,1212449,1577280,1581120,1351552,435328,1201280,1365120,1769473,1802560,1638409,1675328,5587141,356138,364332,405294,413466,419644,1185333,1219637,1443692,296326,297094,1195590,304774,304902,1214534,1577286,1581126,2069062,435334,1201286,1365126,1769542,1802566,1638982,1317254]
def lit18 : Array Nat := #[4609477,354960,363280,1450320,404368,5294589,411280,419600,296362,1185317,1185357,297752,1188184,297890,4783561,305434,1217626,39006682,305564,1225564,4871457,6302021,6314369,4947529,420498,1890962,4805205,4877313,25493849,4931950,6564105,209792239,22088025,4941377,1218092,5658757,1235118,1218842,5919065,1234726,4303278535,4336849351,143249871,143775505,160554769,209310737,219279121,198309649,18469137,203039047,184635345,52460942,35947510,101638819,52526476,52559252,54823414,52623286,6735567824,6452761,6326625,16877921,185672423,265437025]
def lit19 : Array Nat := #[842990945,52719928,52755980,52788756,1628728,26072349,6514512,1188674,1251256,20043037,5007184,1249922,1250434,1252630,6584345,1573521,4362497,1909848,6650017,2065045,4363525,1910114,139624437,244481993,187474382,221029326,193766348,7755598,7031901,7165780,18177309,1185600,58858958,1298736,1528624,1547284,1563688,4550685,502800,303152,265234,356144,5980996,4984241,7226196,218707725,4419422,1572877,4210701,1442684,59908558,1124978,1258205,1973396,1718642,1841074,8090137,519296,1868096,469180,8019609,589922201,32610721,4233717]
def lit20 : Array Nat := #[654954654727,756933718719,4602783647,20776085407,872909367199,754812839847,27487037343,873983240095,873983895463,649262889,103147819,855611689,27379083049,27380132007,25020713,959164201,23621871783,19971304335,19971304375,698441919495,19955643159,756960913575,144421687,4603767807,20777004063,858996637,21029516095,658223935,142846983,648260647,26811777,743382397,1008970655,23922453415,665562909,24023645981,168012743,1001164573,598474557,23671389981,149620688,36113423,162466863,214895687,252685399,8077306975,5972355064,8079469479,5993597871,8079666103,6010105848,6018763719,6022958031,250547351,5905517735,5909712047,5917848056,0x33a5108fac17e3acdf85,0x2c33a521fd2567ac73,151143781745,0x258f5a3a3bc14ebbf,0x1477a36d68e0572c7ecbbf,0x2d2cf76a351e6c7b01,0x131c2c7ad5d1df1abc7]
def lit21 : Array Nat := #[0x2383354839c9ce5e36365,6851713631530207,0x2a13356908868610d,0x1857b4b84385092fe1,6209484367973,0xa6acaf3fd31,0x8ca8fc3c678f71,0xa8de61e81f8d48e0277f,0xc99ddceb6b51badcdd7e7d3,0x64ce23b8946e193,0x3ea377481b88307e1ce3fb,0x32571594faca374183e77f,2336658336267,0x2630911cefe3bb3e9af1e5bea37,0x44306d6e184f7526d,0x146d986c758fb8ba40f0185,0x201473cb843344bcde8,0x2132fd43730f9d691599,0x1326099566fb8b2f,0x125451a463858b6d,0xae7d82e006997c6cea33,0x98bdc30b6559bf025189cc518eca8f715,0x2e1842f9d85579b35cd3eadf,5647273011,0x1317eea7acdf72aa313715,0x46454cfe5df71,0x5426278373617a3bd5df0ebef,0x232a1313c451807c4de2a373618571,655755699043,19213739641839,0x5f6e2f31918431c0997ea1b857b4c37e61f3a62b,0x920e27548476193,1178950240,0x5694fdc23b60ba8de4df2a7025a0bfc,0x9a8cc7f1bf86acc,0x220c12e0e475635f8d2d4c7f2dd5913a4b22fd4,0x220c00452e0e4635b37d97c64df4b54e96eac89da52b1571ac8bf,0x11060a43c7ac321e371,0x11060970723af8d2b1ff5644f7a91e3d61959,598960183740162,0x51b63294cfd471,0x2a1791fbaa4d07ff4,0x4408621c01648650,76598063543980569,0x4408621c016490,299211185718674,0x4218a45723490ff205a88fd0,0x42511882915c8d243fc816a23f,0x26a10ce208dfcc,73049605888,0x8810d220a6ac32abb29,0x4459707529dca8e78f,0x8810c43890c86ad4,0x88c23009f8bcd2f0eac89ec7a,0xb08c6ff3a5b4b7aadbe1219a0,0x2204310e24321ab,0x110a71048fff33ab30af9f2,0x11021a4414d4e1acc34b55ea2fd4,18700699112049,73049605906,0x1102196e90f190a5dd09ef67,0xa8b91bf24a23fe1,1141400092,0x11004ab916259340bd80e2d598141]
def lit22 : Array Nat := #[1168801578257,0x44012ae458964d02f603905479,74490057606925721,0x8810c42c9001ab,0x108a45490328d23fc5fd0,0x8455c8a92b24065eb1b311ffe7f604b5660,0x84522a48194691fe8,0x11022ae4549896480c9441,0x442a4f801179c929,0x110a933527e0046039e5650,0x1114482a4bb3527e4805046079,0x5751736c00e4eb5887c8a4dd0,0x44086216480520,0x1512be032a262eb83,0x1094482b46cf9ee80cb6,4675174753408,0x2200c563dd207b01df2a775941,0x11028ac7ba6140f6f60a1394,0x8810c458f34f4c21ab,0x8814563dd207aa775980e41,0x2248eb67cf1ea9dd654365cf1129,0x220523aa4c4b3cd2c281ea9dd6588ea1b2e7c27e0,0x28677589e3dc94ee7ab41,0xa17ca613dc814551fe47f,0x110222259e6961c94,0x4408a611c48650b26f80e41,0x9afc225d7e129,0x4d4afa160091179,0x1102222f92790ca160,73049605522,0x4408889602050ebd,0x84522c563001d24f41,14547046265,0x11b37e007d6faac7b525047a31d0,0x1511882a4cdfa15ec00a1d9503eb7d563dac2fde,0x142b8d22b00e4e4978fadf6d617e7638c3acfd0,0x4408621602050e,0x1433a8a1bc82916200e7155ffca3e7,0x58e5a5d964dbaffc5e,0xa17e45763004073ea63ca3e3111f9c97ed50,299211184146452,18177019216005,0x425120ad1b3e600d9e,0x2204459f3007a828ae4cc5f411,73049605504,4599781497,0x1624dfcaebff1641aeade,0x142fd90af60f614265ff26f891f18fcc47205,1141400086,0x212890548ae38e01cb134063ca3e3111f9c97de,0x1090de41522b8e39801cb00b00f8c447e725fd2c,0x993681258b6d25,0x285f300601594c44742a384e4ec988cb1657b89f5,0x4062631e5d0a8e1356c962c3df12f0f25,0x13e982951c24af712f1f6dd5,0x142fc87ff300601594c794474f026ac9d9311962caf61ef89,0x110218800e5805810,0x175324bfe3465f2e7a03fa7e,0x4408630e7155fe92ff1a06fb690a03fa401677f,0x4408620e4fa78aaff497f8d037db48501fd200b,0x4408620e4fa78aaff497f8d037db48501eb1f,76598061685932384,0x1080485d300626d9095ab6654e4a629eb99,0x2a260136da544a629eb6d09]
def lit23 : Array Nat := #[0x88110600c4db21b24ab2629eb,0x110220c00e5805d90255931,0x110220c01460176c9025,0x110220c01460176c90,0x28676047f462eda35aaab25f25,76598061685932402,0x4408620051805,0x11b340389411e73ba1f558ff0faed50,0x21288c4151c7cd88c01839e,0x210c5007550cfa26,0x4218a00eab2619e9eb,0x4218a00e635d50433d666,0x4408620051842025,0x50ae668afba2c,0xe0dcc4f4973d40e04f,0x4c57dd0613407f804b,0x285700ec157d9dad7577313d204f31,0x818276b5563ddcc4f4813c3ee5cf,0x421889344c01460ed10c1d9953abee5fe76b,299211178460688,0xa15c692200fa6735aaaa76b,75216486166313,4675174663448,0x4d420118a300398d75433d666,0x4408620050e434,0x422144b055f6f48d0fb13d5cbaffc,0x108620a922300512390c1a5a9e9a468,0x840231054911802891c860b1ae96a7a6,299211178460048,0x3706b469fc15e6caabf09c1,18494533403242,0xdc1ad1a7c86c4b60557e121ef,0x101a2cf9abf0653d,0x3754801ad167cb4e69fc26579ac0e0,0x1011aea90134e0d6b42cf969cd3f25fc26,0x110046b9d576a6230048e0d6ab74,197352301,0x2035db637204f3d,0x86ca9ebf0ebf5937187,0x1b92400d6bb5e91b1953d796c0e0abfb9ebc,0x1b8c0135ab14db96c0aafec,0x64b92400d6bb5e9a46c654f5e5b0382affc71,0x100e0dad795e7832fe967d937187,0x325d52926009a706b55bdaf4c26f91c20,0x135011a4baa52623004d3835a55aded7a6,0xa6b4ab4347e8d8e57a,0x84348bb52056d0c09d57e5a00f,0xb2fc03bfa6b4aa1343462fe8d8fa,0x10869176a40ad71a191c204e00f,0x597e01dfd35a55782686468c5ebc,0x110218801239aad7825c641e92fa1c28,0x1b92400d6bb5ea191c254f5e5b0363d5c984fc,4675174663438,0x4228c012a8d3e3536d,0x4201d96475151de707d,0x8402414bfb88c014481564754a9f4,0x210d26cb23a9e7d,4675174663440,0x9ead5485e057a1,0x1013898d73aaed4c460094d462eca176956b74,0x423ffaee881410f8d0a813f0e9186977b9,0x15dd1d9a55151d587bc6a6caf9b,0x84bba206cd18aa8a8eaf081387bcb46a68f765,0x10885dd1512d9a5515e888e3a399]
def lit24 : Array Nat := #[0x21711a2f75ae7959625945984911ce563a3,0x2174c68bdc858ce5aa25947f88e4d902709b8b163a7f1,0x8817042d72672d4ca75902769,598411086843943,73048228374,1141378568,0x445262862915715efc33cc55,0x89914f342ae2c3720236381,0x203c3490cfa0c11b1a58,0x220133c348d433e831b446c69,0x2200a4c01310fec524f20348d148ab8af7cc,0x11029b62ba7901a94a455c7055,0xe81148342b830c08dfd8,0x440b22906855c70b96181,0x1b14906b00d6111b18,0x11029b2b1d8a49e4246855c70b961,0x1102cb62ba7909294570b9e50181,4675086647702,0xd4a7feb60219dc9,0x9485498b03894ffd6c04281771,0x4203852617b95d3c80c7b532a732058,589295506780,0x44080e1018c55,0x44080e1018c81,0x4201418f654e6433d8,4675086647692,0xe81149b77115f50181,0x1102611a07be2ea1b347f5600446e,0x6d6c524063dc035811b1a,4675086647704,73048228870,0x12a96a5d5ae7e09e04b,0x2204a4c2f72ba7903294a455460,0x22239d410fedd24818330258f1b5985e18e0df,0x8812821fd8ae92790c19295a190181,0x101ec1694404c4e58b,0xbc648236189f95d4e3a7,0x36a713c9ec191a29d98511b0c4e1eb69,73048228886,0x150a4114f6a60c5257a7d09f4c3ee9f7ad2171,0xa15e62902a587dd37eb2f,0x440b8292790c13d4d,0x420388d29ec13dfa54f2ff51a1,0x848e750a40c3df944560,0x74091cea147b2a7150181,0x1433bc860ca9c544505756c837955,0x2101c651bd3c8609efd2a75115011135,1141378576,30644550017,0x9d2049942c0ea,0x811c729e3a41d1824c4989a18,0x129e3a4911adbade1bf0afe1,0x8804d914f1d2148eecce867c680c,0x6c4a48e80362,0x220136562524f1d234523bb33a19f19860,0x4408049a1b1b85a7fd,450677385878382,0x225a8136421fb129278e91a291dd99db064d,0x5410fbc57bb065163e4c,0x19ba49e3988e32886c4dfe6e,73048229254,0x117b94928e4c4de0,0x72193efca7c116f1f,0x28e79b217ba4f1c32672fcc4dc06e]
def lit25 : Array Nat := #[1141378582,0x128ea909328581af4e4,0x85c74754c0126b42c0eb5e6a,0x84070a471cae9e38f6a654f2d71a0092535,0x440266119471e8d03af8abefd4c,0xd894741ea1acdf,73048228256,0x420254f2ff1804c35,73048228236,0x440184621f4806cf1756df54d,0x8814cc2338f7e1807c5d437d546e,1141378566,0x54297762a7a8b8a4ab9f9738d7da,0x85c291c729e5dd9c7bf54c9bf051433e3f34d,0x8817053cbbb38f7060,0x2204a4cc2338f7e300796e,17834040,0x803209a41932d2f289c758,0x2200b0c8285549a41933334babcd5e,0x2100b0c8290155106449ab26d8,0x13e9babce455ebaf1fa1,0x50fd8955127bcbabce455ebbc2363,0x31a815510612fec4aaa0893de5d5e737aeb74af8abd2,0x110201619052028832635,0x1102016190520288326,0x3a3ba437a5abab23fab56540ed39262b,0x3a3d27d3dd91395ded591d6d0b4ecf1f,0x3a3d25547d3913921bd2d5dede1591fd5b42a0769,0x3a3d2554827d3913921bd2d5d5f1f6f0ac8feada1,0x9512aa737abbf0a878d73e3bf69,0xe8bec6a1d37155104bfb12aa832272437a95f2d5d94faf8fb7852,0x1d17d586414b8aa8833f6250655c2135,0x4408058641480a20c,499323671408,4510477024697688,0x4408058641480a,0x2100263586414f0831358,0xf8402cc2af59dd4afc23d2,0x2268c6a97784180ae1ccc08ba1,1451732589677,0x89a39a2638d414bbc20c0570e5566,0x1f06cf7bf5686bea,0x1d008d43c209648e3673e9acdea57d77b52,0x1e9f08494111fdea63e55fdb10dfea,0x3e1092b268f4c7c8fe2257a8df6,0xe802c8297784184ae24908f8c6ce827d395a1,0x110201619052020c,0x21019a328460d433cc581c3937d2,0x1d020334641482e23068c6a58,0x44080586414808,0x401905207560c,0x2205e75261ba62ac71fb8e1c026503,0x1cd1aef9449be1cb,0x88100320a321e0f3a7592958,0x80a41774e3c0a628ff6d,299204972447008,4644445598340172,0x22040243183492c8ee,0x740ad40194218c1a86794c6b,0x881000243183534f892,0x440808d190c990e02422b68a94b06ca8996e,0x36a00c810c36b8b0fd606c1b8994b4e69f357c97ec,0x22040468c828c870121868a,0x44080586414218]
def lit26 : Array Nat := #[0x3a00fab21d3510e1c90c8953a624667a1,0x8400c8284380a90add22b,0x4408058641420c4ae,0x1102016190508312,0x2010e269457b783c5da5e7a1,0x4408058641420c,0x110050870ac045a6da12,299204972446984,0x88100320a74eb233cda455128c,0x1102190016980dfb04ae,0x2204321900f5252b4c1586d17b,0x22059a321900f5252b4c069581a7f6,0x220400c82803d3ac94acf3698f8a,0x1006518315ef91fcc,0x88100320a321c07a754bbc94acf3698,0x220d234e0d8de11a1b4cb2e,0x2200365234e0d8de48a7644686d32c,76596460883635505,4675077694484,0x10161903173f12c26b4babd5f7515324289d2,0x80b0c818b9f89635b09ad2eaf5557dd4544fe648,73048088976,0x2fa71cb1ee38e4256ca55,0x1a15f6654849510f,0x8c8a93c9095b8170f3233187c9,0x427d5863916857d998a9409de488024a,0x10807d586398a1431e48,0x110018ec98664ac6469e291dd99d2a0,0x8031cc50625234b0301,0x2204764c332563d48d3cc47291d9df36,299204972479756,0xe827318e6117ec1a20a4a0,0x4408018af6c2983442402c6b,0x4408018e614fb0688292,0x1450d219628094272615e,0x3a069ebe2b2155b71b799,0x1d02391680df8f5fe2c3f20a658a061c509b2a,0x747d710dc082a2c5d5,0x74080391680df8f5fe232c3f20a658a061c5aac,0x740807d18e628fb020a11658a0,0xe96a00c730b2414cb128ed3309298fee,0x1102006398f8fbeb3e232c3f20a658945b76b2661,0x1d2d4018e198ace5,0x1102006398fb020a11658b6,37400596586907,0x110200639853ec1a20a,0x1d020181d23c25892,0xe81501b811ab8b16c40705,0x70231620e3ac0d8364df,0x74080198a3023cd5258b6,0x740803837022ec588c66,0x4408018e614fb0688,0xe815a8cc1422abb,0x3a0033642ca7cfce7b75d,0x3a0401cc501a32c47ea42a2b184952,0x1d02b5006398f8f5e9b719623f52151878ac,0x8810031cc65f60d7522f7ca,0x110218e0d51aea4d5258b60e3848fbd2,0x8810031cc283b05f6ba93c258b6,0x3a0cc0ceafa98901c77e19f,0xe810031cc0cea8e9ee8bd4c52,4675077694996,0x4419157def30153242495b19c9,0x111f5618e45a17de28f790980a99212]
def lit27 : Array Nat := #[0x1095be13014cb0aeb2cb,0x2204b0c722d0bef790980a2196a,0x11027d586391685f7bc84c0f0f288,4675077694986,73048088984,0x5639c212b9418535,0x2273704d7918425931282524376a6,405996045505805,0x173a4c212aa14f46ead16d8afb09,0x220073842557e8c96d81e3,0x8800c738c873084aafd851968b6c,0x88009cd618e70c2884aa99,0x110201618c2884aa,0x5f454e4a96796994cbb604b,0x454fbeba0132d55,0x447d5855c30a2120929dcb3cfbe24735,0x4408058630a212,0x4018e25135afcd97e0ac8730888cbeb277fa2a49ba55d03eaff0d,0x220400c71289ad357e6cbf0530a222593bfd495757f88ee6,0x9290b2fc88964eb277faa1621e81f9509,0x880384197f74b6e3bb99,0x8800ce111769dfcf5695757f96ee96dec,0x4408058630a22a35,0x2204038508c21c76e1eb,0x4408058630a22a,299204972429960,0x8800c7640a61523c523bb33bf3342bee,0x4408018e70c2a469e48a455e4371dd99daa6,0x2238d3c90cd5f281f9509,0x110201c29a11f9007d093b,0x440084c286444fbfba00f2dfd,0x220400ce18548d3c90c88fccaee803e8,0x8810031ce18548d3c90caf7ea,4675077694218,0x5639c9121052351db814ec,0x28ef01639c9133fe40a726782472105298026f2eb735,0x17125405d5a0875b84b5307,0xa3bc0cd139ac73826b495014cf2ea08414a6,0x5639c91210522d35403aeec3b725790dec,0x2764725abb25fd895e193,0x158e7244cff91cf8420a45a6a8075d3d5c97f6,81366311957646444,0xe802c738432267fc8e4cf2821052952d35,0x2e028e867c6bec7f,0x5c495017ca084876e76,0x2e10d024721268c6c,0x9ce24a80b4108293462407,0x44477819a27358e70cf2e212,0x2e09ad2417c222e13bf9a3f6,0x51de00c724afcf265f983a7ba8222e13bfa55cc66,0x9c421f38555,0x403895248597faa444b2732faca87cb4f563cf1d,0x147780b0c73826b49215f9e4cbf0533cba8222e135,0x52417c8964776,0x4e493074f7511437cc66,0x1213074f142bcc6c,0x88e44325a3bf8509,0x44477819a27358639c33cb88,0x17017a7a559beac70d,0x4e6723c4371dd833e35f112d59,0x111c5c399f521490dc7761afcac31ec,0x4439cf3a373c8d1490dc76776,0x802733927232ea1a48a474c66,0x2e194091da4a15f2a3b3]
def lit28 : Array Nat := #[0x11094255665756fa19321a1,0x601f59ccd55072480e1e3,37384222191377,0x110680d4e5a08eb0748,0x302c6cf5e93adfc64dc0dab0984d6,0x3d3827679079c8470a1f08109,0x1120b96367af4875d6fe60c9bb55a6,0x11001a035396823941d,0x44353968248c48,0x9a8463e091d57e7b7b5,0x11001a03539682394,0x4400680d4e5a08e,0x4d47d6c5c5d7297d0976054,0x441a03565996820981c9788,0xf4803403eb390a6817b01d,0x231ab06ee58d91fc5587e140bde60623b3,293014675873,4785186329040514,0x11001a0353968e811d,0x8800d01a9cb4740ad7ac6b,0x11001a035396954e4a056,0x4400680d4e5a5539281,0x4400680d4e5a55b5392,0x11001a035396956d4e,0x8d71cb443d023b3,146032117935,0x7430221464c93ef4a5d761c5,0x517440c38222eb24f9a68e035d722c595ecc47223,0x514220f663ed975fa29,0xa2e8818110a321ee49f79a9714fb65d7,0x22018284461cb0445c9582a3be2a327cd3406a7de6,0x8800c81870442eeee485475464b1f9a680d,0x10886d8979ef024fea6c9e565,0xe8111274ba7,0x188c0886d9225ed27bc093f6e9966,0x110019030e0886d5dddc90a8ea8c96312ffa8,0x220032061c110dabbb6ae485477e54496485,0x4400640221a497f733c746271a9969c066,0x8022124c189c06a75,0x110018a30e0886ae485477e58,0x4400628c38221ab92151df92585,0x110018a30e0886ae485477e68,0x4400628c38221ab92151df9,0x8800c51870445c90a8ed16312ff98,0x8800c51870445c90a8e8eef468,0x201c8d34a40c29f8443490ecdf58,0x4400628c38221ab92151d,0xa2c411063265f1e9f6ea,0xa2e9104418c997c7a7db,9307853618491939,0x277e94f58b03f99c,0x4223247f94f58b03f9a3ee5d7,0x1382214b7fbc648fff8a7ac51ddc0fe6,0x7a40d06c140e088b92fd31936780d,0x4221b76780f1c4bfee8f66c9e565,0x188e0881f998f47a5b372c13dc,0x10f196acc13e45e80fa5,0x201511870440fccc64d9e3440ae1e385897a3ffee9a4f4b66,0x3d20683609481872c1117243f3fd31928,0x220d11811062fbf1eab9ea,0x11001844c0887d49,0x110640c088317dabe,0x11001130249f6a7501,0x4400628c38221ab9215]
def lit29 : Array Nat := #[44740745841151,0x202061c110ebc485b41eb80b6313f6985fca967ec,0x2014818704a102aeb53c3c8c96d0a173d70172,0x3d200c52061c1284341aeb53c3cbafea19a3e,0x80314818704a10d06bad4f0f2ebfaba4668,0x880226cc38222e0d7de9c,0x220031461c12843573afea,0x4400628c3825086ae1d,0x80521118704a102a1aeb53c3c988cd54285fe,0x110044d88c461c1a63b46ddc,0x110044d88c461c13570698d8fa7,0x110018a30e094205435d6a7831faa,0x4400628c3825086ae,0x110018a30e09421a,0x40389a061c1109ff3f7d8e58c85a0b26ff1a380d,0x80713b940c3960884ff9fbec72c642d05937804fc68,0xa6dca06044287dc257d,0x220031461c110bd34aa,0x8800c51870442f4d2,0x3c27044285d44e3e7,0x440134a42230e094217a61aeb53c3cc2fea,0x4400628c382508,292346381482,0xa2e9264baf05,0xa2a0b248ce56b067f1719a6c3b592d,0x51741ae503960ac4919932b5833a3dfc485c,0x220031472c9481b800afa05,0x8800c51cb0497120690ac7db7065,0x4400628e582f1249d9190db5f1,0x4400628e582f1249d919150d,76562915698110108,0x3c2826ccca36a1c047eb9b,0x3c3a0c9ae2826ccc0a8e067602bd0ac7db701d,0x1e14d41366651b50e0b9b,0x110018a302f12a3819d1,0x1110896496864953ff330ee97c5c,0x110018a3960bc4925ad919250d1d,0x4400628c382f126a819,584212827127,0x44006282308392,0x110042290230839eb086a0d69c,0x440108a408c20e7ac21a835a,0x514a41eb0856365abd3,0x440062823083aa,0x281cf10f059b65,299073773552142,0xa2d69484432110958123f3fda21434ff509dee26a,0x815a52110c844256048fcff68850d3fc77b89,299073773552146,0x3148104b4b87b2ababe2c,0x404229022140998a544ed2e1ecaaeaf8,0x20695a263290886423085224266ab2,0x110013194844118429121334a9ea,299073773552148,0x8035ca01119af16c2d8a03dc5179,0x51744229022085ecbe72c,0x44006282308ab2,0x80314804466bc5ae34f2a2a1f,0x8800c504466864de2dd9c69e68,5863352108,0xa6888443ce3046f01,0x44006282308a9c,299073773552170,0x80520110bb9a42f4bde8416c2d205968f2]
def lit30 : Array Nat := #[4673027711752,299084559762346,9584113447561211,0x44006282f0e5925cc92,0x44006282f1439649732,0x4400628231439c,0x4400628230e498dc92,0x1100110b05c7c11c45e58f,0x22003141287600df855c7d4bcc2bfa05,0x440062823143b2,0x8802685e703a3009c09c01f8a92b,0x8800c504612e07abd92,63898498670425,299073773552910,0x786b44c6844678a0d5c27649525c,0x35a9b10c846448486c2dcb1f6dc2552,0x516b6e621908c53d4272ba5eeb1f516dc256a6c,299073773552946,4673027711764,0xe8804f5d13f3ace087095,299073773554830,0x200d104f2e3d25c,0x81a15104f42c4fd7737079eac,0x110018acba8eb812c42677f,0x110018a09ec97547079,0xd68c89b08c7836e8d6dc026c,0xa09b330a973483e3ae77f,4673027711794,0x2818f6d66042b9b,299073773552536,4673027711758,0x7440c7b65d21c2c,0x741935031ed974870,73016057996,0x40193444280861c01,0x10064dc14240a038861c,0x110028442623525a4406a,0x3a1c8ca0a021849601917c7df16621,0x9416c42c0322fc56561,0x440062822188d496,0x44006282388612,3231826323,0x110071290882717f60afb22583,0x2200e252110504ce2fec156,299073773560968,0x201c8ca110a04b4547058058364af652947f962e6c921,0x11002b07d0594b8eed878,0x4009b705804a488f4ac27d785,0x201422125a3e30b4880b06ca4b1731cad8587e2a95b,0x201422125a2a382d2202c1b2947f962e661154bbc2bce762f7,0x8801422140968f8c2c020a58b9a52e3bba5,0x8800c504978c2c0a58b,0x440062824bc61605,0x440062824bc616,299073773560984,0x11007129088282671605,0x440062b6f18d6c9b724668ea0b,0x8800c505e2fbd6,0x8cecbbb96ff2cd1c559a65d3,4673027712270,0x2068805b04fab04241af29,0x110018a0946084815c,0x1e12900a0892521259052d8dd5,0x4400628251821205]
def lit31 : Array Nat := #[0x44006282518212,0x440062825182015c,0x40d100b609f5616080d8d29,0x3c2520140a449290193052d8dd5,76562886037997573,299073773585928,0x1034ad2900a05027d62587005,4673027712280,0x888a5226e40a05027d6247e62f7b1c0e7b49ebdbe848,0x88021244d8e34f2f8c9b05,26954587946,73016058004,299073773536790,0x200c9ae37289b902d9e23968047c2d8faae3dc,0x7a40d064d71b94240a0788255dd5,0x881242cab83a1,0x22088503cc04cc0242cab83,0x11001844281e218090165,4673027711512,73016057992,4673027712534,0x10341900a07895b705dd5,0x220050885b3d804864d186421af,73016058008,1140875906,0x80338a1da42892a0acb57e32,0x4401c508a77b55775a2183143a8d9c,0x74dd210563967a4982786de18e357,0x44030509ded55dd68860c594a36594905,0x4400628860c594d5,0x1006714277b485125415b2,0x110018a21831651c,0x440109d55dd68860cd943a64a68,0x9c8ce278282ab44a8253fd80485ea1b7531387ad2,0x88060a13aabbad10c1853fd94380485f328f329,0x11007142755775a218316d948daa65668,0x4401c509ded55dd68860c5b6500636a,0x4400628860c59429,0x4400628860c594,0x4400629076e9e3da0e,0x2200314c209d9fa7b556576a,0x80376bd2aa1f,0x748905e59cd87bcaacbec,0x44006288616e9ed5,0x9c4d35e01b1c,0x110018a7801f60d4e36a,0x110018a25413367804e,0xa28c84eb082f0d9f2558e627,0x1d2241e9e5dcd9587b8d5d66c,299073775174422,0x220031467f41095da14,70481115797426,4673027737100,0x9c8c668882f407e4be6a,0x8890748defdd155d8661e357,0x4448413a46f407e857955e661,0x11064084180e91bd01fa65265857955e6,76562886444814889,0x88904ab1d237bf74a1b21bacd2b0cc3ccbe357,0x741120950605af407e2d9950d86bd666c9a5,0x7419020950605af7e2d9950d86bd666,299073775175060,0x4400628861629,4673027737110]
def lit32 : Array Nat := #[0x13806178629d53992a890,87822972795136182,0x4029e293992a1545,1340072219208,0x2734da83a2a40a460e9f832fa30f6,0x13bc6169367036a13d074465c5206448c,0x4e79c814a22e5ab5745,0x2700c2f40da84f41197146052,20938628425,0x72609bc3307d8deb07706774b4e5230864,0x727868178fba5a72cc748c88bf0583,0x60737598eb2f4569,0x727868178ee6e969cb31d23222e583,0x143388df2609bc9b31a060faf1d8deb0701706774b4e598f297a148c,0x446f9304de4d98d0307d78ec6f58380b833ba5a72cc794ba19e852,0x402a40ef405324f19ddd588c,81791517,670330715981,9080302386924,5360289071894,363828105834335,0x8056411090864033562bae184ec,0x4e00a21210c1915c,563276508390380,0x805044083350cf05,87822977084884549,0x9c004218d7cb4c8a6deea929ed01710,0x34005081c7750115,343058504237830,0x79475e8174d991ef6b1,0x4b794c475e1b2a2262343691,0x115396a4f298d89ef0d2195119df5436,0x454e5a93ca6383627bc3486544677d50,0x6828221283953706c,0x1806b7356bf5ca9ef5f,0x577707098dc1e3406b7308984f4991dfbf5f8,0x68298422123204db90da6,0x989a92fb9c01,0x138028848c8136e426,0x4e00a2123204db90,5360289128716,0x4028212a18356953abee6,0x40282204a9068356,0x402a142204a90c31460d82c66,0x6849a905df90d29a901250cba992327,0x84306949ebd551432eb2311,0x1a0249484a9a197434a4c405c55,0x1a35598e9225480cba1a53525df01f12c9986c06e327,0x210c5263e28a345,0x6803c28221212a68a5c,0x1a00f0a85088484a9a,5236986710,0x12d4b04d3182611e90d55,0x1a0a0884aa4dc1826,0x9c0145a90952694abec078,0x138a407578292f8156d80d2803c85c,83754517636,9302643609746929,0x121291bf12b72f4f,0x206411093c32cbd3714e2c,0x143384d18b48df45c53442e,0x81904424f0cb2f4dc52c,0x100ac8221278c5a6,0x402b208849e316]
def lit33 : Array Nat := #[0xe411093c32ef0e27deb485409,0x84c3862349b98bc6a78b0af,0x3b2130f48fa870e15eec21bd311a92ff95ed,0xece411093c34933ea1c3857bb2f54,0x3b3f6411093c349622cd63e583,0x108843870af762c7cb36d28cf,0x103ec82214a693c34124c870e15eec,0x28678508878c938f5b851e3abe1641ca9ccbf297,0x40f8e270a110f0c1a64912f4387346e31,0xd007c111321c397078da563f2a7d0fb7328cf,0x1477c132035b2a7b488a7ceb52a6cdfc9,0x138028848c990e1c,0x4e00a212326438,0x3b2130f0d23e803dc21b14,0x207d904424f0d04932000f7086c,0x40f91dec3904424f0c64124c8003dc,0x767859072ffb93e9bc7ec,0x2700510f487a58f,343058504272272,0x4028260f5ce855a54,5360289129254,0x270051ca4d02997286c05c,83754517644,14290749655,0x402846e1100b53ccd5d6,111646484,0x400884b07982611e955,0x4028221205a9e5cf5826,0x3400116a40b8af3a2520272b55,83754517660,0x40088052c7989d6,1308664338,343058500602246,5360289071910,83754516748,21483569086806,0x315c7a0b058a54c097da3675e9bc3d0,5360289073542,0x2c374b3fa507a7994cbb772b9b,0x13984e62b8c4f36247e5e196788ce9eafa50,0x78447a34bccc13f6,0x315463c2bd3119d8eff486be4dfd2ae869721,0x250510954c622478137870446763bf267e90d7c9bfae34,0x4e395ddc5318c09abd3119d8efd086be4de80fe957021,0x91318889eae87ac36,0x271411110954c9b26feb8,0x4c448f833a00f55,83754516774,0x3430851489480fcaea6dd0,0x680a245290168f367afa55521,0x4249884f9255d09,0x1a00282211604054f9ea36e92f,83754516742,0x2714111122c080a8b83c1497d28edfa19,0x4e28222245aa04054e5895c1e0a4be9610feaabb,1308664324,0x100a0b55889e3d33a516,0x8086f28262278f4cd2b54919bf4b0afda18f26f,0x4043794131138f1e99d695aa48cdf34bd2c2bf6,0x4043795904c44e3c7a6695aa412337ec,0x4009889c68f4c52e,0x81f21bcac822146271e3d32b54,0x1d9fa26a5ef2594232b6721,0x1e84546f03f5219a5f6]
def lit34 : Array Nat := #[0x207c86f2b209889a47b987d397bc0233b2594232b67,0x3401f21bcac8222271e98c,0xb084c4432ea05dbbd52a56,0x427dfd4f5bdfe4ed,0x161088518865d7db904f5976ef54,83754518928,0x100a0b55878f7a5116f56,0x8054284c44d1ebef4a27ac11eb8782421,0x100a09868f5f5152a69eb047aa8d7e4fded,0x103e2a1422146278f6ae94,0x81f04c21feaea0119d8efc8323bf99d209f30f,0x81f42846ac0d321feae963f20c908efe65d74,335018075681,0x207c1308f7ba01190e7742b871af8ddc36f30f,0x103e08b5889e47bdc8b380464e939dd0e8b871afec377a5,0x40f8235d52d622791ef7748b358fc833fba0d7f6,0x15dd8e9dab916635f89,0x103e08d754b5889e47ba1feae9166b1f9067f74,1308664358,8492122188,809412580025471,20447880,70968854038,0x100205993098c90993c5ca16166d8b1a5,0x4e00a484b2b58,0x21208c908ac7c9b9b052f02f94f9ead456,83754558212,9350946194146665,0x52392d91bcaf172f4f,0x2700524620b2f4d8,0x27641208bdc671449e5ad6c,0x4e00a48c41756,0x7ec8219449e424354a9d89f739e0bae583,0x3b213857b51e4175f64625ff610f17a623ed,0x81f64131cfd4670af6a24f2132f0d46460d6c,343058670487960,0x729919c5127908146d6c,5360291726374,83754558224,1308664972,0x402821836a56f88c4a9d6,0x426398ca602166c6d67ab627ccc87,0x848236289927ab60d4bbec83,0x4e09054415bf9236b29,83754557720,0x232922ae71032e7abb55a4,0xa086e0ab6aa2c9b,0x2821a8618a264aab20c66f18735,1308664964,0x13a1424119c510c556fbcfaa0b35,20447890,0x3902b430cc461f4c4,0x201414d7d488ce8f5e60d56,0x726861952230fa6b2f,1308664600,20447884,74990966653870038,0x20053324f9af8d11ccea10096f0f61474,0x9c1208d109b3c3d8c16,0x270482329fa6aa38412cf,1308664088,0x42991948958f50804b787daa2fd474,0x13904653f6d5470599ee73b,0xc5b3c3ed517e73f]
def lit35 : Array Nat := #[20447876,0x40298429af8ca44bb73cc1a976cf6f56,0x5842686522b9f53d6bbb354a9e85db910,0x402a1426a49f35f19522a9e60d5474,20447896,0x138241186548aa7ad74,319498,0x407148419a3e98eac85ccc1d267b24bd2626c,18366096729,0x101c5210668fa63ab20cb624cc1d2a680fc589,0x101c5210669823450b8eb21d651065,6059045,0x2038a420cd306a468a171d,0x2d32864d02e8c389,0x7211af9056566f887c326168caad5d02e3e3877c6a0c87,0x142be4608334c02b37e2fe1930b46556ae817b11f1c3be350,0x80e262420cd30c1335234,0x2608330460b0ea83bb05,371796124420985,0x6803c7130419a608c161d4195489,0x4e00c106608c161d4147505,0x2018460b2b20353da55e193,0x1a00f0c11a230595902509d88ae6ab,0x50ce21cacebb1abe4,0x3401e08d5c828ea9efa961fb06d8deff719,0x6803c304688c1656406d6a3a92868c276,0x3401e08d48ac8284a122a19b91056197,0x3401e08d5cb20a3a92848ac83a78d,0xd0078608d5d9ab20a3a92848a866e4,0x1a00f046a4735052a587ec1b150cdb1bdfee197,301083035674529,0x4e00c106608c161d41954,0x2700608d1182c822cdd6c4276,0x9c008b2092b7909150cdc882b8d,0x1a007133041147022a69b,0x1380304183582305875065,0x6803c30419ac1643c425489,0x6803c30419a230595901b5f8868c254,0x13803041835823058750,4508103011056133,0x1f04688585494246fe6ab8d,0x98d2ca8ca69b,0x1f04688585496c4246fec1b8d,0x4e00c4841982161d,0x9820d22b04afb05,0x88348ac604afb,0x4e00c484198216,0x131210668f3641dfe4565a606d05,0x9c01820c73740da84f0925436,0xd007860833572ce6c0da12bdf254055954,0x2700608306e19b0368498af7c9501565,0x3401e08335766c0da12bdf25494057c548d,0xd003899834c0a02a69b,0x4e00c1060d39c33606d4278498af7c950,0xf8608d2cb68492a48a8dfd48d,0x3401e1823442b2d2da124a93d0ac3dd4,343702798018683,0x4e00c48418d48c201d,0xd007ce262420cd1e6d823080205,0x6803c30419ab9673424dbd494c17c050,0x7c11a0aa4a7b5846022a37f8d,343060815832584,0x2038a420cd300a613147ac3aafbd108949,0x13804841984158774436]
def lit36 : Array Nat := #[0xa051c010d940551dcc6,0x121c039e15573da1bb0fbe6,0x281470043650154773,0x4a21635e01323d436c37b9,90257870150877354,0x502a438021b02,0x16a401c80b1621f009c534cfea,0x4a68e0085cb2029d905581ac7731b6,0x90d4e15ab22dc3c78165,0x898c0217202c5e8c4b78dae08c69fb8f61decdf,0x44c6010b90548fccb17a312c2608c69fb8e4c,0x129a3802172c80a766a47e658b0589606b1dcc6,0x90d4e1178a2dc80b,0x4a68e0085cb2029d9a91f9962c162581ac773,0x121a9c1650ddd32c4fc9,22035612829804,0x281c0109e6d966eaf084,0xa0d487004279b659babc2,0x4e72800dda878d2aecf70eba05e776,0x168e0085c659962f45d5f12fec4,344306450465,0x42cb24fbec7be125,0x2f04fb90ab036ae4a6dcfbec7be1,0x2f3490432fb0642ac0daac33296f409,0x2f34724159d0cbec190adcc0daac2ba6793296f4,0x16929919c984c758dfd917c7de55e62309,0x5e7168e012094ea6465f6015a9851198574cf26,0xa432ba64691ef4,0x10025181a9494bce8277b,0xb6bce2d1c024129d4c837c65f601589fd4c288c46b615df8c,72622230135016575,0x1084f9258f6f6739,0xbd00c46835f,0xbc00420df104b2bf9b4,0x179c40084b86f8825957cafe6,0xb6bce2d1c024129d082b13fa9851188d733f,0x1b969669a02d7bebc3,0x9415cb0334b34d0172272bdf,0x1292084a981b55a59a71a611ef4,0x16d79c5a38048253a105627f530a2311acc5d61,0x2daf340241282643b730352928dccc41f5,0x94e2d1c024129d09530a2311acc,0x4a7168e01209473a12ad86,0x2e41daa3b244c62745f903cb4e96f,0x84e3e82f690b262745fcc5e18f277,0x5e0ac7041505c2ad880d59d26,0x2248b4b34e55016cb277,0x4a00251c132ab62035674,0x270426155c9ab28205f89217c99e6,0x111fa6d29a7c88f277,0x400942104c52ae41f,0x4009411fb09a4437d04c5e1e4b4b2af5b,0x10025042104c4816d32a80b6561,0x129c5a38048251ce84ab6,0xa19ce190f59854b,0x8507688e9340f90bf,51832210256905,0x140a3509c83b4474997704c,0x108558f7f112a62be7,0x10021054466f889531,0x100270415119be20695,0x94108093317e93101a7,0x5028e00d4251c12a,0xbc90517f8163d1b574]
def lit37 : Array Nat := #[0x21642ab2f4d2a63305abc9,0x179a3920a7441505592a7237318,0x400a2ff02d2a711,0x5e002722ff02c9533d234,5815998946836998,90251763588351748,0x190201091d3cdc2a07,0xc8100b0b1ed406433,0x2d48004a3802640f95169e0,0x17928e46d48004a38021fbbd30681f2a,0x320011d9c456d20,0x8011d9c4645b4,0xc800561d9c456,0x502a438009470c,0x3259a403b718eeea1f,0x40094704488384c56f71f7,0x952006a128e009100edc631,0x12a400d4251c139809100edc6,0x4a9003509470f3627301220,330923281458953,0x8459f4fdb0fd606c1bada505,0x17928e46d4801a84e0090af36531,0xbc9472390009c01215e6ca19b1a94270,0x140a90009c29f80ba90af3650cd8d5b13709,0x502a400251c29f8090af30cd86ac6,352569805251868,0x5e716920b441584c1a0197dc8557627cd26,0x5e71692094d105613068065f72155d89f34,0x169208af77309932339263d0637f5d645f1f709,0x5a3920a7702bd82dcc264c8cf6aec4a63d0637f66,0xa4115ec6531f1b4a5e709,0x41bff49de369485eeb7,0x5e4a68e00d4252876ab44c804,0x2804a50e479b09c9e1,0x141a902528406609,0xc8a0fd814c18ece23bc1,0x502a4380094320,352569805251852,0x16d79c5a38048252a8e79027c2b13f99fa4ea91ac6,0x1796d79c5a380482530ab441639e409f0aaec4c4fe6,0x2005b100df83e4c7d2c6c2bc6,0xbc94d1c0241294303b559b1cf204,0x64094a1daa052047646be1,0x28481294240088ee09b046,0x506a43825284801826,0x506a4380094a120060,5508903207060,0x272414ee057b05b984c9919ed5d894199a8dfd,0x2814700905002f457b33c118aa6,0x46c87586699f9d9eebdf,0x50282a0613262cb1255d79d8f26e,0x5028e482a3030462a6909,0x5079208a46c512c52575fbb0e761,0x5e473b490541831dcd869491b9c2df757ffeabf3,0x506a8304b1a774cceceb85fc99ce576f2af,0x140a380482a3a30462a,0x140a3920814c1185be6c,0x179a482186721563a57870a7f309,0x179208a4613a526178,0xbce2d1c9054606082ac2fefa4966,0x5028e0120a8e8c118,0x50280350a070c7d11c19916a,0xa05006a15065cbec5fc47066,0x2800150340c63df44478ecd3367b0eea]
def lit38 : Array Nat := #[90251763588432644,0x502a40a8313d63ab119a1516a,0x28152001506008eae6,0x506a4028313d63ab117d817b0eea,5508903207052,40837387154374,0x5028e002a08136aa6,1568353124798,0x1ad204c8758691bd517ebf3657539,6624218693034847,0x283d4615a40990eb16348c373251faa2fee,0x140a002a3a204c98a9a46,0x84e108c7f975e42fb5,0xa0114b9811736312bf3fb7575e42f,0x283c1518117397ed8c486afcdd7e49,0x4a002635b8409b58c486acdd29b,0x141e0a8c08b9cacfdb1890d5f9a4c2dfe,0xa050015040996d634a6e086c39ee,0x50a04b1a5361de93ba1b3025cabe4ee35b,0x500a812c69463a6c39e1deceb3149787eeca86cc096bb7b5,0x5028e002a3a204daa,6421733655695788,0x2f044090b2234a9e57e8c7e9b5,0x42c08986259539b2d967d2a0739,0x2500114e0ac72046163d986,0x507800a8204156160d5975,0xbc52e60442f4fccc7,0x1002a1c21f5851597f61a957fd,0x5028e002a08118515a6,0x140a3800a8e88136,0x100281c20415111a566,21676457578,0x5028e002a3a204,0x2805460408ab9c61bd86cd41733f,86076612610,0x2da90d8b724a6eca7e,0x5e5b5e6804a2306504c9c6186f7323d266,0x2d1c9193a24abd78f1abbb,0x17929a3804a231411c62a,0x10221ac1075845912d25390de1,0x230eb12272aacdb65,0x4e01288c5041debc6116691bb42d492539,0x179a39288c1168551de85a35f,0x4e01288c5041debc6116691bb42d3925,0x2f3470094462820ef5e30b42dca3b2d,0x11841d63556bbe2939,0x2daf21bda3804a23141077af185a16e,0xb49182704af0f998be363ef2b709,0x5a4a2306b04f185b841552d2e787ce1de62f25,0x94025118358275e30a2b70825a7,0x5a4a2306b04f1859d784155252d3d39,0x5e69288c1ac132f185b95d78f955252d,0x148c1b167441d62461557d4e565ef5f,0x52306c55041d6247885552529f539,0xbcd1832990eb0bbbe154a7d537ef5f,0x9486f68e01288c504ebc61456e585,0xbc9486f68e01288c50473af36,0xbc91825ac0f8221ebbd66fa05d774,0x5028e00d6231411c,0x44c672464e89372baaefc7b22f141c7df6544fbe01b,0x2f2460d3a33014ff899d4f645f2b7b1,0x1290ded1c025118a09c4cb267f9577e32f9ea4c8bc5071f7d9f18,90251763596707076,0xa054804460ca0fcaa70b3e35381bdf0756b03]
def lit39 : Array Nat := #[0x140a9003588c19401a9c,0xa0014fd4eecb43c048eacb3fe42be18e36366b9b3e0,0x502a400d623065006a,0x16a488cb00561181bdc99a3b37ed57a77221f,0x5a90088c5005671607037be56a90e0,0x502a400d623065005c,0xc8020a7df25,5508903207700,0xa540ca6edddebfb09,0x28239d232819427a6ed44866baf78f9cdebbbf8,0xa540cafcd376eef09,0x140a4a2306a3012a,0x1c87544fcf7acdb5565,0x50286a22ff90eedc64cea6fcfcf33f25,0x502804a2306a3a132db809,0x252436294d488b2cbd2556e,0x281491835184d5a22cc283c79e3c70d65,0x252436294d488b24eeacbee,0x14738c53808c1ea4b29e33f2a7e99139,0x5029288c1a8c04617f63cf0d3d49,0x140a3804a2328e84db8,0x2dad1c91944cc1b113769c3659bafcfc72b709,0x5028e01288ca3a136,0x30318f59144478eceb,0x2f00944654e1e4088b0887aef556e,0x1428c161e3fc9b1ec,90251763596708356,89431157246958,86076612620,0xbc432fc670b109,0x2f2500944428254362a81e6,0x2f250094442826550d8aa07,0x5e4a6804a2214132a86,0x17802274461bdd1298f6134366,0x17929a3804a221412a,0x17802197e23f1983809,0x2408b0d2b7d0d465a42f85cd,0x205822c4a5a720f7,0x250045822d30efc662e,0x1788b2058660f615e0f3,0xbc011608b703bf198f92d,0x1280214116e06d9c,0x283c458202adc0efc6a1,0x5e220049e99a1a7,0x201102c33837bb92670bf,0x4a008b205943e33859f04998bcf6e,0x50280214116e06,0x5e0088075645910d71674cd2d65,0x17a223c6045754d0d51de99a5a1a7,0x3110a78c16a0ab2286ecc38b37685b0bfa9,0x2f01110a083ab2686ece5ca3bcd2d,0x2f115a3b82ceae7d9a52cdf65,0x120156ba17e40f31,0x102223c6d4170591437651b99be3ef,0x120156bbe293d3195,0x2501110a08b2686ece5ca3bcd,0x2521bc0888504593437672e,0x1008b16e16504c61ee40f,0x9c01164c88fe0591784d5941553ef98911e17e817,0x9470111164c88ffc60591784d5941552d3d3195,0x80458b22f2f01ac2ca098869c6fe817,0x4a380888b26447fe302c8bcbc26b0b282aa5a7b0af31,0x94701111608b72f03bf4d61c51d9f9552d,0x2da4568eaceaa1fe1361beb3f2aa62f0f65]
def lit40 : Array Nat := #[0x6a0b64168bae9b1b456a59be817,0x8153816c82d1750dfe9b1b4553ff52cdf,0x102a7021905bae9b19deda2a9ffa9,0x8153816d2ab45d74d82a40f,0x81954e04320b5dd71d2c836ded,0x803b93153810c82ca53b9178,0x4a018a9c086416c1,0x2500c5520f702190,0x225411ca69dc28fb0ffa509,0x484051c84a9c0b4053978ee147d,0x484051c84a9c0863b382c33ce5e3b8,0x9411ca6af7f06964be2a40f,0x5c08e4ec1458a032b9ddcb4f0bca1240bbd95,0x211ca69c8b16c969e169794264cf7b303,0x253811cbc760995ceefb30b4bca1240bbd,0x2554e05a1cbc760995ceefb30b4bca1240b,0x1282394d415ef9d830169e97964be40f,0x128012a70219a78e,0x4405394d007bec012013,0x22540a729a83770a003c95f6009,0x24202889546b810c829cb8a6a0dd0f7e142d7d,0x24202889546b810c76719058679cb8c89a83743df8,5085314851230,0x102ad96e024126c304f,0x8953816cb71b2704cd1c6f63b7cd0d99dde4,0x22551ae05b34b70fa704cd1c76f9a1b315,0x4840c04aa35c08668e56e0e09,0x12103051c84aa35c08668e56e0e,4549888187442441,0x4840c147212a8d70219a395b8,0x90e4268d2eaed46c65a3,0x2564204334b60aeace,0x121c84d36683c6b60aeafecd,79458044550,0x428177e8ebc2dce,0x2500c54e04ca01f790,79458044574,0x12956a0996043e3974ebaf641928e2,0x94054e04ca01f590f8e,0x55426de1255fac925a8252cdf,0x84cbc2c8bd40acfd2ce80f,0xaa84dac73e1255fac82496a0b3be4,0xaad4132b1cf85904945ea22d8141,0x155702639a52b9aa37bba2d914761a7,0x2aa3b538132b1cf8b559051ba2ddd16c0a7fe4,0x4a02a7026559045bba8b6,0x4059788157eb5dd3a32cd17f0e741,5862452685247,0x7009b5240f53fe2b267653a7de33f26fa9,0x20611ae04cbc2487d708f4bfb40f9ea55e1ce9ff15,0x940551ae04cab208a23d155e2,0x128062a8d7026559045,0x128062a8d70265590,0x2504ca92afd65124e0d9a82e441,0x2509538132aca249c37b0d99ddf6,1241531946,0x155c98991a64225ff36d001f5d3aed8968c82d,0x5546d1a174e81f5d20f52,0xaae4c4c8d348844bd17e6da003eba740fd8968c8,0x55726264fff320bae483cec72af2d,0xb31c65d5cc94e79fdd3772b7,83323242158723141,0x23b93031d248e8d8a11f1eaf8e8,0x33037d423ec993b937cd3e4470d]
def lit41 : Array Nat := #[0x803b93034cf48837f45871626f13fb1423e,0x128010c98e91d111ba84289e8524fb89be8,0x8180864c73d21dcd865542e33e44fd42121378f1c97660,0x9400860d31cf1dce474586546446f13f508a1493ee26f,0x940187ff9a44148d,0x4a00430698e79019508a12d,0x203821dce91019c5b589bd8a10baeb0671f1807e0,0x40701d43be431d220338b6b137b142285768,0x204c73d230a85c8513ae8f1e17660,0x9401834cf2041e8f1f6434807307,0x4a00460699e408,325460141172624,0x1c321027498e91a53e,0x2218302878d42128143e1ef,0x7210c9a468875b123d5c1c2773,0x9400860d33cd10eac291eae0,0x12801181a67882d7561,0x9403060cf0c9140a9f5d04960,0x4a00460699e20b68,0x10041a6381684811,0x701026469421d5760,0xb48864cb525f0d3999dcc36eb9b,0x2d3864219337333443ac97c34e66773,0x2d38642193234d2344507be2733,325460141172616,0x94008c6930cb8a6a0d14b044b23,0x4a00460699ea0b60,83317796140197933,0x103210c1a669c5d454c726261,0x4a00460699ea20,325460141172648,5085314705822,0xe4c1872c4254e3ff23791d1f3157a657b4a8,0x4079c9830fff32c416a54e54f1ff91bc9bd0,0x4a0043349968082d9538ca7ee96861,5085314705800,0x202ab864c1834cb294dc89049b2845,0x405a70c8c18e5a242c8338f8c36f03f512,0x40c3260c1a6594a6e44808de8,43075907455972,0x203b1cb39120b23c7852548c5f4293715,0x2d3b1cb285d43e3e7,0x101d8e59c89089bd8b23c7852550552,0x10309d60c18e594a6e44809bcaf61ef,0x81b392b9a4a2a7a80b,0x12103079c98306996710,0x1c8433698e59c89a75154986c85,9393989029092,0x8d128910cd7969eb,0x4a00460699d5261,0x4a00460699d52,0x1280091a658668312d,5085314705832,79458042278,0x908180ee460c14880c88dfc228,0x23a60c120428ddb4e957cafd752,0x287709020e4afbd5e0,0x80e03a8771183060a440845,0x40425920d5448a5756f1f,0x80e060522162c906aa2470f8e0,0xce99037212162470d8d74c7e38385,0x10169c07674c1829104989fd8b241aa85cf48e,5207669879382370,0xc90efddf880f277]
def lit42 : Array Nat := #[0x10a42144a260877eefc58bfdbd,0x9400524888fec2144a26029877eed6a81fe,0x128009e91050bd8b242891a7eee8960,0x4a01830609e408512,0x80e0605220338b6a41aa8ba7175e0,0xe03b3a640dc8480cdac4fc83550f4e0d85,0x101c07674c18291019c5b589f906aa173cf574e,0x1d822208fb92fd0ef15,0x1408524cff56979f76262,0x85264f8fd0efdd89bd,0x2420603a13b04f48810a4bdd76eea0,0x40c0742790214bba0d2515,0x422140d34fc17c3de497c9,0x401d81b909e40850f6ee837e62488f307,0x108853e626c591e937bd,0x401d81b909e40850f6ee837e89a929,0x10301d9d81b909e40850f6ee837e,325460141138952,0x808474add40ebe7,0x4840474460c18241c7145,0xa3bcc663848589ad498c511715,0x4051de6331c24326c4d4b7e7093ea603188907117,0x987ff0b26c444027e280b,0x12100c18241cb15d50e127d4c45e0,5085314705296,0xbc99a0491dffc1115,0x2500268a1091dfc45662,0x110cd3609a0520e83852d535f09543e6cf,0x2008669b04d0290741c296a9af8224b2aa1f,0x2500219a6c148d10740bfb48d6c,0x128010c18279a20e81235,0xf0128950b37,0x4409a2204add6d0be364dbc7fc,0x5e440a4688812b1e3e71f29,0x2a2f2218148d11070a10d2ada17c6c9bed,0x2019ea148440843a2543667af,0x80a33a219ea305234441c28434b56b68,0x128011819e20e812,0x94008c0cf1004f80c68,0x110c19a2203111ed,0x128010c1827815420e257d,0x94009a354223297,0x4a0046067883a0,0x169c043267409a38352,0x88121341af1ff129,0x7010c81b909a2034c6875ed,1175244199522,0x440909a0d3d5d042f29,0x2ab86421903721344069eacc68,1319738047725,0x9080f34a10706b26fc66998fe2524a4eee3cfc9,0x10024608e5931f0c4e9271fb1,7216848270257395,0x205c9898be04ecf7,9047481981496147,0x24200860c13cd107069888f86274929,325460141138446,0x1014443060a4688bbc4a029,0x4a004306688b84528384efe9ebfd,275689640573,0x4a00cd240520449528385b4c4e71b,0x128010c18291a22e114a0,0x4a0043060a4688b8452,0x405110c19e688b8c6029]
def lit43 : Array Nat := #[0x4a00419e69422e11e8c606dfd,0x4a00430679a22e11e8c60,0x9840694989c57e2a702988cd91ef9b,0x2420288860cd11778621a7ab29,5085314705288,325460141139086,0x15179054d4148e3efa7,0x48545e4433d460551c714d414aef20,5085314705298,0x94018128e315071b,0x128033d740865471418a8,0x1693340815c4c4e8894c5fca71b,0x5e4430269c534c4e884494c4ec6be529,0x2f26680ae29a2325f7d,325460141138848,8083649335684200,5085314705294,0xb499a02a8e374471b,0x2500602878d44d41ba1ee71f7d,0x1ba23d58d8cd5e017bd,0x4a004634050f1a8e29a83743de2,79458042270,0x12800884125935522,0x2004b106c38ffa0728b53,0x211095343153fe2af37a9,0x4c096212a71ff4314af69288c3ed,72748969995305998,0x204eb061fff6096210,0x1032e02588953c7fd44a468,0x4a00430609621a392,0x4010246599be0af9f,79458042248,0xaaf0304b27ddb4e95bacbd2,72483130965528645,0x1010b453efe07ae8,0x101e06096b0e48b65fe7db29,0x405a70e0609689049b1439235fd,0x809932304b44858b270f8d22d97f9ab20e3ae38329,0x10169c0c991825a243c49b1654392,0x1336096406526d543bf63ee57b35ad,0x405a703264609689019f12625f6ab2a173ce,0x2144a2512cdff9ddbd,0x21452223f51289f99bec8349bd6c3dcbcf26f,0x1280d3609672242c52ee92fd,0x2500669b04b39120a1752ee92,0x80b392b9bd7cc930f,0x803bb04b392223f95cd53a3d25fbe6b64,0x2145e2b67dd89bd,0x803b03b04b3914888fe57354e8f7c497ef9ad,0x4a018306096710,0x5e4433409c68e4b54eff4b0ff31bb0efc,0x4033d7609641da5ab630d03b37d,0x407910cf5d360965fdb8d1c83b4b56c29,0x2d2f2219a04e340a725ab627afc617d,0x1280134096694a14acf24,0x1c82894492a7e2e9e8,0x9400860c12ce34725627afc,325460141073580,5085314704274,0x128010c81d3609689aa13d,0x48424608e66d989c94f1b7,79458042254,0x1004d0259a50a4bcb24,0x405110cd9689abbc4ac6129]
def lit44 : Array Nat := #[0xd4a7896952258b025aeac49e017,0x2004259ab52933423b2d2a86476,0x100212cd5a8e52e66853de1e8a11,0x100212c30e526853de1e8a,0x84a605acbb499cb36720179d3edc6c3be2,0x40084b1a756a394e309a159516712f,1074284428,0x4005b264a4a411435a7949c1a6,0x8013d72042436c1ef3edc454b,0x1002b96206d95d7c529fcd59d1,0x10027ae41621219937b07bf662,0x10027acb9058848651,0x40084790588486ad,0x40084790588486,281617218232850,0x400ac3929620e1a6,0x1020b8aa9621af0e1b6912518dce2,0x1002b2e41621a38651,0x91e1cea95f669a6b3dec5c,0x1002b2e41621a386,4400269034888,0x40084b904f58eacb520d1b8,0x82a7ada52817bc7d876ba3,281617218233478,4400269034898,72094007867573094,0x200423d52d0b11c308b26f8,0x400847905860d,0x40b8b1652c5a70dec6505ab9de66,4400269034886,68754203670,69001350525,0x1002a2ea8e656b61b34356575ed30b7d1,0x1002b2ea8f4e0c9b2b436c91cab30e769,17601076135505,0x400ac2903d399462de9f48,68754203654,0x4231b2e28f4e651b3e12bc34c3dc8,1074284432,0x108e4a51618879da45f66,0x84713057ac29448622b6a,0x100211e592188517d,72094008266033233,0x10027ac294486a1234,281617219789192,0x4a5066a44b716f66,0x400847964867d,4400269059206,0x2102bc7332528b24408ec59bd902790ce2,0x400ae586516f5af1476d95e1ccfe641,0x10027acb94592c08517d,0x10027ae5164b02364ddc83e53eeefb9,0x10027acb94592c0851,0x829494328a5a1f341,0x332528e60ce88968f1e2,0x10006c29459cc08793178d4e61e3d0a4dea,0x10027acb94592c08,0x1051264a5164a14b674462,0x400512cb8a51649cc2171446a,68754204050,0x182e3914d6e641eeef41,0xc0b1c6b2a749,0x1296388199665a3953cafcbaebbb7d,0xc0528b1c40ccb3873c2ddd76]
def lit45 : Array Nat := #[0x9c4368c95775661a6a56dc,0x682963886d18d52aeea5a766198dd378,0x400acb9458e206,0x2b11e6d2b77566db3bd7be5d7,0x81050528b1c479b48baacbea,0x40828b8a516388f30da4575e3737d,72105071971895377,0x12929458e2044b62,0xd4d8525287105a5d7619a86aa5,0x9cac73c8d8e64dd1,0x9c478eb62cef4d4b3b36dc,0x1002b0e4a4a5163882d759aa,281660437390216,4400269058474,0x4012e11dd0b2cf4,68754204038,4505875517170241,0x40b0a516386c712c3f85417347,17601076238946,68754204074,1074284438,0x200541ccccd7ca50ecd206,0x80159325287a73288e690a37c34,2226612212551,0x846345c51e9c19365d88c0d503f0e7597dca7fdc,9960083962,0x846345c5287a7064d946cfb2afc8e5c3835873acbdcb9,4297137745,0x8013d614a1e96e934760db02ee48,1074284422,16785694,0x1002112e56167e35af10bfa1c,0x100211231859f8d6bc42fe8,0x8010892063040cb03,0x80108920518c2cfc6a2d78,0x2004224814630b3f1a8b5,0x4008449028c63746d28,0x100211240a318dd1b4,0x100211240a318206,6610799364533,0x4008449028c608,8970039977349,2772910699,0x42311da9124483de814d245826f1b8,0x1e91da912448ad5ddb04deccb,4400265888396,0x400844902981b8,0x605db98d6e06e0ee84d28cb295fb5,0x2040ba806b0120671964474,281617016858118,4400265888408,281617016857016,0x40818d61a32c8499ef4,4400265888390,68754154506,0x1087414491242b6219c837a591b8,0x1087414491211ba12f73035367d09bcd46,1074283664,413711565410,0xc02489290af19caf46a246f2ff718,68754154246,0x605d3328dc16af324807c35f4a9b7,0x3054892246651b8384cc128fcd268,17601063491621]
def lit46 : Array Nat := #[68754154264,4400265872028,68754154250,0x8554ec6e1d1ab868b,1074283660,0x408049125d532a1c2866f581a86a,0x81009224baa5ce15137606,0x302eb91b82d5d27e481ecdf,0x302ea9833bf2ceb,0x605d52e9972370675809a5c126e62,0x4081754b9c2a3706f675809a5c2a,0x8102edce46e0d2e06a95749,1074283672,68754153898,1074283654,0x180491754999db04746925,1074283690,16785682,0x270cdae31ecfbec2be7,0x40601d55059114e32219c86dd6d7146e930afa5,0x325510690e12c97d35a,0x15510e8981b25c4d243879f8d111,0xc0aa21d164c0d92436b81242f4d243879f8,0x60551243aa322c981b24348f1b627ee681a3,0x101453864878ffc72ba3,0x80c0623aaa0a248754644c0d921a478db13f734,0x609197e304a6ed366c2c6ff9,0x2030188eaa828921d5191303648691e36c4fdc,27609448239605,0x2249544e2306910219b4d6857425,0x10084c8b261446220457a,0x40084a8c89819c,0x6012439031c460cda6984c86bc7425,0x10021103181886ba,0x4008440c60621a,0x30548910ce4c066fe,17199026565,4400265348614,0x3060b2c327709fb4,0x27a6612ac3f26cd37727ff9,0x180490f4ea982664593184aad5e8598cba63dc,68754146072,0x202623b21c64540ce111377992fa8dda,0x30229c60c8ce79f04a07ce64567d4a,0x55514e191be4afbc9f8,0x4060311d5512438c8ac19c23c51b8dbfe25,4400265347484,0x1e99087546e9e5a29757a22b25f,0x100211030620a7d65,0x100211030621a2b8,0x4008440c18868a,0x2026324590dd10d4bdd678,0x89245608fc44b362a77f,0x2024267441ab1bc560518f34739,0x1011d12429322b06e881168d58de59b15,281616982237722,4400265347464,68754146054,0x56ee0b210994612a440a31f65a,0x9e989b3c2556aff273d8537727f,0xaddc2051243aa32cc2548,1074283532,4400265396634,0x848a71cb1ec8606f9c20184c4ba3]
def lit47 : Array Nat := #[0x3f44f6b34d859ef277,4400265396642,68754146822,283678903296688,275016587901,1074283546,1074283554,16785680,0x603941a8b1caf53fe71bb5,0x85210949ca0d5b46963947fe46f26ff1e88,0x840a249cb26f85,0x840b210949ca0d5b46963947fe46f26f21a,1074282892,0x10816421293941b2a08ad6aa,0x2102c8425272836544094456952dd5a,0x40514e506196d4fffc7ef72a,0x4e19c4935f5e14b70c7,0x13866d71986c312be7,0x2aa70ce249afac31f8,16785670,0x1d885420c2a8e856058,0x10191420c68ae8462,0x484a4868a15b2864deb9b,0x80c84241933ab45752ff1581a139,0x1019084a5420c99a2a81581,0x407a60319084a5423c3266b42a84d15,0x843bb1e9ca60418551d3287fd8,281616848104744,0x2048728438d533489f,68754113306,0xc03a728abfc9c4cf9c094961862,0x180e5157fe44b892c2cefed,0xc074ce04b0230bfb1,0x1807554490e506447eabfbdcbc71326fb470258,0x203018a29ca11e4df44b89322cefb1,0x2030188eaa8921ca11e389937c36fd2825,0x101e980c6a443942356a983cf9201f2ba,0x80f4c0623aab5224872847912f71326fb4,1074283020,4400263309976,0x762139422e99a204af1e9a4462,68754114228,1074283034,0x1394f1c4e7e71862,0xc08a728478e273f0dbdc0965fd49312d2a53998,1074283060,0x20408a70cddf049ac99e6,16785672,262276,0x27774225904a986628fd0d,0x262c8250cc507d72cfa4ef2,0x4008c690790494a986628,0x8063477741e41c51960689f19,0x100231a41e41252a6198,0x4008c690790494a986,0x2118d1ddc56259241c5899b09562819,0x4a4c5904a9a22ec501af2cfc31f2,0x200463513c94492953612aa77ed628,0x2018d0ab9361da89f8639fdc767307,0x80118d44f25124a54d84aa9dfb58,0x4008c69079289252a6,0x6270663f5e621fb7040f,0xd4d0ac4e6294331fb906dde78621e62fdb8,0x131a15896417314a198fdc836fbaf313fe18879edf6]
def lit48 : Array Nat := #[0x8856123c168a3e4c320b4466ac61d60f13f81,0x120a3f38d5accb15b9,0x241dbc429cc12782e3451f26191905a2fd,0x440b4986416c12d3a09b3cc,0x138810a49e638b86416,0x8294e60948322809f7d2bf5b16aa63da,0x20a214e6093cc71e0c8b3a033295ffd,0x27677864582275b815cc,0x4e204292798e2e190,0xc893f81c1ed,0x138810a49e638b86,0x4e204292798e2e,0x1b08352b04829551f36590,5071299151161894,0x138810a49e6381a8,0x120d414429cc12e3451f3633218666,0x4e204292798e06,0x4e2042b8d144ccaa5d53bac1e8,343601851262520,0x88101320350afb316e9f515,0x2408905d013203511a62ca2a1b,0x120d447120ba02e9901a8658d316,0x4e1020101a857d988a7bd26259b,0x4e3b788e2410080d446988af7f,0x139808031164bf027af69,0x4e204292600ba6406a0c,0xd840404c37c627e95181a,0x8400d42c0ec726e4c4b6001,0x6c20d429502e9901a8f884f56,0x9c20400c227b3b17b,0x138810a49802e9901a8,0x82be94e2523c04c30ce9e1cefb716b5a,0x1b034144292782026406193168b4,0x13b3c8100624fc85f02629b7,0xc81006450262715,0x4ecf2040203262d124fc76e42f811131,0x6c3b38853893c10132030c98b28c4ca3b721790deb5a,0x6a5c7820103168a360,0x210130cb35d2b30f715,0x6c20d43414429279802e40619316,0x10528018c4af8eccfce7df89a,0x828853c00c622cecca57c0ae3b33f39f7e2,5493263258347423,0x43414429e006311675363af3295f8b4,0x19177610062688c45a36981,0x6ca929c4a45dd8404c318029ab22295f899635a,0x843188b0409cb6e1ab2de9,0x4e204292798b9018c,0x4e0d280ba61ba6e605b4,0x360400c9ebf26e60f558b62019d,0x210032420383187,0x6c080406487d562d8be01,0x8405d30c908482fcd3f187,0x138829802e9901864856,0x13820064f5f937263008d880c459b,0x138810a49e62e406,0x3606950ff782010a97504c5a2a34,0x6a5c080417504c8a88d15,0x6c0da929c78295010a97504c58f37124fe8,0x6c350d10a71e6029502e42a5d41316,0x13aa5c48295010a904c45f58d66bc97e2,0x138810a49e62e40c,1133923277313,0x360405d35482c47315181a]
def lit49 : Array Nat := #[0x6c20d429502e990a8f50487d56,0x4e204292798b90,343601851262510,0x2e25f04ccffb43664a3,0x4811c48203658c190,19808799631910,0x138810c18f55414efa7,0x13881020363061da0e7a4f4c705a015551,0x9c40980406c60c3b41c969fa4f4c705a01,0x271020406c60dba7afa7,0x4e204c127820363061dca8,0x4e2720404594c62aff,0x489008861d69086b27b70d9abef4,0x120e2720404430ee4b0769086b33409d1ee1b331,0x9c408548101b4460c3a32d210d666,0x138810a91e080da23061d19d1,0x138811c49e080d8c1866001,0x1388080d8cdd198326e4c480e73751,0x361010066e8cc19373ea6273759ed,0x138811c48200c1b219583c172623b74f7c21c3372ab,0x4e204292798306,0x220455f03658ca975050,0x84064b07a244c66,0x2f0406c82d00d12382b2751,0x420104068c1e1,0x9c408548f052a06d154ba7a831371dd1,283480951898,343601851262476,0x36106a76f73049e080d9621806a3e,0x1388d949e080d8866601a8,0x6e42601867e99a,0x1782036588601867e,0x36106a767080590c9b9990cdc193fde6,0x4e236527820368884b46,0x840311c26af918e37f,0x2f0406cb20c470982a416be,0x9c4c201081a1e7e469f,0x4e26f0406cb20c479909317c1520c4dda,5368778925976,0x8289b29789e6db7146b9045016a8,0x20a215b292eefc4f36db8a35c800afeda,0x1381442b6527bc594c1ae,0x4830659002db4b304f,0x2408e6090a8dbccc51b6590,0x24098162cc1824f48fefa7,343601851261702,0x4e05a9d9f169fd6584fd4baa775839ccee,0x138144d9f169fd6584f998b52ea9dd0,5368778925964,0x41443cd80da427a4071ae4501d1,0x1b0144c0f3709f01b4856067a4071ae,0x361180dbfa661b681a,0x70b91bffc4079865a066593be8,0x2710261e236f3cdc27c06d215818dfcf480f3153c6,83887170718,0xd841a8294e6094833472b575dd8ec7de53e623c936e,0x240682be94948304d2d5e3ef29f311fe84a6cc1f8,0x271026ca460cc347330fd8001399d1317,0x44c6118ac4e6129bb008d7,0x414a917771f794fa681ba93fed81,0x24068288524304d1cc7de53e58b4d98781ba0293f59e1,0x4e204292198d101,0x4e204292198d1,0x120a724198ea0665f8cf315edad31]
def lit50 : Array Nat := #[0x480d3b7d494e48330140ccbe3c679a5dd31e447ad15,0x24069dbea4a71290660281997c793acf34bba63f1488e42ffd,0x4e204292198e10,159145659368,0x898248c1313f49b98fe10e1ff,0x50de2158248dd41e65ab13f399a4dd03e0674d,5756532357483431,0x286f10ac1246ea0f07724dd589f9ccee,0x4871283299aded,0x286f10ac1246ea0f324dd589f9ccd03e3a3,4983854949875601,0x9086f10a73049246ea0e34f324dfd,0x1390de2158248dd41c79926b23c746733,343601851164216,0x6ca948c2d182800427531f1aa1b,0x2305d4004e83cd91e65b,0x1b0428efee24929b3182ea0010,0x90301b18fd1eecf351,0x2cbf490a00103e223cf,0x4e2197e92140026ccb4ec81f,0xd8438918b07182ea003299c931ed,0x138811c492460a5600329969,0x1210de2158248dd4000ee49be18fc7e68f7d5,0x4e2060324f798fc366f1f,0x4e20429246ea000753717c31f888fcf4,0x9c40852433081f,0x1388292320ca67ced,5368778924440,0x8856cb8918b271bc5a,0x4428eff848929b31bc486e623810,83887170694,87962073917363256,0x138429c48ca904295eb4509d8808d,0x4e20429263450,0x4e20429263478,21475115702481,0x1b0341442a4315ff52ead5d042810,83887170712,1310737042,0x24085281013c659079f0c,0x901a214a0404f19641e74,369580161631012,0xd4b85cf092a71ff40032d59065a3,0x88e173d408659000c,0x2e173d4086584400,0x6c20d434144294606590,0x2408a2fec61dca6,83887171078,0x2539828c04869e1f9cc92d51ee2a1efe1,0x150232457dc47331581,0x4e21f4a518a90d0c916b59d,0x138810a610d0c916b5,0x138810a610e0c916,0x139f4a714625af578648afb45b5,0x4e204298438324,0x580a84343003e62f6141e1,0x2fa560a05421a488aeac098bd84fbeb07,0x17d50c88555fe7af,0xbe94e60a05550869e45222ab3ab8b027b761,0x110a730502aa8434f005e677c5222ab3ab18fc581,0x138810a610e0c9115,0x5f4a53c319075aafb,0x4e204298438316,343601852780044]
def lit51 : Array Nat := #[0x1688584782c772d01,5654305714,0xd841ab414aa1a10b08f058ef227f96,5368778949688,0x415f4a71462aa1000cd3c58b4b472b7c55961,0x4e20429840cd16,0x415f4a51800cf114fbe3b3fd,343601852777268,0xbea817404cb56968cd46b83,0x11140ba400316ad919dec4f15,0x90228175520018b5ac8a1b,0x90238a05d157ea4003245689a6d64,0xbeb8a05500f16c4d2cef155981,0x2238a05520018b16c4d36acef1559,0x88e28175520018b16c4d36acef15,0x1702a9000c1dbb20c2560734759,0x5f5409000c5881e6c7,0x12047140ba2afd542001922b16c43b769b5,0x445024003165d,0x1b083510a71460295eaa40031956,0x6a5ca8032351446b5e63eedad2f2f,0x6c10a7140aa00c01658d4511b5,5368778949644,0x2710528d3080042c775b4,0x361d9d40900136f92bbeac772d15,0x151a090008562d91093d,0x151a09000858ee5a1382cd701,0x111409000856910966bc6dc80e69f,5368778949654,0x361d9d40900136f92ba23eac7715,83887171088,5966327966223844,0x54c8b51eecef3d,0x9d4a4aa003a114dce46799d,0x495400297b8ca27dd3198e2c127ca9ff,37105013882825,0x9d4a4aa0052106cbdfe467947ba89d23fbabff,0x275292a800e9694845370df8e7e46,0x1002356b36f577e667e1,0x495400a42e8d615acd8971ddbd55877a7fdd577f2ffe1,0x5402c4c369ff75a1787b05d0c657fe5,0x15000beb189715530da7fdd68445e1ec17,0x4ea525500290837e3985f96b342585e4c36bff,0x4008d52aed66dec67ccce5a7e1,0x275292a800e9484ca1bf1cb59a12c2f259b,0x275292a801484ca1bf1cd412c2f25a7e1,0x4071a18eb933c7c6c17,0x100a4ff70ad38debc3ced6bbfa18ebbafe4fe4cfe5,0x13a9495400a420df8e617e5acd096179251bc3ced6bff,0x13a949540074a42650df8e6a096179,0x16d5008975251b05c1261bf,0xb6c77d402c625c555d6844794946c17,0xb68052174b2f3fdc2b4e37ac2cd75e3aefe8444ed7cac13,0xb6c77d400a425979fee15ab18971bd556166baf1d77eeb422276be5,0x92a8005f58c4b8aa9ebad088bc3d0b6c17,0x1256d8efa801485f08dd65e7fb851d7b56312e37aaac2cd73d75a111,0x13a949540074b4a42650df8e6a0961,0x1b1b63bea00530b6312e2aa23caeb42f27,0x4e25500290924e564e9573fdc2fcb512137aaa2276be575,0x4e25500290be493985f96b362426f55444ed69ffe5,0x1255000beb189715511787a7fd0a6eb42c17,0x34a4adaa005217c730ad58e6b884aac67c453fe71775,0x4ea525500290be39851d7b59a12ab19f7911,0x24aa0052174d2ca1a6a7fbf96b3625c776f5e7865feeaf27]
def lit52 : Array Nat := #[0x9440430021971aeef4d248cc67d4,0x251010c00866ef4123c7f16924643d719f5ebc8b6739,0x4a20218048f4432e35dde824e19,0x4a20219c4048f44316b8d777a,0x480803167b2583824ce7c9a3fec99ec4e,0x144d80664ac741559860932d3cce4ea7ddad36,0x513601992b1d055661824cb4e8b3393a9f76b4,0x480123375055661824cb4e8b30e0cb9ee4ea7dda,0x12880860123167b7505519,0x251010c00865caa8f7b51b9ceae9ce,0x4a202e06710123d10c5ae35dd,0x4a08600431e1925f83d6d7472428bb934c901,0x4a20218010c7864943d6d7472428bb934,0x4600c2939910a792c17,0x944184c600430e3ed207320e808f1f2,0x9440430021971c7ce40e67641d01,0x24040184ad1ce88e9fff2,0x251010c00865c71f0f59dd1c90a2ee4,0x56401097ab19d99a64717e74,4517451521387767,0x24040188491e066f07525172,0x4031081992574b9e42b,0x15900c4275a64ceca78cfcaa2991d3ee437,0x4a20200431e390399d81691d01,0x90100612fcd207303e48ba8e9ffd172,0x25101007a218f12fc1eb3ba392181,0x4a2021803d10cb8e3e1eb3ba3921,0x1284f8e690b9314595a993fa38f2,0x251010c00862d71c7ce42c6264,0x12964010cf8e690b93145653e464795a9,0x128808600f44316b8e3e1eb3ba39,0x42309d030021971a82fcd1488ecb29a1c87264db2,0x21184e818010cb8d417e68a5b4476594d0e4272b936,0x1282e06004316b8d417e39b44765964,0xca1f091f9435af6f4,0x10103e60dadef9a11469c0f992ebd7b719f49cd01,0x10a50e00860dadef9a40451a702a7923f3021af2,0x25101703007a218b5c6a71f3ba,40699693542171,0x251017030022bfcc59e35056d714390d,0x100950e9cb19dc5f96b4,0x4800cf907158f364d3aa6ff6,0x56401ff20e659a9bf91,0x4800c41c1c1e4d3ae6a6fd157765cf,0x120010c25f90e9c39563d8cd3b8bf39449da,0x804b63033079dc5665a7df4,0x4818033e41cd1477baa6ff6,0x240c020e68baa6fd1fe5cf,0x2404c6b18010c25f90e9c39563d8cd307f27717e72,0x90131ac600432e78d497e43a70e558f6334c1fc21,0x94405c0c008aff316b8d46497a71439,0x120600c41c95fe50ef893aeaeedd7364,0x251010c00861a82a0dae281a127aa57f267b0872,0x4a202e06710123d10c5ae35,0x984e818010c1379498ad9542f93ba3c70d39,0x984e818010c79a29a9972720149c047405fa4c5,0x128808601210c79a6da994877405243447405,0x4010c137f46870949b5,0x251010ce2024218f0a9c4de1ff3ba6521dd,0x84613a0600431e68a6a65c905f8474ca4c5,0x4a08600431e69b6a652105f847674ca4,0x12821803d10c78e6d42a6551f9082fc228d3d9d32,0x8420dade6b095bcafe24f9a7efe499f15f,0x10a50e20dade39a29933a8fc17095bcaff4d93e69fba5c5]
def lit53 : Array Nat := #[0x12821803d10cb8e6d424cf528fc8543e0bf08a34f674,0x4218010c1b5bcd1a1d42f920bf07ac4767872936,0x1282e0600432e1539c68750be482fc23b3c39b92ebe4,0x4a0b81803d10cb854e72037350be482fc8e311469ecf0a1af372,0x4a202e06710122d10c5ae3ba,0x251010c024218b3c26f55dd,0x4a202180484316784de62355,0x4808c26300636b8a02f8a89d1ee1b1fffd39,7318705684310523,0x94404300636b862b5017c6c39,0x2150300218b36b8a540bf289c34dc79691ff,0x2504300218b36b8a540bf289c351766e3cb4,0x4808600c41cb123e64bc3264dc3bf85a7364,0x251010c00862cda838a499ea05b144e1a64b093a2ef2,0x4600c7034dc7f2ea887,0x10a50f40036b714933e12bf479ed32fc5f9435a20f4,0x4a202e06710122d10c5ae,0x9410c0308f0fa199ac,0x1309e08c008c2cad14cc7278ae64,0x382030cd0292cf7,0x25058230022cc3ca3c36539b661d19c9e2,0x4808c2782300230b2b4533173f864,4571049929504497,0x159c1016f5619bf78605a644c76,566291535442417,0x94405823007a218b7ab0f28f0d94ee8666,0x2150008b30a01db4143d68bbaac,37574529526409,2282387720290,0x25101608c01e8862deac3ca3c3653ba19,0x25101608ce201e8862deac3ca3c3653ba,0x4a202e06710123d10c5bd4e,0x2131cf0405985071b4747e1ffe2,0x1c1180598507109676fe1217aeed6471d7,0x232c83931dbf85157760a7,0x944058230062cc23c341ce8666,0x2300c2e29f22eec,0x4a202e0601210c5bd5c53a,0x12880b819c4048b44316,0x251030021862735364ba7b925fa4,0x944043002191a636529d32e9fa,83570276697487641,0x128808601210c898d31baca53a6,0x128010c31b8e6b042e4c57f238f2,0x8836b3bfa1bde68a487e8f33f1cade57ea47,0x4a202e0010cd0eff1a86fbaca53837a,0x5146008634521aab6a43fd1,0x4a20201210c89a53835550,0x25101703009086691277f42bc6a1beeb294e,0x12020146f1a63652b873e648499fa,0x4a202180484322634c6ca5726,0x250862e6173f238f2,0x4a086004310df7594ae2985572727,0x4a5910c5cc2ab9cbe,0x251010c008644a1bcc6eb295c50350,0x12880b818048f443223b3e91277f1d5a15ee,0x2505c0091eb3bcc8931f540e9ac,0x94405c0c0247a2185338931f53a6,0x25101700242185338940e0d55,0x4a202e060123d10c299c4a1bcc7d4e,0x4a202180484322634c585c9ac,0x9440582300908614ce24c5850726,0x4a202e06710122d10c,0x4a080113a652201653aebe88ffa]
def lit54 : Array Nat := #[0x2510100908c3c74ca79644f7721,0x94404024230b3c74ca79645e2f77,0x1150046691413d677b45,0x25040207de113a653c8887a01,0x251010081f59e091180e994f222143a,0x941009301274d23a20abca77b45,0x25226c2e004990681f6167824e9bc42b98bea0abca62b,0x4a202e004990681f616782603a653c88c4850,0x4a202e00484616782603a653cb223121,0x944055a008cccd1313d045,0x4a202e0048461678266603a653cb22f1,0x4a202e0048461678266603a653cb22,0x2008c0ead5d067bc83cbdea244f893f4237,0x242ccca08a04b4f79cac47e233,0x4a202012118582664e9bc1de145,0x4a202e0048461678266603a68152c,0x12880b818048f4461678266603a6,0x4215198c34bde99146d19fd7d,0x181ad90546d661e8f795,0x454681a9005053e623f2bda01e61e48f,0x4a08600b446206b0523c803b20a8a833b29f3b98d21,0x1151a43bd9dbc49e48f,0x240ad15a33888c14e11291d05f25438f89,0x421519880374bde993651f7a,0x513610a8c024c40d06e97bd2868c9b10bd47d,0x25043005a2310341ba291e401d90545421b98d19,0x4a202ad19c4048b4460e0d8af54,0x649e008c40d61a00a4a8ad9e953727340964a23785,0x48085681803d1185846068a708af7a40525461debd7a57d,0x649e008c40d61a00a4a8ad9e9447f9223725403812c33695f85,0x456818011881a0dd10523c80282a30ef5ebad9ee63543ea1711fe488dfa,0x51362b40c0245a231034521b120a47d1900505461debd7b921,0x12880ab46710122d11838362bd,0x6801443b92e2c59e557becbb,0xd002e92eccbfa1,0x8ad0008b44a54ca75d11fa6a1dc97157cf16795fd,0x22b40022d044a215329d7447e9a877254f5e2ecaf9e2cf19f95,0x842b40c008b401b1292215329c49ec4f5d7d7911fa695efa,0x120215a0601211859e81a0d8bc524a885eba7e9ed653893d89ecd75d7d,0x2b7720215635d1c568c024b7f11859e091180e0d8bc524,0x2504008c2c1301c1b178a40af9d75f7a,0x808bf498cf90be553eecbb,0x2510b2024c8361680ec10afe28c4f5d7d5501,0x944040247a230b04c0706c5e2902be75d7d,0x94405c0c0245a230b3c1255738362f14,0x144d842b40c01e88c2c23035845e2f5fa594ec4f5d7d,0x12880b819c4048b443a2,0x6818062069d50549365125a1,0x9030023103453800a0d8d29b26ca30bfa995,0x245680240d14e073341793575f965d1d6b67ed,0x220494e1500a40dd4e253,0x12880ab401180981ac2a79d80966aebf05,0x109ad135b5429964fe,0x240101cd194f63f1a88cd4c75d9ee58b,0x24055a00901cd14e0653399a0a4bce8ec7e35119a98eb9abafed7b50a6cf7,0x480ab4012039a29c074ca6733414951e74763f1a88cd4c83e3ae6aebfb5ed,0x944055a300230133301d80ed5628f3a326c7e35119,0x2510170300908c04955e64ec076ab1479bd,0x1202a0069d7c5dd1a1,0x120215198a8e66d29be48f6705,0x6051a537b6a76b53595,0x1202151a06874e67d2a34a6f9da24f9346a76b535,0x4a202e0600460266603b01daac51e7c5d90676,0x23a866b2fe24ecf7]
def lit55 : Array Nat := #[0x2b2020ca7a9c91eecf385,0x94405c0c024b7f118099980ec076ab1479f1764,0x6801d52576076a1,0x480854062a399a4b4a6f8f6705,0x420204125a537c627daec19ba985,0x1150074e669224f81907915c91ecf7,0x2b7720215a001201d7542a4951a537ced127b13d7606d76,0x4075417597f127a1,0x4a202e060125bf88c3c1255799383475479,0x2504008c3580e90d4025df,0x1a0601d5057af0efa1,0x12281802d11881a29c00506c4dda451a92cb8ffe54897da72b,0x223151a1e5446e72f,0x9140c01688c04c0d14e1500a0d89bb48a30efa9054818ffe5489672b,0x48a0600b446026068a70a80506ccd4dda45b3a8c3bea4152063ff85,0x240ad15a3002310345385482f2bd7916cf0ef343a3acb2e1abed,0x120215a2b4600b44602446068a70a906c1e3e6bcaf5d461de19b05,0x118011a43353645b3a89a1ed52074a3ff85,0x4808568ad1802d118092ab88b45380ef0d48360f1de57ae82f,0x4808568010399a0f8fa903,0x4a202e06710122d10e,0x48a001090e40f81a1,0x94b2008b3848785,0x84c386acc3025cabdf484c6205,0x8524f61c45354198604b957be9098c37c662,0x90b2300b4cb85ef45227c83d0025ac1ce5712786f8ea7dd376,0x2300e17bc89e82c1e1be9a9bf,0x90b2300b4cb85ef45227c83d0661812c91f2af5839cae24e630df1de14d,0x251010c024230b04ccb929b,0x12860045c0142166,0x680103ea3779c01e98a4cef3b6ca7ac97c,0x4a20218040fa8dd87a0714015d3f4c50af2a1fda4,0xa26d64049e72c410aefabab6998eba3eb,0x128808601240fa8dd87a071401b174fd3142bca87f6,0x4a2021804846167ae81c51877500ae9e28579,0x2450300e7890fd8971ff25a1,0x10146ec28c3ba8ef7132e11ac4b8ffcabc33604b05,0x80a3761461dd477b41899708d523b12e563ff2af0cdfc35b,0x128808600462071461dd477bf1422933e05dfbd,0x4a2021804846167ae81c51877500ae9e285,0x4a20218011881c5187751defc7a6235bd,0x4a2021804846167ae81c51877500ae9e2,0x6818040f955dc7569625deb26f64e1cac7fd0f642f4d,0x4aa0600460aae22e1ccd06c4075d5a589623fbd,0x90040a5880ebab4f6b31d7869a9f7893da869e576,0x251010c008c2cf155dc52a011d85,0x9540c008c2c5571170e66836203aead2c4bbd,0x12880b819c4048b44,0x242cb1ce8ad1802d4558dafcce32c6201,0x2b2cbf9119d1a554fd6433f9,0x5646012d5913067f74b84c73ad2aaf2f,0x2b230096aca6e44cd2e497a90b422639d,0x289b098e740c0245bab29b5f99c658e8f5dca92f51685a1,0x90131ce818048b756536bf338cb1d1ebb251685,0xac8c025aa9535f9c89833fba3d758a098e847d6aac83,0x289b596398c0245baa95358dafce44c19fdd1ebac50356263a1,0x81aa8a612c2fd9deaab2f,0x42012d5455f99d22658bdcab12c690de17ec83,0x9010ab1ce818048b756536bf338cb1d1ebac516,0x8402513c77f8da17d,0x289b098e6300916a2ac6d7e671913dca77f8da1,0x210096aa2afcce9132ccb962636a49617ec83,0x9010ab1ce819c4048b756536bf338cb189eb94,0x8c025ab2233fba5cb2f131b20e34f27f9d55]
def lit56 : Array Nat := #[0x10040a01d71a5034e258976066786991b17ae2637d21,0x2a22a205025e1d170d28a7b923eb,0x200a88140938d281a712c4bb0333c348ede45157ae2637d,0x90042984c54f3776423014093929b51038669,0x102e6024a986c503c441f0213945,0x4802e6024a9a8806c5023441f00921,0x881411441f0c945,0x90042984c54f37700e423014093929b510386,0xa886973d762537e09f,0x4270e677e88e0d7be8f7,0xa8843ae34a1c5cf663c890d98a9bfd13d,0x9000500eb8f2d78a069c5cf5d992d89699121,0xa88810eb470def2746c,0x480057210281271a510386f65cf5d992d8969,0x2a21781a5cf5d897d,0x2004221a5cf5d89c1ddf20fa1,0x3d2cbff14a254f4ede9ff,0x103a4265fb5e28221a00f2e7aed1129f7c19df2aeef3d,0xa884bb4609ef,0x24010a613153cddc03908c05024e4a6d440e,0x151b82f24e086e627d,0x8121cc47a867,0x2f3c33bd9b7ca9fb6d,0x810a13cb4a4942c310b31e2413d,0x2404e79a45a32a8e7,0x10075090e52624167ba3cdf4e3e3,0x900428810eb9e288480a487d063949890668ebab95,0x480216ec840a01d7295a5100d9280558621,0x1214456e10249a424055881ebc3c97d,0x40851510281269492805586c941d13d,0x4a024195f687f443ae0cc449e57f,0x94401924849468320acad5f713e7d0fe3e3,0x485149e50a345d1cd1cedeee72cf812ec,0x9440190814093929b424a015c46,0x4851b82403640524384dcc43ef7d,0x85e4844f2d57fdc9ec83d91e237,0xf4b2ffc5283d025805e557beba9ff,0x4851e90997ed78a4942ce244fd0b6253ee42aff75b93d,0x2a2204e06acaff51facaff61ef0af3ef8d7e64e24f,0x121472102725361b22ce25aa372157fdcc5a2b2bfd4f7c3dec,0x9005d97488140e4a6d440364a0156712d8921,0xabdc40bc9089e5a7b20f647acfe1df72237,0x4857ba88a88124cbf6bc5240559c489fa16c63f253de23f3d,0x9000816ac85ab5751be4a7bf47f5555f70f7877c83ec,0x944000223014094a6d0,0xc680135e1cfe9c3e33d,0x2204953f1855749958fc3e8fcc8260936d,0x4802e102812a7e30aa9ce99b32b1e6467d,0x2204d309b0d54e1c5ab1f46c,0x4802e10281a4a9f8c26c35539cd3d5ba9d32b1e646,0x4800c277081414baad254fc61361aa9ce69eadd4e,0x2204c39ab121e1ee1af,0x614409a6155d33645927811ba47e6,0x1214614409c69848555d645926e62e106c,0x30a204d30aae99aeb22c92a1f1a6,0x11025187352490e320caa80df4e1af,0x2428c2dc204e34a3090aabac942c92a1fb9886,0x10bccd57fad723efe57d,0x2204c39a487563e8d81af,0x10a4deaff227dc87dd37eb37,0x48102f187364deaff9090e44fb92d563a7ff46c,0x88178c39ab121ee4b624b9f2a1af,0x251000088c0502529b,0x24002b764230140938678a20704cc8d107215545497da5]
def lit57 : Array Nat := #[0x4a8d00409a40e1a559af0b747bd05a3,0x4a200c8460281270c690386219555b28,1108152302065,0x1200b9809e4c5100d00784cc8d1072131,0x9005d908c0500eb8d281a74cf110721b17ae263a5,0x4a200c8460281270cf569038621,0x4a200c8460281270cf5690386,0x4409cf0ee58937e7b0ef7d,0x48511021d71a50e663f292c4432b648a6fcf568e8f7,0x2134712e29ec69d53e5cb,0x120015c840a049c69440e9966396c4a38c8656c,0x9000ae5d2205024e19ead2881d32cc72d898121,0x4a200011180a049a40e,0x128800044602812690,0x4802e1180a070c3d5b4c2aa72ea72b1e646,0x4a200011180a049a,414737320273209,0x849304cc049bcbd41686749,0x9440190814093860dac67bab157666,0x4a200011180a048e19eeac55d9,0x12880024982652f263c5c64377ab216f2b7657979cee6,0x4a200011180a048e19eeac55,0x9440190814093860dac67bab3666,0x4a8d000422979386e7c22cd0dd4d,0x4a200011180a048e19eeac,0x1288000446028123867ba,0x100409e4c19386fa6255036c,0x40309dc205ea3232862363,0x4030cce37d321dd40d4f9a0cade57ef2f21,1102995454265,0x4a200011180a048e19e,0x802b70812467a999de2e37b184656f2bf426fa64e8eb41c9,0x9000adc205024e19ea3273c5c6f14426,0x31a2b70814097a9de22a7aea55fe3ebc9,0x128800460281270cf519386f10,0x900403233d7d54e66,0x128800044602812386,0x90008124e18327199c6e712873794,0x4a11271e2eda80e0fa5d1ffaf9da43772b7,0x94008124e1832736a0383e8c57ced21bb,0x2501908124e18327218d3eeda9534377a31,0x128803210249c3064e89439a18c95b5e,0x102e1027930e8951ebf2b70d31,0x8170810ebc99ea744a1ce625f147af849e56f2bf0d,0x4a200011180a048e,0x202464837ca7cbd7e6,17861728354617,0x100248c190fb04946a2e8cf16c2341,0x2b7720015b8409270c928695b619e251996d4,0x4071d86ddc14819a1c096eef11,0x12800982652f265036f71d86437704c5207e30ef,0x1280092609b2fca5e4c928ed7191d86437707a31,0x2400204e19251c22cf7707a75c511,0x52793241b4e846e77b025b2bbbe6,0x110273761de3ef4d7d,0x40b82e306d660e82ab26f39,0x4a20010249c324a1a7b5c647619e,0x250014b3f6184ae81dbd07ef939,0x250012460ca1e2d7468308d07ec1,0x4a200c840923259f25123b0ca6878b31,0x25001412cfd8612bae8d0fdf93d3941,0x8011940de2e8d89ffb8a72fa8b3,0x4a200c840a049c30664a1a417b5c46,0x120010270b7953ef92c4ffd483a4bd35e]
def lit58 : Array Nat := #[0x4085b82306644b53eec4f3dfd48388dfc31,0x422d3dfd11bf9263,0x4a20010249c3066491d8b54,0x20192218d3ef8290311,0x12a144092713efbb82629031ffc3dd7ce35f,0x94008124e19276c89688ffa31,0x802385a873e9376907,83457331741861906,0x115106f931ebe57f,0x220c82a13797a42d51ec23,0x4a0045bde4a08ffcca1426377c1,0x8a8893330e86233,0x12801180986e6271f414998ffcc,0x94008c3731127acd490ef,0x4a0186ec4f88e3e8e34143386a125078b39,0x30a11dbcc4638f921d64678b3d,0x94401908c04c37,0x250011aa6a15ce25188b6caaebc850,0x12801021d354d18e251a8230e76d,0x2546802301246a1258318e2518dcd4,0x4a200c840aa5350ae70dce551ef536aebd0,0x1288032102354d42b9c9eb1b9caa2fea6d,0x10aa424e777a2fde51ba82d01911,0x240088154a69d514cd416535b33b,0x94431ac0440aa42534e777a2fde299a82d0,0x4a2000111808c18e,0x12a34010248d42631e58342bc80adbb28dd4,0x63401021d473d48499c48b36a4ec8bf7a1ce814ad1c85f8326f11,0x951a00810ea39ea424c4d42bf1276b6a4ec8bf790,83457331741860614,0x12880040920930b6491d94,0x6342a9e545fbcb47,0x4a2000111808c,0x4a002a9096b83a2049b4a0baba1e,0x48511021d35497b5c1c37b88126bab6d,0xabdc408d424e8876e82c0fc5e,0x6355ee2a1246b17f68e8876ea78f8cbf3d,0x90af7511510248d5ae0e1bd92c5323b791510,0x24002b35f10248d695a18e1bdcc8ede454,0x940301239ea425ae0e2588126d2f08cb3d0,0x251006423011ad2b469f18e,0x810a2a20491a88dc2789285900d522,0x4a200c82a9a56860559c505ab960de,0xc6802a20491ac5fe31ed02ac40f50b06cbf3d,0x4a200c8409235a56869280571414,0x128803210248d695a1a4a015c50,0x6340102358c3b40ab3088960de,0x951a00811ac5fe30ed215e8055881ec2583,0x94401908c046b4ad1a7c6,0x480040874d69755a34ff2a6dce,0x31a154ba84eab5ca9bf5889e5cb5ab965de,0x9440020491aeab45ae3202ad5e2,0x9170815484d2b5ca0ab20b57591960de,0x4a20010248d69755a2d7190150,0x242bdc408d62ff187d56937eb0d7d862,20375325132290,0x12801185918c490f9e99469,0x4a0046164631243e78c54,0x221c318653490791d7374c8ba287b595c,0x128e192295b4ab54afe90349,0x94008b270c62482c63d51a4b5ead541,0x40386310f96986b7b692afa977e8774911,0x19b4983d4877b539,0x9400870c621f2c623cfdb4983cabea7d49]
def lit59 : Array Nat := #[0x46426db43bda8fd416faf11,0x94008c2c8c62487cf04ac6271f69,0x128010e31241e591d73743a302bfc813df5c,0x2500718804ac3a3e1f9f1aa8,0x159390295a61d1a82ea5dfa4fd75eeef11,0x9407488b270ea0b188e8fc541752efd27f0254b,70493739677201,0x4a8d03a446164631243e7825631,0x4a2001185918c4908be79a54,0x12845938630ca6920f2d4508f3fb597a9895c,0x128059386312295b49aad54941,0x8070c621f2d2afdb465ea61add49287711,0x94008b270c62487cb592af9838f3f6d197a9896a49,0x4a2001164e18c490f9e5ac983d1423cfeddb465ea6,0x128010ee10f9eede9367525c,0x13b8313d6f509b3179da95594f19f79,0x201c31887cf04d1b68ca9b3179d49ab157868f711,0x128800461646312422f9e095ac69,0x120010e18cf9e5ac50366,0x6f446384f5e0a06cc5e7645e8777af9fac797107a1,0x110e31e59498bcc9dcc5a0f1677be1,0x40bd118e13d78281b3179d917a1ddebe7eba1,0x4010e32b5e59498bbd1e64ee62bd7f868,0x9000ade8088c1d00c624856a7ade5acc144d98bcecc9dc,0x1bde13d6f601acb3b521dd78602fa1,0x480056f404460e80631240a6b62f9e5acc14,282331220833809,0x14b090fe902867a1,0x4a0045918c49089e5ac4575c3a9895c,0x40bde0cfac75c3a98944746539,0x102f4ee0c43e7961f7d88aeb2afc3a9896a11,0x6ead455dab4d816c604bd63c3,0x1bdb8e1874a6b5645487cc1f09976ab5d36056db139,0x386d42a172efa01c01722f,0x250022c9c318921f2d622a43e55f307c3a9896ab56505a1,0x9401c314ac8b3079976ab5d3605e1b149,0x12880321185918c4908be796b30ea6,0x40b8463829ad8921f826962c3decb3b52cfd3e6a176d,0x4a000446384225ac487e09a58b0f7b2cebd1eab5,0x4801838631029f9e09c134b16cb3179da8468d36,0x1200bd60e18c40a62f9e095acc136a11a1,0x19d5a389df1405ebbf,0x2511930844f04e09a58b9da847876,0x138c4f5ad3b506f0e29e1e8,0x80e13179dc547baf0c05eb4788fe8bbf,0x251000088c403183a8448b378256b30e936a,0x1bd6384085e645ef5f7c3806c016c9b,0x944000223100c6248448b378256,0xdc535a32bb628b56c0ba40a97d6ce3c3,0xdc30e94d68cecaed8e08a90fab6056d833a95f481,0x8b6eee0a625938d6e6d925c2ab565da8542e1ef,0x986eb466c7045a91761fb,0x22dbb861d29ad886564e35b9b6495e2f63822a43eab565d3605a1,0x9570c523332ed8a2d56ba6c0bc30330749,0x255c3185310cccb575db145487d41a7b50ffe9b02d1c303781,0x4a03211818c1d29886564e35b98d0fb24af17b1c2c45487d41a7b5,0x102f72e0c8a6d92578be163af5508ad1f6,0x102f7833e9b64970b1d7aa84715974,0x4a0321185918c1d422195938d6e6343ec92bc5f0b115d6a,0x26194eb514ccfbb02a0b3bd869e8e1,0x94401908c2c8c60ea110cbc363c2c,0x110a6b466c4747e3515ec34eb3f96ba55cb26b6781,0x37086444ae3e352cfd00e1ef,0x1280e910c1d4221925b1311d1fcf8d41a7b5]
def lit60 : Array Nat := #[0x88114fc049855f94a00bc9ec4189437a2a82fa,0x4408a7e018920c405280277e8dce8787bc9ec41,0x221013c018831014a009c363,0x56ee0a92cc2dfca3941a1ece86f49d9cbfa,0x4420278031c41880a5004e,0x90100b20c2afe14e7e617daba68,0x414099f918ef6c87,0x840a01974cd6fcc28773f5a7edf662f30f199de6202f29,0x420500c59061c557f4aa4cd69cfcc2877ed3f5bef48ca96c60d,0x90126828062ce20c38c0552a9335a73f30a1dfb4fd750ca96c6,0x48093414031271061c602bca55216b4e7e6143bf69faea,0x424d0106217e3a1a38e889,0x110809e00c71062029401,37573771374393,0x1102d00312b987180a51a1b6a2c25,0x84c3436c3a6a7481eb,378883605,0x42614686d874d554e,0x4205b98686da82c99890a83e4,0x44202d0031271061c60294686aa8,0x11080b400c49c4187180a51a1aa,0x110278049030d94a34828eb437a19dd7a25,0x8813c024830528d20c4a82ce,0x4420278031c41880a506,74779226447141,0x442020125ae63c50b9ed14aee5343,0x110809e00c710620294,0x116dfa81752a43ea494604f50bc1fe5fec2c17,0x120216dfa8065c552ee8c7326d90752a3740f928e4,0x4420278031080add1918e25,0x2404018b5dba71aa41e4,329668057,0x6f5ed1258a19da856ae31c6b328dde2f8aa0b,0x28a30924638d662955,0x4809ed0c49c4182bc1969da85e7eb5718e359bac5,0x4808c59c41c4a6918e359ba09,0x4420278031c41880a0118e,0x6e099d66daf7d9de267,0x4232e63e61099d00db36f557bec83,0x10935e00c72e62029a7068596f358fcc2125db9d31d9,0x1bd0935e00c59c41880a69c1a1188596e73358fcc2125db31,0x1bd0935e00c59c41880a69c1a179f8c42cb7399ac7e610d,0x110809e00c71062028046,0x221010062d715ba593913a4,0x88b783213d22fc44cce5d725,0x110808031271060add015d090dc8e,0x4420278031c41880a01,0x4420278031c41880a386,0x110809e00c71062028e,0x2126bc018e5cc40534e0d0cccb7b1f824bb73a625a3d9,0xbcb0c962da596ea53092d1b36d4ce7e7677803d7bf0ef,0x480935e00c59c41880a192c5b4e0cc4363f0c125db31,0x480935e00c59c41880a192c5b4e0bcfe621b1f860d,0x480935e00c59c41880a192c5b4e0bcfe621b1f86,0x4420278031c41880a,0x1022e547ba89e0cf45857b,0x88101731104a7fd93657f,0x12008b951eea2783395ee8,0x44200316ba238647bb12d44e9ff64d8ca5cf2,0x88404f00620c44b274ca832aa3dd896a2709,0x4402259e0edea0f25,0x44202780310622593a4506550d,0x12166c02bc0802ea,0x22100a02483065382251bcc8c8aa0bb38]
def lit61 : Array Nat := #[0x440500ca7045d0ca0b75b11c6533f125,0x88404018920c4117532322a82ec,0x2210019774a0caac4b98780bfa5ecef8725,0x110809e00c7106203a450655,0x90102ac83111dd4832cef24d680d,0x8840401893883104474832cef268,0x211883111dd4ca831a8ccbfe62ea0309,0x2118b20c45d1a8c9cd49c398bbe9cede3ab0d,0x110809e00c7106203a4506,0x5241664df023f709,0x11004908967a53865b24de1aa1f25,0x2204024831045d42a9c32e545926f0d,0x2204024b38831045d42a9c14b2e5459343,0x1102012418822ea154e1972a2cc90d,0x11080804967106208ba855382965ca8,0x880a024b5d12cf4a70cb9a32a2725,0x4420278031c41880e914,0x110809e00c7106203a4,0x4808f7d743127106223a6351a8,0x2b1d30c53e2225f781,0x1115ee02c9311d329cc619e0a7c409e230f7,0x1bd4988e18a7c6b4fe626b,0x112f4278031c4223a619a427c409f9b5af67,0x1115ee02c9311d329cc619e0a7c409f0f7,0x6f5e3a61809ecb3b8a26311,0x225e84f0062ce20c4474c30cf0c9b,0x112f427803167106223a618678,0x4420278031c41888e986,0x4420278031c41880e,0x210280844b24254b0de06563c7fe4,0x220401895cc44b254ba03d6c9b09,0x2210100624e5cc44b25932a5f0cba31ff819a8,0x202d10c96ad2b70f7,0x8064480f9b753fe263d9a9,0x130ffea0f81697a7a7fc4c601b,0x40322407c7fe638deea7fc4c601fd9,0x110809e00c710620,0x4420278031c418,0x443dd004ae68af2452c18e09db2,0x440b401241a2a452c18e09,0x88100920d7922945831c76f0d,0xbc921e52f16748aee775f8eec37ebc7,0x4420f5ed004906bc538b06e9d517225,0x4420278049068a538b063bf5d5172,0x110809e01241af14e2c1ba7545b925,0x1102d1a3bf4786c4f15,0x4420278031068a914e2818e,0x10502e6a646adf93f6fa57f15f909,0x840a020d410b458356dcb2dfeed7d0d,0x221010083450cc8766fc3bff72,0x88168034c87627b37e1dffa3c315,0x4420278031068a824538a06,0x88101734542a9458732848fbdd6872,0x1108080496b9a2a4528d8a57634e,0x443d016b9a2a6637eed09,0x257143ebd4e687f61,0x110809e00c41a2a0914e28,0x4420278031068a824538,0x4420f5ed004906bc5114675eae7225,0x88404f00920d14a14cd146753ae72,0x110809e01241af144519d7ab925,0x221013c018834548a14cce,0x48686b9627b37ea,0x442027803102d68a824]
def lit62 : Array Nat := #[0x2f20b70db07ac3575600b,0x11080b449672e2d68a986e0e,0x17902e9be536543f6222133b06731,0x5e40b957f30d5bf3ea966ca87eab11109,0xb53282b03731,0x48790501cb9a55fcc37043f3ea960a86a87ea,0x121e41407106a0986e087e7d52c150d,0x44202d0059c41a2a0986e085415,0x2f3a2130c42faa483c3e6ee709,0x11080b401259c41a2a0986e0854,0x110809e00c7102a01b8,0x110859c2d2bc9914e,0xb5315ed41531,0x243854c3229acd1ea,0x9010280e3452afe618a668a867f8d5415,0x14d01c82645f9431,0x12023d4d0501c68a82618a668a86775f94,0x4420278031c40a806,0x4420f5259cb9a2a68d50e,0x4420201259cb9a2a098a635431,0x120049c4289a3aca89c464de4078109,0xabdde4f405b8299a3c3bd74676f,0x11080804967102832743e90acad66a,0x2af7793d0125902a0e9e0a635b48668ebab41a1,0x9012c54141a90fd347411c3cd3d4468670d,0x88404024b388345413064db54,0x110809e00c7102a0,0x44096696f62b04f31,0x440805906986e823bf906,0x4408049641a2986e823bfa24,0x211e8280829131dfe4ab6c6,0x2114c37433d08e3359a7e4a88df4e78b0d,0x4420278031c40a,4532772745928078,0x101a88690c557976,0x221010092c83510d229343,0x424d0502e6a21a4c9d958e63418df815,0x847ba0d26c6a1fb,0x8813c01973510d264ecac731a0e,0x8813c018b5cd44348a64ecac731,0x2210100b5cd44342a950edf9454e,0x442027803106a21a452a,0x442027803102d6a21a4,0x59ee34db29343,0x4140b9a886e9dac399861eb0d15,0x3a248d328778c83c3e6ee729,0x1102d003127126e6a21a6d94b0e,0x20b72c8c221eb29,0x44202d003127126e6a21a6a94,0x110809e00c7101aa,0x4420278031c406,0x440805ae6a2298d8550e,0x110201640b5a88a635b64,0x443d01259cb9a8a36650e,0x202cd45654ac78139,0x120f40496b9a8b0564a68210d8578fbea,0x11080804967106a2db8298d994,299619569420048,0xfaf94a5bb6a88e4dab271e186ffa52baf1d2ae64381,0x360a809e06e02b,0xfaf94a8732dab6d5b04726d155938f0c37f1975b3c09cefa,0x44f50125b095f10e631c5b56d608e4da2b523c3,0x8b6d6f06ab46c112edac9e3440ea2c13cd8cbad9fa,0x2205a0092d878c0c716d5b0ed1608e4da5db15a9]
def lit63 : Array Nat := #[0x8810c76c3bc3caaab3b,0x1102d00496c3c60638b6ad876d68b04726da915,0x440b400c4b02804638b6ad876d68b047972,0x2205a006258152008ca1c5b56c3b6b458633,0x2205a0062581402328716d5b0edad1618df2a9,0x2205a0062581402328716d5b0edad1618df2,0x44202d00312c0a9004650e2daa8,0x11080b400c4b02a40119438b6a,0x1080c255451e64a907,0x116dfae8052a85c45b6a64de0572eb8d6e0fec17,0x2205a0092d814c1d12a2228f36da925,0x108095603463a27235,0x2205a00625814c0c744a888a3cf2,0x6551d73bf332f5efaf0fa,0x440b400c4b029818e2d415111,0x8810092d2a500868c744a898df2,0x44202d00312c0a9004650e2d,0x480804bca518b47c330f2c9b688ac9e8,0x2da58bed609c65fa,0x1108080312c0a19438b47564633,0x884040189605008ca1c5a3ab2,0x88404018960548023287168ea,0x44202d00312c0a9004650e,0x111368602be4df8a9f2,0x2f2031f30bed5d29bfd5153964ec,0x1108080330298711886e7b586a,0x1108080316c0a9005c4621,0x11080b400c49cc0a9005c46,0x10501695f10e755ae8fcd82a230c781cd65c5,0x1102016c0a439aec8d43b6ba2a3f27360a80bc45906bf725,0x11080805b0298d9764723aad149,0x82ade5ae6b2cadfe5d7ebc7,0x220402d81402bb22aa7543b6ba3c3458bf751,0x440925bca87537eca728eb,0x1108080496c0a015d91c8eab868,0x22045488ef0962c6be59351,0x442020125b02a401d9764723aa,0x11020125b029750544e51e6923b8aa57cd25,0x44080496c0a6176472415139491dc5,0x11020125b0297685139479af9c76754a722f25,0x11020125b02985d91c8e415139491d,0x41405943ea1760ca7b1c2272f,0x41405bc43986df374618f2b7f96581c5,0x1108080496c0a900765d91c8e,0x2226ac57fa180ac885419,0x4420278031c2a401,0x2204b78d28c0c733bf61dd555,0x44202016c0a6946063aa,0x440809529a603463905d72,0x442020125b029a51818e,379571939962673,0x1108080316c0a918711886a,414525909082738,0x1108080312c0a91a61c46,0x2204078363e1a877acd9d51,0x56f1a677a6fd38f33b,0x2ab6003d38ea87e9c5,0x442027803302a4698,0xf8d1dc25cfd5,0x22101006258152345ef3aa,0x88f29712a578d1d125d7491d,0x221ebda25815e347743249d9f2,0x221ebc0252be35d0c9276725,0x8813c025814d1dfb73125d749]
def lit64 : Array Nat := #[0x4808e6304ab8c677cca38ef50a672b,0x4610e59c983751cbff5d7fba1bf25,0x2724fd1d7fa4b3f5,0x481821003964abaa31be4a4ca72f31,0x113066523d907c43cfce9f7f1,0x120608401088a61b8c,0x11009a3ae8cb969b3,0x480840106222987176f0852,0x8caf70188826a4a435dc23f781a70155,0x91a04869574164c87fda,0x162ec581fd81ff5d,0x120201859290d6c376288c103f0d380d9321ff,9043184602,0x42d007a31e1a230069c06c995d,0x4808061e59290d6c376288c103f0d380a14ec99,0x4818210041e2987c,0x240402074455d92aafc721,0xe81b740773a54975a,0x18d01653ef032b36d7be1f7,0x4229fe0aceceb0238ef5759b6eaf91,0x42d0a7e060acddb3a88c1937abaca1ff,0x216853f00e630566ed9d4460c955a5bd5d,0x90114fc040e88a61bb6c955,0x242bdc06164ab8451c6ca367,0x108e8326f59b6c8ffd91,0x850ba14fc039ec159bb675118326c65bd5d,81170913361889889,0x120211039e81092b032c35,1696562958162,0x587a0517e7acf7,1520017607797,0x120608401078a312,0x4818210041e28c,0x85a0802073d03521b84129f1b3a4d87ebf55d,0x4808401039e88ac3635,0x111e81c17409f6164ca9600b,0x44a9114eb97af759dea9b,0x850ba08030f45960ea2305cba42907b12,0x118285d0401039e8b2c3682e5d,0x8c100c44a379a3fca7bce574a8777e7ae8d2,0x120608040e88ac36ba68eb232d,0x31a20023db624a57,0x31ad2200c3d161f4d1d3df624a5321,0x4818210041e292,0x406047eb35618f2b2b70d3819d5fea3f99,0x2200c0abc86b11fa68f66ac31f165656e36b5d1869c0cf32791,0x23042007302af44b5751b88fd34766fa7becd5227c31f161df2b2b71b5963fc,317073880319882,0xa102c4b4ffa47d2481c7fdf505ef67,0x90304020c452187a8bb2df12,0x243480c40c89ffa90f691f0d3c2de1cf329c39531,0x481820103a290c3d45d9aae9cb7c,0x120202290ca65b937a0574531,0x901007311487a6a7332dc9f1bd,0x4e6224ff994fc48616f2a903b165,0x480803988a4a8ca65b329c3f12143da3ce16f0e79531,0x120608040e8a430f51766aba72d,0x120608401078c3d35,0x108e896649a48eb3b907f09c3,0x120608401078c613d,0x230481d149c16ca7c87c,0x2304d281d12cc95705b29f21,0x16166435f14fb8d9f265,0x1182690103a25990c59db00f82d35]
def lit65 : Array Nat := #[0x8c145c16c91fc,0xe0b2815d3ee00bf1,0x8401d82b3219c16dccb7ac9b,0x460a174690103856290c59db00f82d,0x8c10081d03218c364a7c3ee35ff11ee59339,0x1182d0040e8193e4c61e2c35,0x210073111961b1c84856b073999,0x8c10081cf45218c3c586c7f11eec9b,0x460a14040e7a290c61e2cbbc,81170913361890401,0x2200c74c981aa1ec6cfbb2a3,0x4210040e7a2e990cc087835,0x30a274c86271ee0fb97ad22fbe400f,0x447a04cc2c027964ca9600b,0x1202100c1e990cc138f707dcbd6921ec01e5f7,0x240420081cf45219810a41c856c9b,317073880319884,0x8481d17cec72aa58f35,0x634040e896649139b1557e3963ee21,0x14ffd890bee02787fe07eb37,0x2304020744b3248ec7272b2d,0x118210040e8193e76398ffd885335,0x468510062064f9b2e491ee5cb71,0x80c74c8a53b3c47b8d7cbe658f,0x8c142b488020c452649535299cc7fec6cb8852,9061224573490545,0x2300731174c9f2aff529cad8d9aaa271fc,0x1182856910040e7a2915ff9254d4a6732b1ffb1b2e21,4954279379998,0x90304200850614583692,0x1206084010a0c28b4d5a,0x8c1087d30103b021095530a5abcb3db525e7ef174b871,0xf08421f4d0381424c51b94b57967b6a4bcfde2f4a971f226b,0x4818210042830a2d35,0x4818210042830a49a,0xf080c22fd9de63771,0x240c11c8e7c085630abbe487874a353,0x1206084010a0c28b52,117641044,0x2470847308e7c024c286e7c32f4a0f4ffc2dda,0x4818210042830a2d,0xf084220702d826339ed35,0x78421106014cb04c657b507f6813d2,0x4818210042830a,714940467086490,0x901008300bd2aa648a739679ead25e7e9441c09f4b32c9b,0x9030453f010601554c914e729f967b6a4bcfcb52,0x42d103b055324e253ef3f1d,0x240c108020aa648a7335,0x23050ad201c0ab192717254a353,0x481821004283122d,0x4809005aa4131f426f,0x48182100428312,0x42001630e649c1b1c054,317073880320524,0x28a3d30090d80a49a,0x635694f813c0369ef,0x3c21008412cf6d79fa54a26b,0x10b401005090d5a02a53f2cf3d5bcfc09e26f,0x2305a08020702aaadb4051a9ead2,81170913362053685,0x31a061e5486acbbb7583e4942c789be57a,0x12023e980421ab7055c90f0c3d66271b5f6b21e1de1ff,0x1e1d0fa6002e01a52426f00db21defe76ffd]
def lit66 : Array Nat := #[0x1238423e9800a1b17f59776ea230157243c350b1e26f,0x210800290adfc4436ea254f740ae7df91,0xc6a070f0fb7f4ede773,0x1206084010a0a4a954,0xabde3614fa6020c0286ac9203cb3628700d802fb507a,0x1088d70ba34887d30106014243561180ab92407a487bde7e26f,0x84214fc060156fe122301493ba77791,0x48182100428292a5,0xabdc1557e3b1c19d4,0x42118557511814a7f1cf5624962c3de1e3dd3f3b3bd1ee5a3,0x21080300ab7f55751183e3999c9d8ec492c587bc3c7ba7e791,0x48182100428292,0x120200e6014362ff18f555844afa84054,0x2100c0a8284ac23015f00bea4994fa91,0x1202630090d555a02ae49643a7bda,317073880320522,0x44018c3ce993e52a6925abdd,4954279380008,0x31a0300a435317f893df6163f152,0x48098c026c21594b57531404c,0x2404002c5fd4011191,0x48d30090d29481a,0xe8031806c63ec215a98a02c875d,0x4818200e60162294,0x48084418c084262b0a49ed48c,0x121146108020c0290d48486c452487dd2,0x2404c6012524eccc5df4c,0x2469804869531781a,4954279379978,0x8c1007300b127be4e14,77410615312,0x5cf323836e3c3318cbecc31e6b1609913ea,0x48182100296525ee9343c3,0xdc88038c1b48e1f1c95d06a523b8cc4cf7d,0x48b910070ac9238547c7257690406a31,0x903042005286243e36806a,0x4818210029650c49a,0x4810071650e7d6a31,0x88e2c6688ac41d06afba,0x8c13c954286228ace8d7d1dfb331747bf0cb343f1,0x2304f2550a188a2b3a35f477eccc5ea47bf0cb343,0x481821002a850c4aa,0x120608400aa14312,0xb4b912b20d474d6aa177d,0x9172200e14e512b348351c4ae30c79ad7a,0x5ca8e9899e08fb17d,0x4808401c292a25651a0141a8ea131,0x8461eafdc5520e3ff,0x2404200e1caca4a5943075a5d3da8e,0x11ab5c29c98360232bc745,0xd6b8c1b895a7506a9ad542e19b7d,0x240d5a239944d0d00a0d4324b319ec56d7a,0x230446bad01c7929c9836b292f71d01a97ee3262a4771cd95655145,0x17226a9ad43361e77d,0x1206084032a1497b8eb47b50c98a91e615,0x1206084032a1497b8eb47b50c98a91e6,0x92febe97ac4ae807,0x901009236f79c8af6a34ba4ae248ffd7d3b988fd1d6807,0x48080491b7bce457b51a5d41a895c491e3f78ebfe878fa,0x481821002a850c6aa31,0x17224c3da865f505619b15,0x120608401e2a81da97ee33c3eb29d89f0b70f1955fa,0x8c92a1e923c01e8efd9f1,0x120608401e2a850c6aa]
def lit67 : Array Nat := #[0x90338b28d2eed1df22f98e863af9fa,0x1206927b8f2564b28d2eee45f3128f357ee6af3539dee84e,0x8d5a0381a5202231f71945,0xacbbb98aa635f0cd816fa,0x481821002965075a11917cd1f731,0x4818210078aa1431a,0x8446b11c092b258c3d9e88e9ca2eeaf8e,0x111c287546ff4c81765dbe1d457b6787b5,0x2125688ea8dfe99f0ea3347,0x8c1493c470a594d11d3938ffaa96eafa6,0x212c57b50c97ba0faf1f26803fa,0x240c108014b2860e9ca96ea,0x4201697b8eecfaa54e68fbe6954c678fba,0x4202a4751df317993cc33071f2892f29e1c55e5e773,0x10b40034a967a3be62f9a8177c3c0777,0x120608401e2a850c,0x120608070a594d9a,0x460b492780e3c948ef826cd7bfe8cc5ce,0x1ad016fa6cd2a9e8ecf2fa8c8ea18fa,0x8c16924fad10071e4aca853680e66,0x101c6d79653e41eb0,0x84038da52f2ca6d071f26a08f8fd7a,0x100367797647e6ceb,0x637403c090d2935145677957cec3b2c87,0xc6e8039e36848695b409a8a2b3bca4abe761,0x235c80e783bf6d78a5384a76d5470,0x8c15ce924fad1007076ef1592ca6d0103d352,0x84038da52f64b15ed4da0e3e2a5c41d3507a,0x8c168d2039e36bc52ca6d026a0929d3a2b4203aabe745,0x8c111af46901c6d7978ac9653680e53504754494e,0x4401cf1e426a4a525e529b3afc40f4d1d51d1e51945,0x157b81e54bafc9ba2323f715,0x11bc6d5368254647ee77791,0x1182235e8d2200e3c564b29b407240f4d951d25,0xf853b268aaf2f55159deba7b15d,0x84201e36849495b41f26a89f9c568405797aa8a1b791,0x7401c0d29d9367457951590e3f35d,0x8c168200e78f15b4040f4d513f39d3a2b4202bcbd5e545,0x46088d7a08038f2f15b407240f4d1d65514fb9f9ce,0x110073c7909a92949794b29b3afc40f4d1d51d11945,0x4818210078aa14,0x48b910070a4aca2566a63905c6d7a25,0x24385252cd228dfd7ce433,0x9172200e1495944ac6359b324720b8da90dfa,0x5eee3ab31529b04ea,0x8d72c6b03c1df94c1b6964ef7739146fe35f717c3bdfc7564ac9b,0x9030420052c58331a992,0x9172200e1495944acd4dd1c2a4ac9b,0x2134b872b59a97bcc7733b8,0x120608400a58c6b366e8e,0x240d5a239944d0d1e99ee601e86496a4115,0x48182100ca82c1b47af579807a192571,0x48182100ca82c1b47af579807a1925,0x4818201c2929631eaf9b300f4329f731,0x9030420055058331a9ba,0x4870a726a6513a84c499e08f7bfa1dec6a,0x9030420052c71b6964ef77994494ea131,0x120608400a58e36634b2798754494e,0x8d5ae14e4c1b0151251931a145,0x121cca2686a651190d198d0879defe20f15b5983866ea,0x9030420055071b31a7abcc3aa24a321a331,0x240c1080154160cc6a6,0x9030420055058331a,0x18d58a9605b0cdf68d7fa]
def lit68 : Array Nat := #[0x1304006797542c1bd3ce,0x98c735c3b0ce45d91226,85638789471822740,0x14265a3a8b04d8153f8c4cb3,0x2f2164cb473945826c0a9fc4c62,0x8c8cf200accf487ccb4739450b703f357acfd6cebe763d7a,0x1138790619c8ccf60d9cf9fa12a762,0x7842cdd667cca31977cfb04d82a16ecb3,0x502bffae8cac7dddde54f,0x13040067999f32d1ce518cb9abd67e81f481af9d8,0x9820033cbb31cbff,0x4c10019e5d98e,20907907585894,0x9820033cba7288ab,0x4c10019e5d394,20907907585870,0x40781642181fdabfe47a,0x110019639f033c802aeb33d6808518,85638789471751842,0x260800cf2ea8587,0xbdf10e0f9d3d6dacdb39,0x2031cd5785e41867f10e06a68f9c116dab2f,0x4c10019e5d53a,0x1f9c66daf7ce59de3e7,0xb8bc80efc4327dca902db36f35ebebdf39,0x8032c731b85e4186720efcea4327dc0d4a9e8c894b2f,20907907585876,0x2238bccb66e8ef8428f6a6fd4a6b2f,326686056029,0x4c100790094619ba937b043739,0x4c11e402b9659ccc4454f,0x4c11e402625dcb2ce6ed61f0f43f3e2,0x9820033ca1cb479ba,0x4c11e4240989772cb398a9d622,0x155417a6e7ac9bc0b7f3da1e3,0x1304006794659cc1e6298,0x260800cf2874d0e6,0x200ca00acf75a3ac9736317a,0x109987449bf6489ef37,0x203c848124ad1d64b9b30e82a66b62,0x8800cf033c80284e32cd2568eb1c7d8,0x9820033ca1d343,0x9820033ce1cb46b0542de2,0x23233d62b1c23bca128c4468,0x260800cf387300d68d60a,0x9820033ce1cc035a358,0x111c58e6cb64811c1b9ac9f,0x81238754e6dddb2abbf,0x101009c2bd9c121ab3bcdb8a4e7e81,0x17a4090ae48f4b9e694c8e8a81d2,0x4400658e7c0cf201287248e84f886afeca,0x814af2164813870486b30d75f742be2,334526521361302,334526521361304,5226976896270,0xaabc84812f4d0aee411ff2b662,0x220033c0cf200a1215dc82e33fa07c758,0x40557909025e9a905d1ff2a662,0x8800cf033c80284ba7520b87434a,0xbc84812e9ee6091bc2be2,81671514004,0x8802166e9ccd44e616,0x130419e40142625dca8b2cd89a2,0x2f6e851ff863941a7]
def lit69 : Array Nat := #[0x5453ffeb1ffd1ad,5226976895896,81671513998,0x5453ff1ff1dd1ad,1276117406,0x17921b6e7654ef428fd7c7277,0x211de3cb0ea460526b6dcecfca9de8,0x1015424015c392498509983bcb143eaea46054cc49adb72bfbc5,0x202aa28485aa7ae65ec3dfe6501ec9f,0x426259de3cb0ea46054cb6a6dcb0def6811,0x40a95460900515625b8724930ab4c1de7e6302a671624db9,0x120edffbb2a3f53fb34d7c7277,0x10023bc7961d48c0a996d4d797d1fa9f311,0x40a86090b05525679a17bfa03f140de777,0x10023bc79529b142ea46054cb6a6bcbc468,0x8152af03048028ab12e470e4926156983bcfca536302b162,0x2004a1cc2b7871f61d48c0aa9315d3d09f311,313605602492523,0x1100a95781914240154392615660a,0x4402a55e06450900550e4985598,0x4c100182414396,0x88054abc6c120e24c3330519ec8,3585215530088,0x88abc6cc1309091c4a84a999d5fba8fe2,0x9820030494cc5094bf7f096ff6c978e8,0x1304006090712619982bc,0x99b0534ed6a0ecd020f4d11,0x9800db0490f9989d33dd4d6a0fcec978e8,0x267036c12934e99eeb5054be3e74d1d,0x13381b6090487a93313a67bf5ad5dfa0a97c7ceeef4d,0x582690f1bb816f3583f277,0x260036c12090f914619989df5a9ad5dfa0a97ee,0x130400609050e60a,1138872597553,0x260800c120e1d350f41b78bc,0x404186692b8f8fe48,0x99b0524c9a20f418d85fd002f9dd911,0x99b0524cc749a20f5dfa0c6b20e17f4023d49e02f99,0x260564d12098d002ffd11,0x1305b636c15921d331d26883e25dfa0bddd03ff30b7318d641c2fe8,0x9806c121230ccc743e3318d85fa97ee,0x130400609050e622,0x4c100182414398,0x130471d996c3a0660d41bd31045878e8,0x13000a47186a44655a,0x2600148e1cc3306b3ad06a4e7e,0xb04c290af6831d740fbb9c1d61e32a7aefd1d6863,334526514005262,0xf010eff048a186dfd8936f52be953669af8c44a,0x10380877e0a2a450fac36fec49b7a95f4a9b34d7c702f11,0x1100ab818242c058085a862241,0x40e11477e0a450c24bf3ee,0x880708a1583bf05216a18a14901,0x46460acc1808a12312974e49711,0x110019ab81914240160216a18,0x1593d63f3817be7db501efaf9d,0x1b52301f98dde60ec8b,0x6ad8242d41456483c2307d0d89a,0xf08a1583bf159125ea418509eb0d88a,0x35708485a8ac901181dbc362011bb8fcd2,0x8b6ea1b8514242d457a64808a0362455808ddc36e3f3,0x8800b6eae06e145090b14808a0362,0x21483a5125f4622eb57,0x110019a86e10908085a80d29a]
def lit70 : Array Nat := #[0x440066a1b842420207680d28052,0x440066a1b85142420216a034c4a,0x22002db19ab81b851424148085a8,0x5091cf824e7b4a63d5a,0x80aa3228484885773ec16352a658,0x4c0060a473c1ded11952bc435a,0x5c647303928362,0x80e15ee02074e6e2834052c981,0x2e76af5f340b69ff,0x200cd43056b23857b808c074e7b6e2834052,0x4c10018241458a,0x1006450901591c808483ac73d0ddd8,0x5091c8257a49a,0xb8b9010739301781,0x171a8242d6472023039e934352,334526514005270,5350316200006289,0x26081328af844c6271f79a1a,0x4c100182414a0a,0x200c121e241d231e98,0x260030480af84241e648c7a,5226976781332,0x2238d4132d96bbaa23be26fc8c12,0x2e2a23a9efd1ad,0x13040114242d775456,0x4c0023958aeea14e6488,0x4678d82406de237dd5181fcc74c7df4ec1b29a,0x1e106258f9ca9d4adc7de2,0x13040360901b7eea8cc9207ca,0x1d8242c5199906fa760df4c788a9da,81671512208,0x44d967e77853467f8b42efc2de4,0x44038db259f90724f85357a67f8a8,0x2201b64b107585343c38a4,0x260800c128b2cfc83ac29a622,0x207191093e14d18ae9e8,0x4c002c9c3bc29aa93193e61351d,0x98200304a2cb3f20eb0a698,70531334639109,253900182115,0x2238d8ec104a441da143c329b0062505c45e4,0x4248e1501e57591,0x111c6c5142094883b42878653600c4a0b,0x10365303b428a4062ba4,0x98200304a04a441da143c3b0062,0x42488d0a01263c2dd74f8aa0b,0x130400609459220e2ac,0x10385082a25851d77a3f3,0x216854499de27e367,0x92eca1c544c2dc76e363,0x2012d5b04a2c41c7b3d0a1b5c4eab55aa0b,0x804b571b04a2c46071ecf42a275585a,0x2004a24444b080fc3f3,0x92eca1c7b32a24c7c,0x4c10018251648838a,0x9c1ff79669ba8eaff4d734b46cf7,0x212087fff4d547eba759,0x44a5d82c883b42df1abd38f87fde5b4edeea3a3abfd11,0x1100aa946d82c9c5a348392742129b1a81,0x880554a36c164e2d1a41c92767d3a2129b1a,0xd4e4691810809aa7ade660f0b22f41,0x34a110a7ae65ff2c9f,0x356ce469181c42026a5874f5a18de660f0a04f41,0x40aa9760b2516488c0ed084a4b406e3581]
def lit71 : Array Nat := #[0x4f40aa9760b2516488c0e49d084a4b406e,0x9c422ab3cb6a7e7c9,0x1100aa946450b251648839274e884a6c,0x1009425ba0f18e8e221faca3cd051d77a92f85,0x4025ab60963ba890f18e8e221faca3cda,0x130400609459220e,0x2e7cd08dc14096ee711d5,0x2608004e04a587c5356029a953cb4f0df025c0bea5876ee711,0x1304002c9c592230f8a6ac05,0x88065014d79a3edc62b,0x407026029a2db86c6f0f1181,0x27bf14d68fa3633565,0x8800593812911014d59a3edcf0f8511,0x8800592812911014d59a3edcf0f85,0x27a004e04a44405345b82eba5c63f1b18e0de1e58711,0x4400942c940948880a6acd1f6e,0x102ae0609623e29a154afe8b3cabff65,0x1a8248556794c7ed20a7,0x2e2535679a2c963d831,0x130400609459220a6ac,0x9805885928b2441512c2f9f05,0x1250b25235222029abd896dd354cce863,0x40a825a029a89d354ccfcab262b,0x4c10018251648829a,0x101c094888046e6ad393017773dc57b81,0x9e80aa13812911840508dfa631e6a54f2d3b4c37fc72605f01761dbb9ee65,0x27a02a84e04a4461014237e98c7829a953cb4ed30df025e2f8e4cd1e05f01761dbb9ee,0x80aa13812911840508dfa631e0a6a54f2d3b4c37c0978be393347817c05cf5876ee7,0x13d006496a0b2716488c2028045446fd318f05,0x27a12440094a7acd41eeda583,0x9e80164a2446101403a14dc62b,0x40c9c488c0a01d1f6e69c595c965,0x8192576aa2ae8,0x101c0948880a012db9a6572581181,0x27a058e4e04a4461014025bd3a5cd38b2b93aac8b,0x40c9228b6ed58a8,0x1100aac42c9409488c202806cd0a6e,0x350490a94acf283de1ee583,0x4402a1ac42c9648880a01b3433fa82d86e62b,0x2b771001925ab81ac5142c945922202806c,0x4f400b251223080a0161a9d0a6e,0x202c0313aac3785,0x130400609459220a,0x69425024881a2df3043fe3a6a43f278b81,0x9ee4b7dd35823673f5909cb3dd36626b,0x9ee4857592230fba6b07a46cef5f0279fac87e64744e6544c6c8b,0x2e3a350a3673995597d,0x27a0528c164a2c911841d357b716f983d262b,0x804b4aa25074d5c5ad236381,0x125192d1ac17569463b3dd94b465db21957d,0x9e804a364e2c97dd35760a57dd5a6459ee9b365,0x125e2c5c4be69a644b0efa6a421a7cd,0x88012f0358e4a2c91187dd35716f983d2ead322c8b,0x2e21348c759658539957d,0x13d0060b25164ba6ae4af8d8e1ee04f915965,0x81975716a57e8,0x92f162e25f74d16b4c8961df43d66a223ab,0x130400609459221abac,0x4c1001825164886ae,0x44a860827e696794a4b457c47f87fd01e04f2181,0x9e8c17cd07fc8518eb57,0x8805430592c941d3477f59e5292d15f11fe62b,0x44a860827e696794a4b457c47f813e3ae423c381,0x928c17cd18fc8518ecab57]
def lit72 : Array Nat := #[0x189e06540105ddb1b38a86ec52be837231de,0x2505c0ca8025620f2b6c77f7150d9dbe22f0e785,0x217052058b30728dd25e77f21fb8e88d6e951d68f311,0x110a094006b109b6,0x11901283a75509ba60144646e213bd9ea7af3662f829fb4df1,0x4a7a0511b884ef676f,0x210c80941d373aa84dd3cb00a23237439cc9087168,0x285779bbf4059beb2f,0x1554a041ebf927ebb97af8a02bdb,0x50ae83cddfa02cd7,0x2aa10c948090d621374f2c0288cb3cfb6f5f3f5dcbd7324,0x101005bac4c88bcc5c05ec3f,0x2320200a7dbbac4c7150dc45e62e02f,0x951232a017280287fcfb659391bac61cf0ae2a1b299c45e8,0x9410c94a950090d62133cb00a232cf0ffbd7eeb185,0x4a0864a5499abe0121ac4267958174,0x44550aa01282c426795814d9f00f787b0ee30f18fa1,4677626453122792,0x1282192952a0121ac4267960150616e11967968d9ee1ff,0x1282e064a54a80486b1099e58054185b84659f01778b46cf7,0x4a0b8192952a0121ac42679581504cba411,0x42291ae5099e415046c700f32e928,0x1e0a504132e15dd0d3af6defe76f,0x313c14c084dd209918765fdc5a71f59cec54f77434f017f1,0x6278294104cb884577434e1a76f,0x4a0b8192952a0121ac42679581504cba4,0x110a094006b1098c,0x442825001ac426,0x3c0eb505ceaf8c10226452ffc24,0x5a887b1b11a0eff075,0x4428250082cd559ff9b11a1871f,0x88504a017212c6c4175f401,0x442825001ac436234,0x442a26e7c6362274c7f1d77878f8f038fcbfcc,0x110a094006b10d88,6220026344897,0x2aa13494173e049d9f65ae31d64,0x151a020887ed718ea71f,0x10946be887a8df63962efbbbc7762036d,0x4428250082cf0ecfb2c7db2a5867cc,0x6afbc3964838e8d0ce63badb8243b,0x6a483a51cc59d6973,0x1abef144e5920e3a34339e98eebbbd2ee63b,0x446176e6263f65,0x442825001acf365b4,0x2214128041678767d96907867cc,0x442825001ac436,0x781d6a0b9d5f02585dd9844ac52ffc24,0x4489a825822151ef8349890df4,0x110a094020b3550f014c228,0x4428250082cd543c05308,0x4269283c09967aeeee3d97f889e1e464,0x2228d01e21310f6014cb91ee7b3173edc898c45de,0x111a09887b00a65c8f7d0c702d3aedce,0x4428250082cd543c05328,0x221412804166aa1e1d9c14c,299756840577808,0x2504935009416069092f3d66ba7af35f4eb3f499fea41f2595e,0xabdc0219490f0f78d81,0x55ee9201076f1511bb2c4830f78d,0x4a09278a80486b2b7a308928,0x55424a0b034890074,0x9513501056f4400bc7a8ab391585,0x4a08646adb59033734f154f5be7ce]
def lit73 : Array Nat := #[0x94124d402435933f0d2125eeaf1e9cfe8dbd20f4acd7cd,0x4a092466a0121acadb5e889005e3d,0x1550b8a80490af674424bc04b0792b3f357d,0x128249e066a0121acadb5e889005e,0x109278a80486ad0d22475418b07d,0x810744009eb03e3d9351dfe2c4be26e8ab,0x2aa14c810741a400a0c4c2b1de1f0b526a2aa27a1,0x55421d990121ba0d308014188baec2b1de1eb3526a84315,0x250493c0c8ecc94fea0121acadb5e8c224,0xabdd2401888da50cd921d37687b,0xabdc01a36947ee24f65417df9,0x442825001ac308,0x12901242b86aca374979ea7adf4ea0321563a3cf25e,0x157b80c2b1f041858d65,0x10b82999020b50d3166287d38aab1f041dd85,0x128216df13350090d5b6a1a62d224be8,0x55425004a0b3a0d5a401d938dbcfcd74,0x6ce8b0792623c139,0xa8857e96812c1c61f270647ffabab4d,0x155094006e8356812c1ecc61f24c4734f5f1e0c8dd23fc5,0x554250a7e024359d06ad032160f6558f187c9a9354165,0x42500486b3a5a05e2c1966f6630f926b22f0fa1,0x2aa128941d0698c4802f6cc8dc9b34b,0x4229f81d48f067ce37526ab072d,0x1558950083a0dd93591b960f8b13711,0x2aa12853f0121ba0d316819005ed9563c61f26a4d646e4d,0x2aa114fea03a624017ac6a4d6e8d2d,0x1550940200d0138dc8dd1a9ef11,0x1282e0a54a80486b2b7a316819005e,0x128219291ab6d434c5a40188e,0x210d33f922216d513c09df5ec37,0x42a801a67f6a1ab480311a8f1c8455b51c671f4d,0xaa85c5400d33fb50d3166240188d478e42722ada8e3,0x18902058062351510feeaead71f2a4074d,0x9417150090d64cfed7a3169006235a1,865340810865135,0xc4f0025006ad8209adc3c3d94d15,0x10b801283a0d3169304135b8786733d9a94d,0x9410b6f8195266a0121acadb5e8c5a064,299756840577804,0x157b803a3418d0ffd000f,0x22041e35bdc13cf1e00b,4683700634028,0x9492d004223f216bf167da552bf82da9f375,0x129246475a0207a8cd212ab88fc81e7c67d6bf9459ce,0x108081045a2498835,0x4a49191d68081ea33486a5c592e80b2ab88fc81e79cba7,0x110a09a006710457a8908662ab8efc8,0x20404352e2c97405b073ab2e0cc5d776ba7,0x220cb4040e20f509eb21a998aaec162ce,0x44282500190457a8926,0xb506684912a35fc1877a7de34f0bf9d,0x4409a01281c797734849427d483a84b16b5f3d,0x1111463bf00938f51cbd241c583,0x88504d00940e3cbb9a43e24a13ea41c7a58b,0xb921c87fd51f3a93d9d7277,0x442826804867185ea24f1512509f520e,0xb4024f12906b7a19f3d,0x2214134024338c2f512457fc5449427d48,0x88d40e3c9eb218aff89284fab058b3b0662e22557,0x220eb402503883c9ebcd210f7c57d21fe24a13eab162ce3d,0x4445184a3402503883d46690c57d21ec83f12509f558e,0x2d2472b24ab168ddde95b,0x44282500198515ea24]
def lit74 : Array Nat := #[0x56ee1248c80620b241d338a08cb5477a24219b11,0x110a08048670c4165ea0c483a6,0x110a0be01271ea08398,0xa4810ef1b788ff2d93e6bbb,0xb4038b3f790ce41d0ef11fa93f240397bc09619ba981,0x525a0933186ac01f08f,0x525a70af66212a1711fa01cbae663c00961ab,0x110268081c6178c50ce41c12ca3c7877c39cf4ef636f15,0x7e00e5f594d0e77b2d60f812e072,0x88318a8b2fd1d7347,0x4428250018c61597a83120e,4652440117729688,0x23100b7a4a3443866ce5e87b,0x9410ed5f24322acbc57ba0c4860d82ce88de928f966,0x527a82146e533,0x442aa00c4d4907910c3bc7ee58b,0x110a1da80486597a83120d490795e928f949484ef6a477d,0x110a094006318535ea08,0x2200e58bacc5c05f309df6,0x442a640710b13ae7598b80be6,0x4429499a804a070c41ea1685b13946e533,0x116db40407286758b167285ff41be4b96c1b7c1,0x110a0940063107a83158e,0x1282990127167e8af5062b164de8e6b93ac8bef66,0x5a01232858d4e76a2533,0x9452d2501cac98acbbb75917de968c9544e95b,0x4428250018c614d7a8,0x11064049c4115e2c1d8913439da5dde533,0x110a0940064135e01226,0x2d7c938f1c42884c75c116533,0x2204d009387231f9485d392a6ed9d619f8eb88bc3dd7f26f15c57d,0x442825001904d78048,0x88038800d8cc26f,0x18900641e3918ec08f4e320ff9c587ba7df2,0x110a0940064115e015a6,0x110251a01270c78e4afa31d651773bbbdd7e533,0x88134939da72c4a9bb675c83e75dcf8ada3cf,0x88128d24e769cb12a6ed9d720f9d773bbbdd7f8a5db6d,0x44f8070e5e01463b12a75d384a6ee41f8a5b7,0x110a094006318535e,0x220400ce21332f0965e4,0x88504024338620b31113093ce7d,0x2204d00e18822c5811334b196c1ff,0x110a09a01c3104588899a6558b9cb6,0xa4f0018876e0464ea1b077,0x110c45edc04aff21aee76d,0x110a09a01c31045ed88898e699562e72,0x2204e11334b1347db4,0x4428201c310c0899a655850ddccd1f6,0x18949e0c4302001e1aeb077,0x2214134024e18822f6c444c734cab0533,0x4409a02070c41162c174899a6558cbf76,0x4428268081c31045ed897489a84e95632,0x88504038621811350a8dda65589a39dbf6,0x88504d0090ce18822f6c54113093e84e,0x10921966222612b878d8360b3a237a5a4a3e57d,0x110a0940063104d8a8226,0x21248eb5f00338731175df4443462373b26d15,0x941248eb5f003387313e90b2889a1c3462373b2,0x8ce240d49ec03,0x110a09a01219c614d888f09546e92f7d,0x2d10c7ce8bbf69,0x7e020218f9487f0824d83f16765,0xfc04181090fe1049b07e2ce3f36d]
def lit75 : Array Nat := #[0x21703ad7c040e19160ba479d2c1d9230e5fe90fd24,0x10b81d6be00670c8b05d23c51e960ec91872ff15db4,0x4748391871d71e3933d1d619f,0x1282e075af8019c31089748f14427a582519d94bfc576,0x221413400ce18845411e28f4b07652ff15,0x23ad60428b03e3d3669,0x170ca0838b5e4ec1b,0x47667e2144756803,0x2e194107230cb500ef27,0x440aa48cc08510960e3b7988f8da74,0x110a09400631862a08f183b2,0x5a80863e5a7d7874,0x10b86a04225d23c0963e5a6564,0x4428250018c618a823c60e,0x3f00b3810c1ae97a6286715,326774030430062,0x4428250018c614da08,0x845200d12eace23c73ba64483a7ef4,0x85c148032112eacc4ce23c75eb8efcee915,0x2b7719f9662714119c5a87f6d9dfd,0x15bb8c94fc01882cc582d02e282338b54768e343f87ff2,0x4408c89661c504671688a38d0ff347,0x2205f00620b3160b30e28231df9c5aa3bd111,0x44282f8019c31059897566265eb8efce,74877122346304612,0x6a19662c16601645fcb2772da1,0x4428250018c4117b625d5a6,0x8452d00338b408d6fc25093b4938549ecebc968e3cf,0x1034e1c87c6a5f69,0x5a18e4ee10dfa01d4be1f36d,0x475af8019c3930bae769270eee48c3b837e3c3,0x84523ad7c00ce1c98b3f3d2ebad0235bf09424e15d24e1527a7cf2,0x4409a00670e4c59fa2c47a5d75d598f094e15d24,0x22db680722c1664192e819f91cb6897a57ce76807a1,0x2204d003387262cfd162c0f575663c512538574,0x2254e33ad76ebd3,0x1102a8081c3223d5d5bc39064,0x440aa00670e4c61458b03d5d598f0e15,0x4a16dfc00d12ca24b3a716986f2a1,0x9ce0716c2a01f66d,0x113e01c3933058e2dd32461dd0a3c3,0x116d8efc0458289d949dc75690f1e38efe0feda803,0x110a09400632259449424e2dd32,0x4428250018c89651250938b74,0x4428250018c614da0e,0x112a01670589674174ca45e6286715,0x110a0940063185368,0x4428250018c614d,0x128263d8ed402432eae60da276f586e4a3e52d788,0x128263d948ed402432eac78f306d13b22fbd61b928f94b5e,0x4428250018c61,0x220400cbab5bde8903e79d,0x440aa0121a356f78528fdf45e,0x440801a356f74ba24066d37687b,0x88100346893e947eecafa657,0x2205500346893d6f74a3f7d1658887d,0x2205500346893d6f74a3f7d165888,0x220550032ead6f7a2fa78982111,4683700633996,0x208b2d312045e4ea17,0x16be00e696e045b05a6247ca01f23e1c4bf4,0x8814c94fea00670e696ed140b4c48,0x8eb4723a3c03c65a22706fd00e95f6d,0x11075a01c391d1a19f03d0f1b05ab68728dc37e72b]
def lit76 : Array Nat := #[0x4402208a0d25437a19d04b0e3ae1dde4a0c,0x4402208a0d250502ba1bd0ce825877354eef2067e8,0x44653956208e4a05014379ddd4172067ee3103ea3f,0x4400e88239283494e3e0a82587d5,0x2200112aeade39bc1fe8,292594876985,0x17065066c85b849e57ecd7,0x1890575e858d2c05d8,0x2244c3550e449c641314195d7a182230b7,0x88044c3550e0c3bf0dda098a0caebd0,0x8804492d5507db7061df86ed04c,0x12008824a66afd720461f7bc93f414,0x221004412557eb9023238c7def24fd0,0x44200882496aa07061f7bc93f,0x442003825aaa06,0x110e68255fadd341f6fd40660f3175dda82a3,0x442344e6822955fadd347ada80a05a1f7983cc5d4,299617154067112,0x21463e30e32930697be1be44f817b0efe2d,0x1d1ca6669cd1c8587131,0x44200882c12aae1874c4d,389640817528,0x9014caafc651a505c1c196a02382cbf636,0x84334b89cf5d,0x315c32882baf71061b6966,0x110800e096a86320,0x212518f8c38ca17bfc0d58dc37c89f02f907b0efe49,0x6e1d50466a25d3,0x2c390ebd9a7347216175ee276f,0x44200882c121d7d570c3bc2a17bfc,0x442003825aa18c,0x148691fb4499948eb5f85,0x424867a47e4f7c6c37f498fa4cc09f0fbc2bd60ea475d,0x5219e91f890fa24cca4785,0x4278ba65a9cf51,0x2af7650924358cf48fd1a4872f7c37f44998ba70afe1,0x55ee12cfc68d243e8c9f35,0x55ee14cc9f452d51,0x21668df6844f9993e1a7,0x406509259fe68cf48a83fef090e5ef86fe844f49,0xc8a7bec54401ebaf,0x191d14401ee25d3,0x90032c4160966d570c3af283feebc,299617154067078,0x90714a96a80896b8b34d9ee1e7,0x120e29f84537296a80896b0e3821e7,0x4e55fa73c3ee00f6699f9d9eebdf,0x12194e6822955fc61d6e9b94b540b582f587dfd5c40660f317c1,0x480196b4e682c125aaba4e153e626,0x442003825aa33e,72520036034088312,0x1c125a4fa4501e5e385,0x84f2e8d1cfc25a03fa7db,0x4039542496f9e5d1a39f8560e5a5cb01,0x20569caa160966ad5486bf3d2280f473f0ac1e6,0x20569caa1609461f356aa435f9e91407a7bd1cf03fe1,0x4800e08a57468e764f96972ed4060,0x1200382c0a558f22e8d064fcc5e32d45f5,0x9001c16092b1f356aa4fa4501e8327e6,0x900569caa16092b1e30eb3fcd5aaba435f9e407a7bd0,4681518032298,0x12345a0929950c1aa5021bd,0x1202993354662a539e1a711c1,0x425064e7867d6373175d]
def lit77 : Array Nat := #[0x88400d04914a4060cc590b7f10,0x1022723998cc7d349dc87666331,0x40890b25064e66331f5836f98f7661fad7d1f732f35,0x4e66c095e54e233,0x8800492cfca5064e66331f591a36f9814f76c1,0x2210034124b3f58a52030663eb237c,0x110800e096a0c198,0x2200d0591460c8da21d24cc7a6a1280731,0x4488a30669744269978fdf153fe23277,9574894186046615,0x2200d0591460c8da21d24cc7a6a1327731,0x4420088248a30646a5c1b34426bd,0x2200d045391460c8c36fd10e9266350931,0x2210044529018371e69d2284e2c9de60e3ef11,0x110802209258a80c1b8f2cd104535c5,0x110802209258a80c1b078f2cd104535,0x5a991b88db035619f,0x4089c8a312521f304c9dddfe1eb31,0x11080224962a0306e3cb34e925143578a13277,0x88034114e4519c468dbfa4981fcc1ab0931,0x110008cb3a451185,0x88d045283718a45f2d,0x2210044124b15018371e59a208a1abc509,0x2210044124b15018371e59a208a1abc5,0x110802209258a80c1a97078f2cd10,0x4401a0b228c191b43d98d42521e25731,0x1102286951b7e93bb1af4bbb,0x4401a0b228c191a546df6680b3a7b34c7cd427a,0x2200d05914a4060c8d932be59a029ecd31f35,0x80d652b3b31f81,0x2200d049141aa4060d932be59a029c7cf66bd,0x2200d0592cfca52030646c995f2cd014f6635,0x440155a09259f941aa4060d932be59a029c7e14f66,0x110800e096a0c1bc,0x111a0a8306c9706d68290f4116c657ec07,0x88034115418378f0e20961fa426,0x111acbf4c95e8c47ef6327711,0x442006824962a830695710bd,0x442006824962a830695710,0x442003825a8306,0x48d168249680c710a921bd,0x90114a8639536273e611c1,0x2d39616a6cc1f8,0x1102a129460b539e2a7,0x88114d094a38c5920fe54d,0x110800e096a0c418,299215818179945,0x112b6228c19710a598fccbd0716cd2c66,0x44200882c1258a80c91095bd,396536314604877,0x4428c42978112d4171b1,0x110802208a4a52831c42978459ac11,0x80d304d62834c40fc8bbf75fbbbc6d61ebb1,0x110802208a5628354a0c91c42978459ac,0x1115582616051881f9121e8af57,0x45b6d0450cc81a74138d6ed57500f62663f1,0x2d24b243f82cb802c54e057,0x45b712d0492c50cc890f0d3a09f81addaaefcb2eba807b1,0x442003825a8310,0x8800542540320a353da36c6265e5d3,0x11000b258a81cda35831,0x44002c962a01970176b18,0x1100682c9c059ddac9585f86de6,0x116dc4b4c1309258a30664413f035bb15dfbe965d77a]
def lit78 : Array Nat := #[299617154066956,0x408824a64afd7a1427a198,0x8910497ebcbbdbd248dab3689ffbd,0x21120d77b460fba7fdc618fcaa5b,0x880441609194ff5e241aec2f6f492223209f57c,0x11080220b048aa1e406,0x100299fd7a14264d581,0xb5814b12c3487b523f23ea09cbd6a5b,0x1609e0521a43da90f91f503ef57,0x1682c0a58961af10c8bfb523f23ea09d466,0x11080220b04962a8790,0x20441248639958a81e852109198,0x91ac2c1896f2e9084f68290bdc467d4138ffe6,0x2124c4b7bb63467d1ff8d6fa,0x440220b04962a078146,0x40890c6b1501084c8bdf4f20d4d8,4681518032296,0x110801a0b048a50c691bc50818,0x4401a09258ab8c69190e9278,0x44200682c1258a52e190,4813707081494157,0x120008a5431c424b2a60539eee71a9c2de0,0x11080154229a12943395c45424b18,0x88400d0452572b8859c483c01e5ff826,0x88034124b188a875259c07ec86635b,73148719254,0x9282a4dd8669af8ce7e977b1,0x2044125912828ed4624be8,0x11080220b0494476ae152e1a6,0x44200882c121dab854b8bde7731bc,0x2414fd87238fa97388c0222dacf7bd,24279802839341,0x240053f61c897a4cb987118c7a,0x1d1635e4a2a5c304d4a44e16f00f,0x16358542d233952913d885f32f21,0x18939acba4ee633c3e16e9f3,0x16358494cd0b48ce54a44f621bd,0x21348ce6c430c75d,0x44200382a8c606,0x2cac20aa5c620570cf90aeef6,0xb0b898815c0169ff,0xe8b0e4a5cc3898815db601e1ff,0x4401a09872250532e61c6431b3a,0xb29cd24bee90047eebbf,0x2c6b092a138fb480d4a44c876bd,0x84a2d202ea3af5d,0x2c6b092a138fa8a9700d4a44dd4876,299617154147096,0x80c3912987b3907c75cece30fdfa,0x440155a48c697259eebf19f577e3abf1,0x2200734125d2634b92cf8ebbc3dd7e306edf47fe9f3,0x110205b9a69787067d215dd92df6,0x110800e0ba4cba978706,0x81324b0b20f93a,0x90ca734c13994719892fb9d7f20088ece5efabbf,4681518033548,0x2044c132505a9b60,0x3a2c2a2029ef706,0x84ac7cd2551b9c47da90e6,0x10024958f9a4aa28e3ba453dee40fc3fe8fb85,73148719274,0x101a4b2252a1677a,0x18955609841a61b60f80ae9f0c6,0x440154a7ed05921ac947434c3704e98bea42cc]
def lit79 : Array Nat := #[0x44022090c64b46abdda35b04d8ebc6,0x4043195007cc058,0x8802a94fe2092250528368,0x4401ac89414a30c7a,0x2c6b0a86e69706a948990c2df64585,0x1100550922551294b9c7d198,73148719238,0x11195542a1294b8058,0x24329cd304f2471dc624bce5efb200bb9dd7e9f3,1142948738,0x120039e616abd44541bc76,0x403b76af16db909,0x90056c93ce15dd79882a79406f16db9,0x4802b649f1270aeebcc506535aa79406f1,0x4802b649f1270aeebcc506535aa79406,0x144d815a76e9b9de62af51152409b9,0x120039a53bbcc6cadebd2f222a4803823ff6,0x4839e51cb589ba3fec3f3b35d7ce1e7,0x240070aeea9dde628f55240db80b880fb547fd8da9f3,0x4800e1579881052d51ff61f9caf61e7,0x289b0194e1553bbcc40b74a1dd490070753f390803dddf077,0x201c2aa7779881643ba9200e0ea4200f7778eec0ae71f,76701993991310928,0x2032d6c93e2775e6205aa05,43143256118457,0x4800e55798a16a845251d4646,4681518187946,0xec86a09abe79d75,0x402359c1b02a0c7a1e7,0x22002bf2c40dc8ddc74aae05b09,0x11001553bfcb01a840a8f3723f797b8e955f6,0x8800aa9dfe582a05e6e47ef2f71d1109,0x91a324f810b94f58ec75cb0eba3,0x2468c93c5766064b86a0baf372b23b1d775,0x1f91d773976d40600b,0x110800e80a41e46b9,39841035448081,0x9112d3db3406e4a05931b65975,0x90044fcbcc6c994c6c365911,0x409d4df0d0e3f3,0x8046b156192e5933918765ee78b5b3a21cf50425dde00b,0x440057e2a04b267230ecbddf0e78b5b395ef94f50409730709,0x8800afc5093e0542c99c8c3ab2f873c5cead9d3794f6c,0x110015fbe4ca65093e0542c99c8d80eacbe1cf173ab674d,0x442003a8290391b659,0x442003a8290391b6,0x9000ab10325d47919b53d7e728fbf5475e3f3,0x456064bbcb6a7ad85d75660e7aa0f,0x110800e80a41e466d594d75,0x48005775880a5c3a8b2f5d3919b53d7e728fbc75e3f3,0x1008d62bbbf2f40c9750e475b564af6c3ca7aa0f,0x110800e80a40e466d594d,0x3b3464a0320b8be775,0x110800ea0a40e4659,76701993978302022,0x11003854dcea7760a5241f1cbdfc,0x17b64350597364d75,0x1200798597364d11,0x442003835051e4946b2e155f64d,0x1d9c94033ebe79d75,0x2032d6c48afcb10145933990247c72f75f38d4cc56cea0f,0x442003a02903991676,0x17b2647304d403c4dcb0e533,0x115798d980a817991653d6e60da9af4775]
def lit80 : Array Nat := #[0x151e92ab1997975815f3c31e1ee587,0x98a8f49506ddcb1955e1ccbca18dd6057ce3df,0xc85cc6c655e540604b,0x24042db99c564c5441836ba2290778af2a0dbb9632abc399,0x46202515d11d0af1c,4934648027225354,0x9017462a20c1bf1663e92b02039329abc7,92889519754402,0x1299941164be8b8711ba41dee10d4398172be3,0x84a325d87fa08dd20ef0681330f7477b6dcaf9ea,0x15046ef708681263,0x90175318a88306fc44587fa3c1a873b5958101c99,0x425107b86d40722,0x480ba4a6713151060dd9e222c3fd1e0db5958101c,0x1202e9299c4c544183767888b0ff47836d656040,0x84a20f7095fec5c99,0x148c54634e10d81f2c622c7ad9d7cebc7,369940695106424,0x2a0e835de0d8a18e58f027ad9d7ce8ef25,0x120a5298c54b07592ec3f63478b27c21b03e58c4353,77103875426164,0x2100f4b28306d744aeab2f71b380daf2d5ca6e3e3,0x118299650b045565ee03694f15ed10f6a907,0x8c14cb26285822aae0d9c06d29e99,0x230532c98a0ba22aa53c3534d,0x460a671593142c1d115570029e,0x8dd606367888ca80b23,0x109c5412ba3aff406d78350b6907,0x8c14c3bb1cbd2661a387b8ddea,0x1014bba824f557847ea03bd,77103875426112,0x10bb642fd4c6282e88cbdfcb86a752f9ca2eba7ac7c6593,0x1182996505d1155f218ef1472f,0x8c14cb26282e88aacbdfcba18ef2f9ca,0x109c545d475fef8353a90b76a907,1204748053533,0x85d28b8a882e8e8d540a1,0x11825199c52ee82e8e8d540,0x7b665940747e003ddde8fb8926eba735,0x10bb5827338aca882e8c8e8d543c72f7fdf3ea1,4706047084,301187010612,0x8c14cb202ae0ac8d36f6261ee5219dc,0x2305338ac98ce80ab82367,0x460984a7ee2a213a0003f8,4706047040,0x1150945443c1d7a41f623832dfcad4ee7fda1,0x429a746c72325ced7b281dc,0x1150945866315109df075eb195a9dcef0f87392aea4a,0x84a783af483ea0da1,4706047092,0x42ed61996544277c55c129e,0x8c14cb2633be2a948671d,4706047050,73531985,0x1e8e3900483450477c2b922c7c9fb69529d495fcdb966289,0xd004902092877ca453f6d3574ae9c6be76b,0x81020c7c5aba735,0x2405d1c009615068d2b26d0c1c,0x454e39a2b4010a7904949add62e5d3c45e2,0x905202700214f20929355748f0f75c735e4c,0x3ea100824d0eee5bebbf,0x1006df03c835bbc4b7f14ba702ba789,0x420095e438907bbbee]
def lit81 : Array Nat := #[0x120201e8e004b0a81049aaba775c76,0x454a4e61120d1f9a8786c8f2efa8ecc,0x4011ef985bf18ab57,0x22a52c6be8e5bf8eb080240f20d543c335,0x18217a4b574ef87,0x48290138010a810494a15aaba77735e4b4c,0x240402c6be8e004b0a810c2a,0x2cd3b8ba703bacf789,0x109257925b641e537,0x42b1031a59a6ee79a3802e27776,0x90100b1afa38012c2a0430,0x1004920586be5a8bb62a5f1905e2,0x211c3ac2009240f24adb0d7cb5c,0x22a75012008540f24ac7aa738738d7da62eaa2,0x45404ea024010a81e4958f5e54e70e7698baa,0x22a02ca1208f004257925679692af263,0x45404e610042a0792563dcd79539c39daa8c,0x4808058d735fe8e004b0a810,0x2169414829395455eea1,0x460138244812403e6dc223c752fa30c34620f89,0x12a04900e3c752f868ed441f277,0x11880801064a8107070cab6,0x89030957461fcd25a9f3,0x11823a8090049204149c60e76bb735a1,0x1188080124790703176e2392f1e2,0xe8130201ea354338f1d78edb73277,0x46202004192a041c1c32a,0x11880801064a8107070c,0x3ea00903cc13e3146eeb57f9,0x46202004192a041c1c,0x4608e4d1204aa436677735757fc7e3,0x460045db9afc497,0x4608e01344819167a9355326f0d9b0bb73bb9ababfe,0x11824d1203d4be62a93bb9ababc356f57,0x46004f98976e6a41f,0x8c11de21202689020a4d7cc5532d793786ccc600a63ab,0x2304778b0802408297eb5f313c3ea5d7f1cf96bc9bcc,0x11880801064a81070,0x235000881758c892e6bff,0x42387584012481936f2ce6c35f8d,0x230470eb0802205d76481e5b64c736,0x46a001102eb18bffca2,0x2310700215a2c9b415814c35,0x46202004b0a80c,0x230402689268acc33d9e32478753d2f77,308415160304288,0x423a8004294a5a13188571e,0x423996809004b0a529684c6215c,0x8a9ccb45680212beb10ad103e15f74c1e2,0x480804e004b0a51f6950330,0x13a800491461685fdc86391f9e,0x8524fa0010a316d9db2892,0x139979680042d43bb1748fcb2305,0x429279ccbcb40480214a2092630b6cb20f35c,0x2730b280248b1fbe17f735127fd2,0x22a730b2f280212c8a30b6cdcd168e2,0x203a328480248b6cbc9cedb6e6f52,0x8973e1d9865d38189,0x24040335f38012c2947da540c,0x9480332709ef,0x424d5d4267ec33787a7af0,0x40124e0e76b27fd2,0x2008a1cedac52e99eb490bde6f117,0x10386b156467acc7]
def lit82 : Array Nat := #[308415160304272,0x10b4a001102e3252882624e65547df6,72133677500084706,0x4838012450c69d1caa8fbf4bbbcd6e,0x462020041929441330,0x4ea001245185a17f93c863ba2,0x118808012c28c71e,0x46202004b0a31c,0x8c404008ba5288262cd168ee,308415160304268,0x4090b781ddc7dee,1174948784691,0x8443400248a306cb4f78c91dda10ea7470,4818986879754,0x271cd680c4c1dd4897aa8273da669b3dcb70,0x22a11c59339e521a2b40110a687b6260f22eb0112f550,0x462020040d812fd,0x462020040d812,0x2405a501a733a8f5ca1,0x1188401102e63aad0bf11,19275947508576,0x108b264340085375710,0x462020040d49c,19275947508592,0x4e6500461d5685fa6fd2,0x4e65004612b65a8bf4abb30e2,75296669996,0x157b949c1ef1d616521ad004bd921525c,0x4808058d7d1c0085245b4a842b501840b,0x242d28334e68eee732253d600bddcd,0x90100f6b1afa3801274a4a9508580c,0x480807b58d679be8e0049d292a542160,0x454e65a2b401095f615a5143e60edd8207c2be2,0x1091143efb095bd5,0x9484d681264a8db9081d756c9b,0x1215ee520279b38012f4a7d856945d1a87cc,4818986877616,0x1ed0f7f2d68d9c49d5a0,0x10a49e732f2d01200852db2c835124c63641c,0x139940116623fe40f6a2,308415160165138,0x247470025e92c8b28c02acedaba2,4818986877580,0x46088404d1245b67839dbc3d2,75296669962,1176510468,0x42e93704064c61787514cf6,0x2405d1c04ca6080ca1dccc1,0x23101004b821dcc,75296670384,0x211c7340122c6309211a8b23f254e64f5209f3623d,0x9c73400518c38d28b23f120d9de827b947eb1b,0x8471cd005294b18c0cb89211a8b23f254e64e483,0x120238099f694a58cb1c490,0x2475400b30ccc4b2418fb9cee2,0x4620200a32c712,0x8d22c0bb161d786bff,0x4620e02650a59805ab576b8b0f94c3fe49,0x118808028c05aa2daec1,0x118808028c197016a8b6,0x409984abea9ac8fc5a7ef8d,0x4620e026524598054abea9ae0fc8ef,0x118808028c05aa235c1,0x4620200a3065c05aa2]
def lit83 : Array Nat := #[0x23101005180b5641a3daeb5c1,0x231010051832e02920f6,0x4620200a3016a6d35c1,0x8c40401460cb80a483,308415161748252,0x454238e42402558c6065a58d96a08a92483,0x13982d677b36d7bf27f,0x4e390095661a490458937e7db,0x22a5271cd000dbdf495661a4904549ba2,0x157b94e8724202d5e45997e8b7b70d7db6e7e,0x740959a694115e6eb9c9dcf129fbd5,0x4a74095865a694115e6eb9c9efeee789,0x240402700b577d2591632c69241176,308415161748242,0x1185423984840989566814f62aae,0x4e013665186814f62a9d5358d,308415161748258,4818986902316,0x4857b949c03ec8b317ab234549c,0x423a6570e3a7340133e94b183b7611526a23bb9dff6,0x58e6b871b3ccb30ce7635035,0x8a8474cae1c74e68006df33e94b183b7611525241ada2,0x94e940492ac8ad2b1b41a6db9c92a632f37483ddceb2f,0x4201d0e486809016ae4b22c65ea2b2fda5636835b36dce495319,4818986902290,75296670348,0x118221a009a459867c648f0ea5241d96af0dc,0x84012f11ab2f907bbbee,72424993305315038,0x20718ad2c8d65ecdf,0xfa84012adc007e5cf8a9eb65faf0da4235156465d3,75296670354,0x28071dd828ddd77ef7f,0x8dea12e1c8404d996e22c99738f0c15c,0x8a84720268d9d4916973829eae9da89fdd8ba6b478cfc9bd0,0x7d420389739eb51acbf,0x3ea101c629ea2fe359eeb47,0x7d425c3809b3712e7c54f59eaeb4f0f8d,1176510474,0x8c11cb7f39590813069887361d5241,0x25271c80c48b2fd068b564a9c4b2f,0x949c73ca03ea1cd8914997e8345a8ab254e2,0x4a4e39018754906937eb64b2f,0x230a847164d6fe72be521a02409834c612,0x68014403ba82883e16eb677a05176bc7,0x4638868014310a600b6261eea4330511,18382976,0x2305a2dfc868047d6fd1483c748471ea1,0x46a011fe7c624877132804590620f5abc2fea527913d77e02f,0x1182396fe434023eb7c90c484720,0x42f1a6a4191790df6,0x8c405218264a34e1343,0x4620290c484730,308415766274332,0xabdca68047f9708d64a9a24475d5817f2,0x12023bc25304694424ef0af437cc1f0,0x18846b2568ff817f2,308415330066708,0x230a84710fd2303c74846a0753d,4818989532292,0x11825bf90fc3c79b0,78954436166791745,308415766276508,0x211cb87a011f18ff3e907c662532cd64a08b26f207c2bf2]
def lit84 : Array Nat := #[293138408532,604491011843969,0x233cc11042a5183c7dae02c21d1,18760858144776,293138408512,0x8b6c14ef50143bad1d953e644fbd09,0x220b6da458814e1532e478e3cf5101d90d5aca1,0x4419a458820538cb91e38f3d4404348,4580287633,0x8b6da1df511014a523aba33edbca3c7,0x211c64ea7ed7876a3bb51,0x847013abd739dac3bb61,0xa033cb471822028c132337a9d6d5ebaca30d6,0x17508c55b529b9a1ea,0x5e5d4238cf5115295567794c6d647ea0351,0x1120280a5a131017a3ae47fe2533d9,0x882db7568238a304405296855580f3b7230c0ae1bf31b9,0x5d4238ca55534fa72cc53e63bb51,0x10814e0149d5abaecb7d186e27e7,0x44406900508a1ea75b57ae8c3,76844472549380769,0x11021550ffe953cd,0xa03042a5480284291ffd1de5873d256005f1295bd2e,0x8cf2d0e8880c4b2148ffe4ac256f459,0x44406900508496,0x8831c61092f29c98e6b3ad6617f6aabf2bc3,0x8880c600a10a47ff5d46192ccb11a02f31cd,0x48494c56591ebc3,0x280c92f2ead1c2a608814a4291ffc958e54e5c69c98cb3f459,0x383423a4480fe68f017b9,0xe092d643a708a3044020a7f63063d68e27ec90f5acd38901fcd1df5ebc3,300173720896018,4690214389000,0x2a4e8eee5be4b399,0x111a8823805276e6d3169907807ddceeef903bafd747763c3a1,0x44182394cd67598b4da8cfcaaaede17ebc3,0x22040348d9d5576f2db,0x110608e014cd9d67598b4bc3de2e3bbb519213d,0x44406900512cd,0x26b8040a700f16a4b3f58fbeda05f85f9fbc88e8c3,0x135c020538c1101e2d716473b6817ec7959485e44709,0x9403cb017da6c,0x1e06081774e15f0c1100e66f16a4e2c68f3efa39db4cfe05f3d,61591490456073,0xa033cb470af860880733792d16,0x88365bbc2578028e441fa4afb082763,0x44e060854051ed0c5a46ce4ac6ca08c90aedee,0x88101a18b48d9c672576e9f755,0x227036416ef09c578028f68e0f0e20e62f173d,0x42f220fd54537,0x28a31927201ed3aa98,9114949532142,0x2f203da7554b7c64853f65cf3925,0x232484f69d4a7e55876c8fed,0x1e0608e7b4eaa94fa7eeb65565786c8b,0x3c0c9390473da18f554a7c853f75b2ab2bc3,0x6208078b7473a95c9ed,0xf034411c03c5ba39d555b2ab2437c9,0x1192720807b4ea53f2ac8fed,0x3c0c9394411c03c5ba3863d5529f1939ad9559,0x3c0d104700f16e8e0f0fa96f8ca7ece6559a7347c9,4690214389010,0xf06a3b5317f08e2bc01ed97a695391b9d0ccfe3eb3d,4657937608731145]
def lit85 : Array Nat := #[73284599828,0x220c518000b16326c0deb27dfa,0x8cf304410a94601b5cc58bafd1,0x883411042a51822000dcbd3216366c09,0x110628c000484958b16e80de9f7,0x8880c60002424ac585335ba,0x444069002334f56,4802779533593917,4690214388266,73284599816,0x44e06a908e2a40006e798c1fd4121,0x89c0d5211c54822000dcf3c5c7871073d,0x42f2e883d4537,0x28a3180b9ed1a98,0x441aa422806e79e1ef17d1a8a665cf25,0x3c05d270173d5168c66556f9,0x2270335105d27000373d5168c66556,1145071872,18760857685842,0x11126208a30443482199d94a76aaa3bb09,0x441a208e28c0d99d9459b550f94ceca1,0x444069083d52e,0xe0c7369147454a904434825636d5477e8f9f658d55,18760857685844,0x441a20538c0d99d806c0981,0x441a20814e304434899d806e09,0x4150ee7875a3a2ed9489e82a57,0x56ee0a75280a1dfc4f0f02b4745d933e859489ef77,0x890440a72c46c02877b3c4f0f030c75da1,0x220d0441029c1a44cec02877f181,0x230461092b003a30acb1abd33959,0x46811421528c0d58825600745176cb1abd339,293138401341,4549078791433,0x5019e5a38c60dd573ddd67634f978d4,0x22db750814cf55a96ae95538602bbf09,0x28a3a5a8b5eef03b2cfc07c58,0x15a94b7659f80f886fc4c6a5765,0x4222a3dd8086fcd0e26b,1145071880,293138403154,0xb1cd17c110d7b56b745155,0xe08a77860886bc7bb2913a42a8a0e0b6c0fd0dea3f65,0x382285c2715e18221af1eeca44e90aa253741c16d81f903ec50dec83,0x9aa286ad5de2d63602fb88cb,84982248204076,0x11066914205e13bc304435e2d3ddb55409,0x1e0608a78b4958db41959,0x4d4a78b6146706c,0x1c1141454358d9496bc28cabff0515e8e765,0x1e0d7045081454a0d78b58d9496bc28ca54d9076277fc1,0x281ae0d0a94221af12b1b292d7d067c52a6c83,293138403156,0x1138191620b84af04435e63601d909,0x44e021159e1b3ec028bfd9c11981,4580287549,0x888a31b20835ea92,0x700bc32aad8509,0x1e067909eab65348519c1,0xf0f213d56ca690a3242afffdf9ed,0x7819e62ff10473d56ca44e90a33e2c83,0x113819a8820d78b6ad94d119ed,1145071892,588836750345527]
def lit86 : Array Nat := #[4580287617,0x11064508a0d7aa0194fbc3de2e533d1ed,17891748,0x60290a6074b575ebc2ff656,0x44406200512eae,300173251134650,4690207048978,73284485140,0x110a42980028f7d981,1145070080,0x11062c9e43a788e38ba14c352,0x88931042a5214d0664376d5512a68ef81,0x110680b268b1042a5214d0665865033901a733db554,0x8451c5d056487ec03b2b3f5dfc31d66856ce42f,4580280449,17891720,2001554127701,0x119272dde12910682c46bc9bf03473a,1145069586,1145069588,17891712,0x4645e1290e682c009de39986ed0aa68c83,0xb1cd1635e0dd5d1d1c55,0x785865db547d6ceb,0x8832285c22a521cd058658d013bc5a1bb6a9ffd4,279558,0x624008c2be5d7b8c08ff05b161,0xcc40011851df2ebdc622f07ae525f68158,4506381647162199,4548847089929,0xcc01593165c4ab69,2689712563,0x32f748c5d61ab5fd5d1aeaf0,0x334bdc048230a397588326816e92f9cec9544ec2a3b49,0x198800230a39883268146df25ff5fb0,0x523181b7f2e0b0ee02ef2f,0x4498801208c28e5d620c9a051b7dc4aa2761,0x198048230a398832b1a05b9eeef6f49,0x198800230a39883268146df25ffb0,0x331002411851cc41976b51028dbee2d,0x112620048230a39758832625f6b51028dbee,0x5c39017ac424374109,0x5c08ab115691dfca02f66fa56d75eb2f,0x90e04558c02ad23bf9405eb337d2b6baf,0x281002411852eb0c4b691de4b1a02f5ebacbab473ae8f0,0x142620048230a39881aadf549,0x111020048230a39881a,0x2fb2f701270230a39758b180d58976493d37a92f9f8d6,0xcd2f701208c28e5d620c98976493d36e,19913640373027,0xbecbdc049c08c28e5d62c6035625d924f4d5ba,0x17d20049c08c28e5d62c60c989724f4d477be7d6,0x4440801208c28e620,147909068583,0x3310024115064c508176ae49,1282234277808,0x3134230c5637e61d9ddc79e957,0x19880120874c2a0c98a10de8176ae,0x900383a71d30d6a77680f7c4d5c9f7f0,0x121ca0548075b0bf,0x662004821d30a832a9dd628437a05da,0x2a00904531458817b95ae,0x444080120bc298,0x1e1401c08c82a11e9eeef6ff941696]
def lit87 : Array Nat := #[0x6600abb25a6c,0x1e348920008cabe505c725a47d69f339,9013295286397783,0x789880021d30ac5abe505afb0,0xf131003810e985418b508c97fe505a,0x3c4c400e043a6150628dcce,0x407021d2a8696c3a61,0x80e18550b1f9c7e71f7752d7bbe492a0bec,0xf0fa400e043a6158b150d2c723f3c3a,0x787d2007021d30a80d6a7762a1a58e70,0x540022a86965cda1bec50fc97e46e6e,0xa840010ec8550d2cb9bb143f25f91,0x78988012087642a0caa7762a1a49,0x3a10038540abfa1a31754afc6dc8aa7cd3f7faa2daa7739,0xcc400e043b21502afe2a1af8c7061,0x330010ef98ad445c7d6f2791,0x782074e650e23eb251139,0x3c4c400e043be1502aff162a1af8c70,0x789880120877c2a0caa7762a1a,0x4801c08c2a0a2cc166109,0x10127022a8407a6d982c9531f9c88c94cfa,0x90024e05e1506524fa101e9b62c95361,0x32f701c08c354db08561f9f482b09,0x1508012702f0a832927d080f4db16,0x33045509b63aa07d7c6bbf,300175269048074,0x2fa400e04614deb5d342c727db,0x2a10614c8f4829aa54d3dea1f61,0xcc4009043a614deb41ef49,0x31201853674c41efa222e9f309,0x3301214d1928c34e58a920d45e497,0x66002f0a6f6c6ba620f7d1f74e39281ffd61,0x331003810ef8537b6341effb0,0x130a7a4d5367f27bd0de537,90742695851395674,0x9003922c72423e709,0x111f4049c096353d5a8822c67215,0x223e90024e043ab1a9eace51005822c662,0x447d012702916353d59ca208b1999fb0be7f2,0x1110200482f16c0e,0x9ffc801c0a429bd58e7009,0x5f40702bd914d5b0a067a,0x4440801c0af703edd032b238aa7f60,0x444080120bc5b08b2,0x1110200482f16c22,0x540120a4309ad8515aba37cfa3cca9e1e3d5,0x444080120bc5b0,0x223e80938114acb9b23fe47ab823a80d44e,0x444080120bc49,0x18900230a7e235b8a4bff4e,0x198070230a7e71752bda4be8096d61,0x3300e04614d89bf6295ed5fe59b09ba2f5,0x129f925f1016caaf33277,0x6601c08c29b137e235996dc715d525eaff096d2dba2,0x198801c08c29b137e3523590a38ccb6e2ea92f09,0x198a6f7e718125ea340c94cfa43ee2b277,0x5098801c08c294dfb0,0xa4114fc9ef437e4f7f4d986ace,0x1406aff239caf65878eb878ff62,0xcc07c47f243d054f61d885ee,0x6620033e2bd91ff2a024a9ebc361dc17ddce00b,0x8d5fe2bdc21d43e1eb,0x662004821d33e3efa7bd0de47fc846e587a0253ee54f61,0x142620048232c4df8e4cbe7df473a7be809]
def lit88 : Array Nat := #[6740984745254,0x426b498390cdf4ad8aa1006bc07f404e7db,0x2100235a32e04143771542001fd,0x108068815420012d,0x315c84008d68cb8103a50ddc550,0x840344368ac0a22a72d,0x11a54201ad3020a485744c60,0x62182004d08292,0x10806b46520a732420fd2d,0x10806b465c0829c420fd,0x18ae4201ad19702074a710,0x2100d604392301cce16ea2baf,0x10806b465c0829c9180e670b7fd,0x11a54201ad3021c918004e66baf,0x469508011ad19702074a72460,431423023694346,0x4601ad302005085fc2de8,0x8c67f750806b465c082579f7c06d4d1e687412,0x40c088141c1dffede8fbe8,0x8c67f750806b465c0881b53479a1d0,0x5ad19703efc0fe452,0x2060440c1a30b77146f68,0x2101a60440e8c2ddc51,0x11806b665c2060b1c52d91fd266b237dbd79c989,0x4601ad997022060b1c217d6a96c8fe9337dbd79,0x4069a7a1afa1ac89d11bc0fec1535708ff8b0ef2f7c89d761ee00b,0x8cea035a32e0440dad82a6ae10beb54b69337dbd,0x2d61662a6fe10f93129b3,0x11806b01afc0c163842f52d91ff1537efb08779c989,0x4601adb022060b1c217d6a96c8ff8afb08779,0x2d7503f35217e2a6fe1deba00b,6740984745276,0x780260e6210273c54a,0x5403044198a24034e78ddf7404e9bb,0x1194080d30310812,0x3c0404c5d07077ffa8c7,431423036261136,0x46a5e00d3031220390bca,0x11a97801ad197032452,0x15020346569307de3bf70cb6b29cffd,0x4650201ad30307de3bf70a,0x780b4c0c7080f0b751,105327886644,0x32ad3cc50809896d4c77ce5762644e1e7,0x270096b26d76264c94ad955f6,0x8c034f24c1032025ab2c9b5abca7d76264510979c97d,0x4200e2004b5936bb13264955f6,0x406a85656af29f9144244069f3,0x4608069e498206404b565936b5794faec4c8a2135a8c379,0xb14233527329f903d600b,0xca80d314232025ab2b573994faec4a05e4510949,0x46957108069e412608ea0012d,0xdc840344189ead5e459,0x1b908011a79220a25313d5abca7d76a7679,0x234aba84008d3c91051298b12cf68,0x310c51eddaa13ea1e7,0x407a6489558f7b760a6a80ed51e612c7b49dd48eaf6,0x310c03d324512c17a7b760a6b27f554076a8f30991158f693bc9,0xc433c51eddaa1200b79,0x18860801264125882a0,0x447925aaa94d8579,0x188068e5a8574157ae9aa4311391559,0xc4a0022472d4329f5d94bfc82af5d37c4472,0x31280088241b739620aaa8]
def lit89 : Array Nat := #[0x5400439628870537c524e76,0x150011629360ee720aa1b,0x20081b739620a25a963783e30a529309fd9,0x5400439628870537c60ee92a1b39,0x150011e4836eb10512d4b1bc10d7a6f8c2c1df2,0xc4008f24b1155cb234d853979,0xc4a0023c92c41553edcb234df1855ebc1de439,197727097,0x189c5e3ba21bb876,0x2a00474630775bd815cc4e6571135,0x150039620a3183ba44d6f621761,0x189401e3882aa7d591c9c259719,0x6218200499049620a,0x8071172ec3df6,0x2034f2441f7ed766e5d892bd817c472,0x5d4069e3883ef9ef4f463b375121cef6,0x467501a79049820fbe7b3b0871901e9866636bb2b3fba8,0x2008f2093041ece80aaffab54d4fda18f2,0x203c740f480f56b7280d1e61324c5f6,0x8cea100234f2092c440c01e0,139456514536,5911217241242137,0x6218011039620f6a99f91ae17a,0x40112396f0f6a4de5615b1ff2,0x62388fe21755db1fe08e69f,0x18860801264125bc,0x40112396e57afca7d76a3505615ac8d372,0x2b77182004412396308,0x1e0040e32015c53541a9bd2d,0x46e0040e32015c5b8a,0x406170e52939aaa8c3b3b602ec37,0x3c00718529376eed05fb5,0xf0008730606fcb872949bb77a73555b76,0xa810081c67c53758b0dece5d9,9060095900888127,0x2a0402073067c5374e82ecb0dec,0x526037e299dcd556d055ebb34e44e863,0x540804123983037e5c394dd3aaada0bb2c37,0x2a0081cc194753a0b63b30bf87788bec,0xf0100224c181bf26cca677a73555b414d3ecd311798bc3f6863,0x8ca04008f20930606d1026cf2,0x2a00f312162e60e02f435a7ce22ea8b55,0x46a575e0078e8106a4e5e546e8b3174f9a7edf754756b1f1d,0xa8004a2a8fd7c7aabbf,0x8ca00f1cb06c1220d4962cc56b272f2a3752fd88c398b80bd0d7117,0x8ca00f1cb181b04856c62b2db2e,0xdcd2f003063220acfaa2ac7deaeaa8c71d,0x6e697802660c644159f54538dac7deaeab117,0x6e697801831910567d51563ef57551d,0x11940807a63963036090ad8b6c,0x6e69780183190d50567d563ef57551d,0x4650201e98e58c0d8242b62d,0x4650201e98e58c0d8242b6,0x2c408242ab0671d,0x2c1922aa8dcafe1f311,0x806486a7db2e78ebd6ae63f,0x3c00c190486a4a827dba98ef8290dc5cf55,0xa805102afcd50485653e6a30371d,0xa801944125e9084ea8ead4577f921eb45,0x983321a9f6d1861fb,0xa80194412477ef4842754756a2bbf45c9,0x4650201e9904963036090a,0x1e0011e3983037e5c3a6ce4dde9cdb955b76,86145615598593403]
def lit90 : Array Nat := #[0x11b800478e60c0df970e9b39074f6777736e55,0x15003981955f98c802fbc3618ac7767e7ed41,0x88618955f5784777db01711,0x2a0021cc1940cfc6320e9f7c04aaf76abeaeaf87d76,0x111832019ea4e521b1a1ed11,0x3c194403322295ef8486c687b4c7e953bd,0xf0008730606d100cfd25cfa57be1e521b1a1,0x119408011e99049630360,0x2b02a89fe117d7bf5cf16c3f,0x110e58c299360a127292a27152f38ec2a1dfe11,0x697e4a668fdacf3,0x5400439630af90509293949513d9d25e7453158ec2a1dfe,0x26334d936a17b161f977cf1687f11,0x2a0072c6148eb051ad9cd9628ab7b,0x5400439630af94758284949ca4a89ece92f3a298afe1d,0x15814e544ff08bf5df5ec3f,0x54004790496328a8af9455b12f2,0x7801e48cb8d4951d6c23abe9e539,0x21acd36139fa86d22e97711,0x11920ee3c00220606d1d1ab34d1d75a8f361e5e11d,0x5c5e4ab488e553,0x148399d326d87859e655711,0xaddc6502004790496328a8a,0x2b7718041238c0da8f7772,0x15bb8ce2100824606d053f313a7ee461e5f511,0x8c026ed032829f9eceaeacc4e44702bb0ffa,0x6218201376824606be9eceaeacc4e9fb223b0815f97d4d5ec3f,0x62182004990496,0x802349bb3ba21220f958ea25362280bd0d662f,0x11a55d4200469e99049a7c220,0x4011a0db9cd20b31f214b650c94a88ab6a47e8,0x625001264dda0906dce6922a2b2,0x169762665b7144607f08725,0x290701a99039a7c22a29868,0x189402641a482a4591e0e8af5d8,0x4200ee8b9e530ab1e7546e8a8fb64fa90e07e62f,0x312810024c8241b739a7ca8a,0x621820049904bc,0x11a57801e99049a4c2a0,0x5401e38c4125a999514529,0x1004997cca45d1f6c3f,0x10265e64cb0a3ed91f0db,0x10265e64cb0a3ed91e733,0x150040e997984b531df996102b88a3ec05ebbf,0x98824b328eb61111d,0x2a0081d5b32f3b398824b531df99453bdd4c205711,0x4e55f90bd4be8f36131fb3dd4a635f,0x465007a64126930a,0x1a50139666e910ca405fdacf3,0x2a007272e65e42606eefd000a8dc8865202f1511,431423023637522,0x5d4011070849d87de4371d7a89f568,0x8d2a907717508011a790708c895157f312c7e64038d,0xb8c509d125d3,0x1b90a84bae12583,0xb4e50c77c8869f3,0x467108069e41c608ca0013a82d,0x119c4201a7907182322a0013a8,0x6218200441c6162322a0,0x2e223cb41dfe70537c58972978d,0x1886080110718588c8a,0x17508011e41c608c11f9daa2ac77e3ef8d,0x40790718f081981eb64547de9533ac4868,0x6218200441c616f32]
def lit91 : Array Nat := #[0x23388403ce304488ab19,68995287720,0x6218200441c616f0a,0x18860801107185bc,0xcabc8386148ab8d,0xb8c209cf576d,0x6e697808071831047e670dacb4276,0x5408041c610566e6d,0xb86a823f33875e429f31d,0x141c30d7e51860a3,0x119408079071858cc8a2d,0x119408079071858cc8a,0x5070cea62ecd7,0x1004cdc970e8c3b12557b602e80b,0x8d4a907e0011e41ccd332814558efee8d,0x4650200479073356332,0x11940807a67163242b6,0xdcd2f013925cb311719,0x11940807a641c58c90a,0x4648384f3921f9f6,431423023637526,6740984744336,0x4201a3854884fc06672d,0x46957508011a7b45215212cb9109f28960,0xc4a002243e73817c616c8aa8468,0x150011e48afe42d9144b52c6f0537c616c,0x189408011e4dda43e705f185b22aa11,0x62182004992f1858a,0x8c71109f1bf989e0,0x18860801264bc616,0x62182004992f18,0x4608011a992385484869f958fd3694536228a9e0,0x101a38548992ac33397be8,0x11920e10023532470a90965c8996d2b2,0x8c90708011a9a4523bc2265b4a,0x2328009326ed2385484b2e434fcac7e98961af3d85f97bf2,431423023637692,0xa80101ceb130b6c0d798ae0,0xa800890ffce052bfd898558b179ca51d602ff911,0x1500134521f38ffc80e70298c175ca,0x188608012452318,0x2a4c7165da7ea24beb263f19,0x549921ff9c597093264a,0x465009921ff9c4259731a7ea0364be3a4af3d19,0x3c003ff30c5f93dbbab1f,6740984744338,0x3a256280ed267,0x420046b448289527160f8076,0x5c406b45cf0860a8d095866011b8082999e8,0x621820049bc60a8d5a0,0x2008d48b83a524d6ad50dbd6ae46b933aec4c77caf673d3e2863,0x2e2008d48b9e103ac1492135b8ab0cd5b0dbe8,0x540049123a31095aa1b7d86b33f4d8511cd,0x101c23a251b7d8b3f877997c90e1af,0x5d4011c20a2549ad5aa1b7d86b33f58de0c2acffe,0x15002826a489a88c357297,0x5c23a350d5989d70f077,0x621820049bc60a8d5b6,0x5c4011a73c2074a8d095aa2bf965e8,0x2a002384144b1a935ab5457f59fccfd6370a623,0xc4a0023847462b5457f99fc2989ec,0x1886080126f182a356,0x621820049bc60a8d,0xb880d48e8b843051d0650b71b5cc1e8]
def lit92 : Array Nat := #[0x4e7d196802989a409070c206,0x20192671d1b5cecafde6e3e7,0x29005488192671d1c18daf6785a5f4f3b2bf,0xa401520573843730852c,0x20046116aa031d9d521ca7e57ef67e5,0x78480282308b5a97d3a80da47676a,0x102409052a54063a36371e5,0x1480090314a91b1c97dc52263ff4d,0x5200240c115d1bca10d6f61fb6155,0x1e1200a90240c2044a7ea54be9d476a03691d,0x5c3225746277e51dbd6c99e3ef10f,0x1e0e6802886e70c,0x56ee700531205720bbb7167049600ef51b0efec,0x1190be15d03561ef,0x3c1c015204838830077a8bd501b4a3cc6,0x8480ea90a47f55e5,0x520024164744548523f95ec6df52acaadee2,0x784802a40d0ae7167049447699fdef440f7d3b4a847f39,0x3c2401415d823a2333f695eba837f2bf96bea,0x1e0e6802886e71e,0x801a15c8388246859f185736c,0x4e196802a40ae41c41206,0x52010c11d214e5,0x10024095e228435bd9a7d84faeb87,0x1480602b895eb3823a40894fd086a2dee2,0x7839a00a21b9c,0x580da598f9802365267,0x2734014c108684878a5331ea154046,0x2c794af00c99e3ef2bc223fc9,0x1a100a6240ae43c52da94cc7a8a806c,0x1e0e6802886e31e,0x34203043205721e18417bec,0x7839a00a21b8c,0x4e018210ae42e495f82f3697bec,0x101821c5090b98967ef54db524874d35,0x1386402989887142b90f105e,0x20068572172824179ec,0x2700421784a4179ea46,0x10085e121b210de584edea07,0x80c10bc243c29f9d9d057668438561,33047223371886,0xaddce6802a4084d90,0x1290245111ca3601191595c6af9d125eeac3739,0x148008471e354571abd525eea04b8db5,0x12900a6245108472881d8046456571abe74497a4fdd409647b39,0x2900108e3c6a8ae357a9ccdd4c5604bb5,0xa401522884238f5103b0c6b122b2b8d5f3a7a9ccdd4c5604b,0x5200a9144211c7a881d8635891595c6aedf9ddd3d4e66ea62b,0x294bdc02a40d5108471ea046076b063588c,0x2900109459d78e8994c3df1a487,0x2901204239459175e240739a5d1cd32987bf28d,0xb5208e505bf129daf34c56bc389,0x2901204238f5161f4e2ebc56488e4073911fd2e8e6964cca61ef8d,0x5a9047282df894ed74b9a62b89,0x2724048108e3d4587d38baf159223901ce447f4ba39b1a58b,0x232109f608a95ece7374,0x9c934048108e3d46c5b67c7d35ddf8ace0928a911ea,0x4e49a00ac590211c7a81181d8b46,0x805bf21df347ce92c3f,0x9494151b6a8ec6a1dc7ce93a2f5f,0xa401520423d46c5aa22eab8f6a7cc75d46de65bfa35776447cd,0x148090210edf138f6fc8eba9cfca1b,0xa401520423d46c5b6288baae3576a7cc77653f6ea36f32dcefd9abbb,0x8023ca38f6baad5c88e69f35]
def lit93 : Array Nat := #[0xa40152288423d440ec5b62876f891755c6aedf91dd9391b7996e77e,0x226afca43ce587e78b1ff901d0ff277,0x1e0e00a90211c7a881d8b6c50c39,0x5200a90211c7a8d8b6c511755c6aed1dd9e175b5cd351f387fccb6bbb,0x1e0e00a90211c7a881d8b6c50c,83395411248765566,0x4e0141bfac0d7c713f,0x190210b543b3a6b0fd4368674dbcd3d836faf75,0x1e0e02408471e29fec5b62876725854d1bfa3cd87ea1b39,0x223c53fbd1d851bfc21e2,0x7839a00a2171e,0x148090211c2341955146d7b292fe5,0x227460dac75f3a63b,0x149a0240d084708d3a1ab4c,0x6409c22225e5,0x2fa004238475f2eec94b3e867daa,0x4a5a0842080ef2f9b,0x2008e75f1aa2ad36682867da4bea1b75,0x4a43441a2851c1c3fd9ef2bf,0xa4d005068423847437c6a9b3412cf84a19f6,0x100a084708d3a1be152cfa19ea,0x801a138469d7c5a2ac3f,0x4e49a00ac590211c206,0xa404d204211d0d6d43b7983bb29f3e5,0x5f42108e8c9ddaa,0xa402884211d286328eeca19f6,0x17d00210850cd94339ddea,0x1a1002104548be41167771d18eee27ecf395,0x14809a4510847086e4742235b50c,1718641763813,0x8421053f530474262,0xaddc2214c14d,33047223371868,0x1290180d13c98f808c939499cc,0x2006fc5a922ac3f,0x3d34178f45faecf3,0x290684abf4e5d0324920cbc7a2497,0x139200a210d084f0b5ea0446,0xa4072dcd8f55c23af45f5dda5,0x66402884213ca387053b56bf2bb2c3f,0x8042109e3ceaa6ead5d6be69f35,0x4e4802a6210d084f0b5e,0x4ee9290084213c22d46,0x684842b9d88dd45c9a5,0x4013c997dab23e551f692f,0x34200427932f22d54303e78323ea,0xd0e49dec746f0fad,0x8027932fb55191e81f95,0x29004242f084f08b550c,0xf4802099cf56442d69cbf4488ecf3,0x94f863f1c190dd9ee703,516362865185,0x257fa52057251c7f322f8fbb0a56ca9604f8139,0x9d3342d00c4cb2100c433c9,0x80c2b1e243590623048082c2fdb5e749598fc8fea,0x13a6465a00a62659020c436e3183f349fd,0x168062659021345444c1f992b0a05ce6c,0x5a00a6265902064d11307e64ac281739,0x4061020c1f992e5a439ec,0x9d334232d0053132c841623183f3,0x4e99a119680298996420b118c,0x1190185902007a516d39,0x1018c1020c42617f0e734fc23ec,0x2031120436bca6dea]
def lit94 : Array Nat := #[0x81122ad021240df9291e1ee47f,0x4062259fa2af040801490985fb681bc15e72,0x2030ac7890d6810623421c042617edba013c15e663e623,0x585967e630bf3d8595,0x4e1901899659fa2ad082c4659843a03d00e05fad,0x405902134450586c,0x13806262bfc61e2c1020641407828a9d572,0x7839a00a420b11901e05f,0x406265967e86b408311a10e0280f099598f829e813f4fd,0x1e0e6802ae82c46,0x11900a5908085245f2177d3a47f2,0x5200a5ae808b152c,0x2030b283f3418595,0x40f1452d8fcd850645e9b7,0x2700c2c8401b750157463f3,0x8084062a02a03f74866bd7ad,0xb402e1e259f9ebc92a45f760ee8e30f98ebc74676395,0x2d0055cae1f68967e84062a02ae8c9522e80fdd83b8a9cc,0x7839a00aba0b1,0x4063c4080d090118ccf0e732c,0x406230f820400c3dc1486636b492f7c2ff2,0x5a00a62659080347fe277d02404606bfec3dcc,0x406230f16081012030f72585fb682bca4b8c9df2,528755574106118,0x5200a5ae8081ff965d432c,0x40f081ffa88e3792548bee9dad7af0f795,0x1480296ba0207fe59750c,8261805845408,0x2d14c0f9fe402157a801e8cb1,0x40610a51b2013036c,0x13865a00a61640219ea004c,0x46406164027ba09516db1,0x4640402c9b485f1f731,0x2900c2aff0429421a8c89745b436c,0x40616435a011f4cd607f900ac92aeac25b6a6f5e6a553d,0x11901889008fa66ab2da0b7b5121cc40cea57,0x23203173121ad0a508fa66b900ac84b6d482ded4aa5d331,528755574104478,0x803268ae926794fa4ecc,0x1380616b9008622c,0x4e0185915610c4199c9704c,0x4059008623405514109b1,0x40882188d2a50536e62b,0x1022402188d2a4050424372,0x408c3c582010c0a82121a7aa5b31,0x4062e5008fa66a42c97be1490eaff,8261805845382,0x14802bcb8251ea2c,0x101640f6a495b7c4c471af5f2,0x8c8052c828f54ae8db4c,23715602802,0x232030b20f2917851ad88cea,0x272401532d704a1e6de,0xd080c79720128424cec,458841765815843,0x119217469173077e72f,0x119582508055d1a45cc,0x2030b201285ef41b1,0x4658da208f4f364245c7469b7,129090716334,0xa407972226c0418989cf3d,0x404d4e7b0cc5e22eb57,0x4ee9292bf8c9cf8d7ab9f8fd409ec3347,0x2774cc948132c2088d0185cbc5]
def lit95 : Array Nat := #[0x4ee92968aff6088daabd70fb82fa952c09ec3347,0x293404df4420c0d780c525551495721749787dcbd60a8e3fd,0x80226b2a73d8662eb57,0x9c93404c57fb9fa2104468125551755949572174e7972cbd60a8e3,0x13926809961068124c,0x4e4802a65b010620887e22a1c7e8f7f4272,0x4a40584150e3c6fe84803cc7e9cb,0x9c90054cb6020d078ac8a871fac5ad,0x9c90054cb6020d078ac8a871fac5,0xdcc4226c0b20a42b3d,0x8057c2168c1c7cb5404fa0efff5786a8f,0x7e2d1b574a1786f5f,0x290057d10831047b0e382aa87df24db97af41dffed012bc3,0x2abfb0623431fc4b3dea,0x252abf8841884e7aa87dcbd7a0497fcc7f12cf7,0x14802a6f957f10834047b59150e382aa87df24db97af4ad,8261805842848,0xa402c2088d8b91e90bcc,0xa4014b086a0d70a3683d1bf87df4522e9cb,0x5200a584e13506b851b4645e33d21792bc6fe1f7d1,0x290054cb6020dc26a0d70b15e,0x27749480b0c146908bea9cf3d,0x13ba4a4058411182c520c,0x139200a996c04182c5,0x52004111827b201253178797ac34c,0x1292be5c3968c16a98912c3578680b,0xa42049b73119897ac6fef5b,0x139200a9be5c3aafe2455e02088d0670815e,0x13ba464a401f3aafec1820523445f53d,0x13ba464a401f3aafc4b0608148d0c,0x5258408148093d,129090716294,369651647282,0xa404de6022900b6d17b777256ae4ab203c0989a7ea,0x3420458082dbeddd5ab92ae04d3e3a36195,0xa404cb602290189cb,0x520265b01148234c,0xc421ded480841,360680997799200,0x1c04a384096737d97d7897d9e7277,0x25202d808a04632d103500f0e49cb,0x129016c045023196881a807872,0x520265b011431e,0x1480f3011408c22d6a,0x101610a7e12ab092ad03e9cb,360680997799180,2017042442,0x2fa02ec4a8c8a6c5fd1ef0248d3c24a6792c83,0xbecbdc05d8951914d8bfa3de0491a7962e62ee0494ccc,0x405d91891569247f,0x2fb2f70176254645a5362febd3927a3de04992f8d3cb1794c5c25c,0x4e33fccbecbdc05d89bd518ffc8c9bda46824be34f,0x10177a691520c650139,0x9d32fa02ec8f4d230ac125f98cc276a65ad,0xbe80bb7b22d2326ab1e42f3119276fc276a61,0x202eca9c44cc959,0x4e997d0176f645a4615824bf3199276f65c276a,0x274cbeb402ea1131ff91185556092fcc6649dbd9709d,0x9d3202ec4a8f4d230aaac1318e0d6d9547eeaaffad,0x9c02ec88c4280f61d5a56de6a,0x4e997d0175089bd518ffc8b48c2aab04c638ca86b,0x1017626446563a3dc8ab4,0x17d017647a6915625cc418ca77f39,0x405d8ff8d8de43fe00f]
def lit96 : Array Nat := #[0x2222f1b0012cb923130ae68d25f4b860,0x4400272615290ae85b,0x40098795cd8480bcfe6c7b,0x2200138c4c022a914b9b3b784a56d0,0x2222f1b0012cb923130ae68d25f4a0,0x40098429a6fc54e027,0x28a004c4c038349146b7214d37e357,0x80158cc2aa28f72937fe235f,0x44002b1926011518aa90a69bf5a15eaff,0x8867f45e360025972c64626d057346,0x440027245a58159279c83014ccf1e773,0x65ee005317811ceba3e1,0x220013922c0a9d52543,0x22712f70027245a585d156a49e72087be0,0x888bc4bdc009c91696345d1568e41,0x1125ee004d2ba741c28e7,0x780027246341511bf6e491f3a065421be8e3,0x2222f12f700271a646345d1568e4a065,0x888bc4bdc009c361b4b136802ba2ad1c1934a0,0x220013962d2c682a71ad49ff65421beaff,0x11046f823dce35a95f6857,0x88004e58b488df0691ee71ad4afb,0x11114009cb169634151139235a93feaff65,0x2219fd178d8009776b2e1b0ec589b415,0x2920052252cabb,0x6678d800a65d20683350,0xf0004c4cba40d02d0b52a73a1a11,0x292004ba40d02d0b52a73a1a,8595318959,0x19949d800881b360,0x28bb00139310324b7aa16d0,0x1f90026065a1444ed7407cd348669eb,0x324c4358a12ba355,0x665276002206cd,0xa480111820abb,22081767489,0x785d206a992fb0cdf7050ff0eb,0x78d8009c206290319ca1f2a992fb0cdf60,7200278596583824,0x20044343bf23510ab6485b,4506728663552582,0x10022e7e06c3393fe5189fe,0x4008869c361b1f27216e8,0x4b9ee1c9ff40a,0x10022e7e0755528121fe,0x80110d39a31f27216ea4ed68437d6,0x100221a70d87a31f28a91c85b,0x100220a7f8337e4493a0a3e,0x2005b1053f69c493a8,0x200587071dbd05a27b7e,0x4010220759be9271dbd0316,0x200403c1c830bd7caf68e38ef868ca,17609556892745,0x48d1411b2f4c1279c82cb37,0x2468c299597a6093d08989516ee7,0x40088d1850454077a630893cee9416,0x40088717746148511a9501de98c287f1278efce,0x2004428fbeaa033184628c6734f,0x2428c9b7da9b1850fe3150eb,0x200444ca7aa80cc6118a590,68787331612,0x20040abaf1158357077,72128546985281046,0x4020f53d76a7089872c79106ae2548f0e761]
def lit97 : Array Nat := #[0x80248eca40cc63c475c5137,0x8041ea7aed59367089872c78cb106ad852,0x8041ea7aed59367089872c477fc883577ac288789,0x10040883d384588efbccb26b,0x20081107ac33c8e1161e65,0x100238c39e92b04c67a1b8d88686b,0x401022014e418,0x1008053d51b58538c3999fc9dfb5407e123d962548f0e761,0x10042014f4e32293bfaf848f65,0x10042014f4e42293bfaf848f,0x100f4c39d205e6e5a87735,0x201ed905ac2b26ce30e649e979a40bcddecec265b65,0x81628718a0391ece54afee,0x2058bbfd247b3cafcb616e657,0x20084029ed8721149dfd7c,0x4093bb30cb4cae36f,17609508541328,292610697758,0x8014eda9c63728fae38f,0x4029f82a872c84b1109609c2dd8,4508034186578961,0x122472d964dd065ee838365,0x120e88c3919e963b64ee86b,0x1053cd9d118331d79981fff6c0a43e16f077,17609508541324,0x543a2196087fda863,275148570958,0x884029ee4344617199a45efb027286f,0x1108053dcac1a230b8cccc48bdf604c,0x4f36a0b822199824eee863,0xa4bcf3700d12e1e64ddde9,0x80204402ac617,0x400885214631b88bafd70ef0f,9928474307905,0x80204402acebf,275148570966,17609508771752,0x1c9b37609e91404b,0x12157f9360dba62da2fb,0x9192baf1970fba62db23f,0x100408855fece4f0d9028a40d75e378620b87dd,0x200476f5178c40b494aba25426637,0x2004c33c9479060b8c96de92958286b,0x40088d9603a8a40c67902d7d25290de637,0x8020442afd867b393c2a0cf20c1719,0x401022157fb39360c668bea4633dd,0x80648cc343bbd9ee,0x8020442afd867b393c2a0cf20c17,0x8017880aafed7c30e542e91486b,0x80111b2c0751481aebc67902d25490de637,1074802056,16793782,0x400884969a7d8a42b1308fa8efd846,1074799124,0x2004424d38b44ab97ca28eca1d316311eea,0x242bff898644615846328,0x8016690d3912ae5f3c228e8c88f6af8c6,16793736,0x20081545013d37e9c709,0x200810cb55442bcb4eb37,0x401021aaa138eaff,0x8020432d5509c7,0x401025aa2937eb3f09,4402376698536]
def lit98 : Array Nat := #[4402376698506,0x1002c1e662eba8af,0x4fa730c1a74138da14da62,68787135914,0x401025a0a024ee7121a7f1,0x10040865a8482695a,72128539826622985,0x8020432c5629dce15f12fc1,281752108697746,4402376698402,0x40102196a1209c1,0x40102196a1209,563504217391507,68787135912,0x40950a65270c9f600f7c6d2a5077,0x1025427115993e9a4e0a393e8c6143570f7a3fe952,0xcaf0c0d1b4a3eb4121b8d6da,68787135882,0x112672d2618c4138dc2be3695a,0x204a84e27d3c145e4cff9254e6190aeca743a50d,275148543653,0x111c6672d2618c41857c6acdda,1074798998,281752105461930,4402376647842,0x80160f28b62b23606f234e36357287d690efea,0x812a138b0cf845ca61a34e363eb4877eb3f81a,68787135122,0x200583cbdfe5de7af,0x812a14ca4e0346994ca1f5a090dc6b67aba5,0x655c781a347d6824371adacdda,1074798986,68787136666,0x80160f363e20a2bea,1074799010,1074799002,16793734,68787153066,0x200462a3c64e254e460e6a0a07e61a3eba501,281752306821270,4402379794082,8804755425002,0x102542713151e32712a721cd2cde0a07e61a41301,0x1025421dc8e2a2608d,68787184282,1074799754,68787186330,275148745321,1074799786,16793770,0x80138e0a2f326902112ba391,1074800274,0x6672418d3b9976e38eee7d5,35219055085545,0x2004623a7409ff09,0x409509c4c4fa6a2f23b92c9c8578104ee635f0d,16793754,16793746,9013262918659945,0x400b0796115e0f7,0x80118e0f295339063af0df09,0x100271514a9b0706950cfde3bf,262402,0x4010629fa7ff353ee6c75a05376]
def lit99 : Array Nat := #[0x8020d800a3dd3ee55f367c0a686bdc4f6eb23e9,0x40106c08c825c436a,0x803b81b1c26f564621f,4402448998962,0x401d1941dbe8ac1fb1937f9b1c2496e863,0x40211b02942038edea,0x402118a2167ebf73584f9872532a3,0x804231442f5f65fbaafed6ea130a6443956,0x474620d4c29e5509c0d8cbb,0x1014ba84c4396c1965ffcbbf,0x2014a1b4395eb197e657,0x401d295be830fcccebbf,0x10084628856fdd42614c8868f4eac1f55,0x12a84a643fba663c9,0x803a500a859f3314a50e9d643ebbf,0x4001e135ba84c4205d7e65fa1dc6d6c17,0x10062880150d6ea130a5081e9d583ff32fd0ee657,0x100846288015354d6e2cf9853212e8a84e07a75,0x242311718532745b22f55,0x20108c51002a6a9adc59f30a64257ba55,0x805286b7188284fe59,0x20108c51002a6a9adc59f30a64257ba,0x4010628850d704b3e6064ca647ac55,0x23a311b1a9853ca1af509d8cbb,0x8020d81442f5f6e9,0x4030e5e17b8cb06ee,0x402119220c7a4eae555929,0x402119222d4c3978c64eae5559,0x10084648856f99a2849d5caaeac1f29,0x10084648850c78c64eae55,0x10146d33cbbec559,0x80528830fd04663f,0x10084a5355b4cf0950eaec529752d,0x100a01e1d533cd142efa43f8b42ebbabbb,0x100846488015355b4c7894c64eae,0x12148af1015f7f4ba57b55,0x8042da8ebe964f8a87f59,747192066157595,0x401d18af1511c6da1af253143a593bee294a1feb5d578ec1f2d,0x2008324429aada1af31e253193a,0x401062940d798f21660a84d4364a30c9d0a8fc05e827,0x8052863c4a858337286f968547e823f9d578ec13,0x8020c910a3686bcc7894c64b066e,0x484af139b0af6a3f5d,0x20148f35105dfa1bcef663f,0x40106288479ec1a72f18d857b55,0x201095e2028f350e51d685857bf8ef6a3f,0x200832442f5f60d31e31,0x813aa06f89b73fbf195d059,0x4029461fd6a063f,0x202fdc37c254dfdf8d0e00f59,0x401d9d5037c254db9fd61fd6fc0a6572d,0x409d5037c4db9fdf9059,0x8054ea81be26dcfef55bf169cfd0,0x200e953aa06bc4a9b73fa913eab7e2d,0x1004c1637b23d236553,0x4010a9d5035b5e4d09b9437a44fa,299569908787775,0x534e5e335a73f669a4dd2ef2af,0x402a751e6a06bda29a72fb9e5b066b7e2d65f9cfd0,0x401d2a751e6a06bc4ba29a72fb9e5b066b7e2d,0x200832442f5f60d31e,0x462175eda62827e970f23f,0x2914827ea09e5a04b]
def lit100 : Array Nat := #[0x4018883a55cebaf0519d104eb7bb115,0x200d02b9d65d782e88275bdaede08e617,0x8010c641d20b0772d19d1906b7b,0xae91d2867193515,0x40086320e90583b968ce8c83,0x200431907482c1dcb4674,0xb2dca7fd23f7b0640af12f,0x1796d6057005995d6eec1f,0x100218c81f7a6c2d,4505906077269481,0x10174681c7a7dc0e2dd254edac83,0x10021902207d38b74b5,0x202e8c440e3d3ee0716e8c83,0x1e12d55813bebe52f8ab7b,0x4008640c81f4b74,0x40090e8edd2a158437d8c83,0x8012043c8ef5bbc2815ec5f588f2b7b,17601197711405,6078917483,0x1002190320c0e6b4,0x80120766ee9592d30b6b,0x819b92d3023c8f9ee,0x80ba320414ff3774a5bbb50aa0890779b5,0x40cdc9698110c6f2b7b,0x4040880a199a7c2b35f56415,4539447569098275,0x202103ee6cd3ce61541356c48bc8a81e4fa6,0x10021902207d39a8591,68754678560,0x10021883d7db0a71,0x20247ba7874ca8d02892449bebf0c988cb1f533b34f,0x4009220f5a0510864893527d7e9ba,0x10024883d79a051328935258fa6,0x4009220f5e68144ca24d4963e,0x8043d32a216e07e26443126a4b0873f51519,0x100248c20f5a051321d8935258,72094505819953930,0x3c2473cdabbba5014962c66,0xe9e2c9480c473378fcc1fd4b965eb2ffcc9c3d658f21,0xa1a792a02c172c3d600b,0x80120469e1cabf7a5564a5b694047e711ccde3e9cf6260fea5cb2f58c97ffa,0x1002488d3c3957ef4aac94b6d2808fce278fa4a73d8441fac8cd1fe,0x4008648c69f6c,0x200c911a1ccb828d5ea2cec3dc4ad9a47e,0x8010c8106abeb99625b4b1b0c9965cb1e8a210d686bcbde9bb,0x8010c8107ad2c6ed4a15,0x200c911a3c9ccb828d5ea2cec3dc4adfa6,0x4008648c6ad4a,17601197710005,0x400923083d681721d11258,0x4008648c6849be,0x400923083d681721d118,0x202ea041e9a835e654696377a3258f1078e2a9bb,4400299427460,68754678554,0x81a5d910b09b8a33237a58fa975,0x20049107af5c5303333c7ef7a,8464903341532547,0x100219230a63eea6,0x2004324614c7c9bb,0x4008648c298fa6,0x4008648c2ac63e,0x8012041edc530f6f159ba,0x81c2461cf4aa9709910b09a72583]
def lit101 : Array Nat := #[281619163294488,0x4008648c2ac0d,4400299426476,0x2132dc83db84211f38fdfe,68754678538,0xf075d4b358d4c2f1cfc6bbb,0x40e0649e4e7a54a506ea50139fa6,0x8011841abc94dda2ccb017b7b00a3e3e977658f21,0x8011841ea0dda34af6f6016f7a,563238326595032,68754678590,1074291852,0x81c0c96c72a899111236b09bd75,0x81c0c96c72a88a644176fe,0x8096cbc33bc114c88329c97e4,0x81c6c7442284017de,0x10021925e19c2299201c8,0x10363a24df045086b47df43624fda,0x200db1d126f8f6f1141f7d0d97111e4,0x40086d8e399c49af6f11421ad1f792bec,0x1006d8e06ba6f8a10daa96da,0x1012693a21140058f9deba4,68754678414,1074291850,8800598870107,0x14b6a538ca60af1f25,68754678700,1074291854,16785810,0x200442464da80891f494dbacc21cfd6c4bc67db,517296233314,0x1002188c9b5a430107523e9312b1f6fa,0x400863326d690c041d48fa4c4ac7db,0x2004310d2132ca20ea486c497bfa,0x8010c664dad2132ca20ea47d26256,0x100218869099651075243627a,0x80e10ca23c12d259b439cc5d8f7aa3bb,0x100218cc87cedad2132cb2083a91f4989,8800595691611,1511514,70404748821617,0x46c9e1d058194fc8bd6,0x72f125f1b1f7917eed8988c243fe1f319,0x4008630a10162,0x5ccaed10787ad8a72c07ffa,0x40e1c394308cae12674794075e1e1ab1f6f158,0x200431850962c7db,0x101c134650558252b6c74c9b,0x81c0ce1882268f2832f6e00b121ab04a56d81e1c0dfa,0x81c0ce1ca188224ce9e3c94fd0651dedc2c050d58258,281619062082326,0x50740d9180f58c9a7d2b7ab7a21b,0x1b900d60c4e1ebd59aa,0x8033871970871bd1e50edc225e1e1af0d2563a,0x207033872845c24ca0f328e86bea582c1d8d45a7,0x10067144111079947435e1b5258369b1a92b6c9b,0x2070e5c80684b16353d9cfe6c9fd5,0x40086b8441e625b28e86bc3496a582c1d8d51a95b,0x1002188b84787435e1a4b52c160ec6a,0x100218cb841dedb03496a58,4400297845036,68754653828,1074291466,0x100695592931ed969f18d8141d15e3a3dd85d3c45ea]
def lit102 : Array Nat := #[0x4019c559559293005ed969f18d79fc0a0e8baaf1cfb7123dd8,0x103819c5595592950c017b65a7c5e1f1af3f8141d1755e39f6e2,0x2070338ab2ab252a1802f6cb4f8bc3e35e7f0283711ef456,0x407164a480169f12bdc6c89f44bcf1303af,0x407164a48016939dfec4f7b,0x15d665809abdb3fa3bb3f3989dde6,0x10175c5929308665809abcd31b03227c825777fa5e7898,0x59966bb25d7abe5786f5f,0x10063a54a4ca501357b65937e201f81d1095dd871cbae3c7a9166,0x405d19c3a5564a4ca5013579a403ef0f81c825777fa1c72eb979e2,0x405d308665a31c0557e6af24bf65a7c6360425777fa767647bdfd8,16785804,0x2070338aa67f53649788410de2,0x7819cd902998eac86e35bc5,68754645526,396536055865,0x103871554d925e65358d88412c21cc62,275018582177,0x1e196e339b21da414cc346b7aa95b,1074291336,68754646434,0xf0e6de21856ac73250a96ec,17601189489313,68754646442,0x1038dbcc04cb06b5631a189,275018585761,1074291350,0xf0e6de218569cd086a96ec,0x40e06714dbc43012b496aa1,0x2038a6c222a4819e2,0x103819c536f10c0a1116b496a,0x2071b79809835a634295bd589,4297165473,0x2038a605092df45a9312e9815e2,16785802,0x8c67fda0411f2077539,0x8032a94ede231c06056255988eec8,0x1006715564cfe52a6de231ce76020af0f81b96,0x4018e29d8d69405937136007e4bfa208f903f292be439,0x764007c644f21dfc8,0x80e1ab26e43188d16c8f,0x405d7164a763539db26f290c46de3772e9c4f2f,0x202eb872c94ec6b4a0201fca40e398b036f1bb974d162,0x9ab26f664312e9a7dcd16fb2df,262278,0x165bd0b547245f2220,0x200452d5244585d7,73261019308481,4400367707272,281625474278560,0x2004b62ae3ce1144ea48908b0f4a24235b,0x40a0a40ec0451ba93ac372a28b225ef15c12e9a6973da,0x81414b62ae3cec0451ba9208ceb0f572a24074598fc897bf062,4400398035602,0x2050b547092391cfeac,281636743825160,0x4009665953841d508447e796c,0x8012d509239f21a2a35b,0x40a0a40ec0451ba8e035d467586e51489e627912f78ae0974da,68756219306,0x212ed133f58c5220e524,0x2050223bd455b84ef7246b89a,0x20505088efba0e1fad48d65a863,0x4008a584477a9741c39bf497ee62]
def lit103 : Array Nat := #[0x2050223bd56e13bdc91ade5a,0x1002296204394ba0,0x100230c522043b25575d14484b6c,0x100230a592204394,0x40096ee4088ef5b5a8dee5a,0x1a16d703c7e7f9e4b66,0x4008c29648810e,0x2004520408b6b1f7e4a1ada,0x8141440fbd5ce3f76d2d511c27ec,0x40a0a216d6a036d2d15,281625474179588,18314437684427,0x801204387a3ef,0xd0839a76e03ab9ba,0xf1418b1890f65da583,68756219272,0x100229611f979d77605b7be7f0152d6d,0x4010e5c4eb5483aab12df5ea1b489b3cd0cf297,0x10022961139f979d77603ad54,0x10022961139fdf979d777a80e,0x8142ddc41982787fccae507,0x100228411817fea0bb957eae77cfa1ad866,0x80114b089cfefcbcebba3b7ea0,0x100240c44117535513b0b961e515c571,0x4008475e8e55f90becc9a46f,0x10284041175c2e58794548d7077,0x40096311044e544e48fe042c3ca2b8a46b,1074315926,0x576899fa84173e172436a,0x200533f90e21c78660d3135,0x8011291042a10f258d6b7b,0x200533f9143882e7b8c2f0989f24d66,0x576899f84a84173e17361ff928245e3ef1d78e7c9dea,0x1a24392069c73ec,0x20044a22ece14a7f9a627421e4a0917933c7de4ee7671d586ac85e85b,0x814152288ef12085e129fe6fc46b4bb6d516e,17601456783904,0x4008ae5099143883d71,0xd012a1c469e4e9c6c75e9f7992,0x3c50420e5885b,0x1002251083daa673a,0x1028091107875ee40a0a1de358,0x40a0e10842351540f7a5cf,0xd0420821a5cb,0x10282550e10842a99063657e8a627,72095566986865318,0x81404c842a1c211e289c6eaea4be5ef1df989d2,0x4008a251087aa,17601591838825,68756218120,0x100230944118106a,0x400a67e12beb916dea082272f406273143566,0x643844326e23282383,0x8014cfc94411397a031990,68756218144,0x4008a0992a543849df1450c115853ef222ad40ff05c4ba6853,0x70b911a04514142b4005585a41,0x2004504c952a1c24ef8a28608ac29f791156a07f8285371,0x81415ca12a1c24ef8a28608ac233222ad40ff050a69bc25cf,0x40a0c29637ca12a1c208cef8a280ee1348b503f4299cce24de1,0x200461424cd1c6d2,0x801185089f799a,0x20044a208a8ae3d09961aa62d71,0x100225104677c611911fcd71c6d2]
def lit104 : Array Nat := #[0x81259c4d5ae2ec4353,70442523437916,1100664428717,0x8022cc70f2e1c46f34a9092c3fcc4e613,4299470424,0x10ae547fb9ebc2514d3e8f341ed,67179225,0x189c9936fa71b9d2b8f374d,1074865816,8805770561627,4673411720210935,0x10026962c1c2d0a0daccb6bbf,0x100249a717562c1bcfc1541f0b428ee72d,68791412502,0x220400f29cc0b2e7fbedb54d,0x44a8200794e32e08165cff63a3,0x11909a2a24b1ec262be978f1df910931b9,0x220c84d14e44963d061315caffa4f9af1e3be373c8f6442664e,0x4011a29c892c7a0c262b95ff49f35e3a6e41a33d9199,0x2008d14e60852f49f34d,467864165884231,0x3504d398163d84c568ebe978ea3f49,18883015131,1074865820,0x4012068a2c7961cb9e85b,0x100468a927aec4b01e0541682f2717,0x4280a398991ed099d21b9,0x802405029cc496953cc27236bda3c311099d21,0x4012028c7e6a0a73b153d04d,18190853635148,0x11064239654147e43223a3,0x220c850003ca35e8e762d8d481a0c2a3f21,0x23214000f28d7a39d8b635206808c2a3f,0x2009034518fc6a7d493d776,0x84d18fc70658f5d391dd0b4280933a68e3af2d,16794778,0xf1bb847dfad90f571f9e57f4d,0x6a0b87916e4e5afe1431f78eff59bb21eae3f3e54e57f,16794776,137582659675,0x42a12be723b8c6b4c21ba7de62f34f71,275165322273,0x10022a7ad4257da4e47718d698437315a7dd87641f,68791330604,1074864540,68791331596,1074864556,1074864524,16794758,0x6a0a0e1162635e584c,0x2004f388208d4269f3a143692c4b52fa8fc7cfe120ce,0x400a07b0d9ce9c94411897e85549,0x427b0d9ce9c9412fd01287771,0x206c811cd78f9aabea72d5cf48,0x8013c1e3c36e941455f5396ae57bc5,0x427b6e9c94cd12fa1dd6bf0db,0x8013c1e3c3673a725104625fa157d424e,0x81b20a11cf34cb625ff55ab9e812c8,0x2008920a196c4bfeaba7679f0ad5d6beb673d,1074865940,0x8c85b46b29eccc2681d12f,0x1812079286084b22ee521e233,0x350500295129eb2dd920752e64a0c3838a7a450b53,0x9512e30e0e29ed14253347]
def lit105 : Array Nat := #[0x8c95b38830e29e914286b,0x11065e2b0726707148a1,70442416107848,0x4478ac1c99c13da1b5,275165679301,28656158877,0x1a9170d90c129f88,0x81c3c560e6523338252c13037f542c4bb5,0x3504f153d050da1dd827e120e81bb8f9d83e62c3b,0xd413c8aadf410efe0f9cc591612f5f,68791419838,68791419784,1074865934,0x6a45c36481a19b4253f304c8,0x4078ac24684a40de90f9d,0x2c07461b0b3aca526d4ee6b53,0x2325301e459d6536a357207c3bd22f277,0x40ab87914ac1c461e52332bbf1d7b04d25897e01bfab5,1074865982,0x44ab0433684a48,0x1095ceadf5dfaa9ef812b53,16794780,0x6a09e4539c368d6539023e,0x802247205312f,17610588817449,0x2041c3c0a561b18fce4083dd5a1,0x383a9e805d86e04b49,0x20089207a43ba0179d,0x200891c811ba233,0x357113b54b2916a42237,68791362568,0x6a0b87914a9e560865e120e68f46098a1dfe,1074865040,0x46782a05416ba2a717,262418,0x42d1348e133e55fe1e745,0x401061520a7b84c,0x200830a9053c523e39d,0x42d282204afa6ceb53eeea649bdc526e9bf013145,0x345cd2ea3ae202993,72129672533550988,0x4010640829e299d,0x27d351e1afa7df202dbd3ca963e3,281756536177310,0x42a53894a46bebc7bd,0x8020c71102853329,4508102943332677,0x10a968b8fa732aa8d267c8e80a07dc6c,0x42a5e141f0b45c7d39975554699d33e476f40503ec8b,0x200832a9462ca07f86c,0x854a7d353a2db1,0x100418e5d23e289674c,0x8122ca0f3ffc29c6d3663888142c194cf2,281756536180618,0x10041902181d798763e145,0x20049b321dc8f9878c3b1879ccbe3b0c7,0x8020c2a47cc3c6154ec0d,0x8020c2a47cc3c6154ec,0x100419063f475f9a9ef012d,0x40106408f9878c,0x4010615c9632b2b43c65cf8fbc75e2,0x10041857258fdcac2bdd6e2e8878cb9e507,0x401064241f92c7ebd958738a47fd1,0x200830ae4b0f6561d8e2]
def lit106 : Array Nat := #[0x401064241e61363f5ecac05,0x200831c8483fe63f5ecac,0x14d5d5d1a03d1ce35fcba4b40b69fbad,0x8020cbac38f645abd7,281756536180638,0x8020c4312df3166753dea2c8b,0x8022fac8f9858dca98b2fa65f4f7c5c2aff,0x28334aacabefa0d,0x2008b1192c6892ded8a2afb1d,0x8020c2ac18a240f0d,0x200830a91f3053331f6c,281756536180620,0x21689a924184e54a6762afb05,0x44a8259fb133f95794a9960c3ce777,0x937c952b69ef5f1879c3ee1cb,0x8020c4184d8299bc86a56ec,0x1004588611ce5b077,0x3a2e8e54a665aee705,4402445877822,68788216840,0x212d44caaa120d36661d8e66c,0x40106155df2051f5e,0x8020caa57cacd881f,0x400a8b927c69307405d5437273,4508116903217516,68788216842,0x2004ac7f18011d75fd,0x400958f30af8c6c80a6fec511d75,0x42985475e9bf51ed,72129635611101100,281756581331742,0x8012b1d04fa7e30b1b9501591d0d,0x2008ac7f1895bd251dfd,0x2005358a242fed977bcdcba71d7,0x40106f18bdd125b221d,0x4010615f18334496c,0xd2f0aaba395bd252d1d,0x4010643358012d0d,4402446583308,1074815888,0xc9505a2d0bca70f9fa5d54be629cf455cd1cc,0x27174df91007bca9642f,0x6168399aaabfe3485644b993ccbec,68788216330,0x400b950e731760c201c50c7,0x2008b21ce62eeac2e8cc,0x320d5e62bfa14d01e42f0f1a2ee2,0x4010638bb00aaffb1,0x8020c71721805,0x1002391cdca8736235e434e443b22,0x8011c6d34e47372a1cc86235e440e1a7221a6dec,1074815880,1074815882,16793998,262406,0x6a0b02c7ed1a8161d94e223afba1e3917bc1ef,4100,0x200cd0502203838543642357,0x100668d425a48199101c50128d4161a385,0x8031cd6a9a84b4903322038aa80946a0b75,0x4018e2884825a405322aa0,0x100638a2120969014c8aa,0x4018e2884825a405322,0x4019a35096920664406eef251c0a0b85]
def lit107 : Array Nat := #[0x8031c534777d5350969016044068ab777928e0,0x100638a2120969014c,0x4018a4825a4986f717f790d9961c862,0x100638a21209690160,0x4018e2884825a405,0x16b57c4292c62526,0x803346a14873744a1ebd453f6127a583,0x168258c6d2c3967cd3ec9be5,0x377c84961cc668f183,0x80314d6a9af884b4873623bb11ba280c,0x4018a48d7c425a4b11dd888fcee8a0,0x51be314d6af884b49622312fec87f137326,0x100629ad535f109690e6c446e8b64c,0x200c52412d2444317f790d9961e6,0x272368289e5456db35c79e69f,0x100629235f109692c4776223f3ba2,0x4018e2884825a4,0x100868244f960d25f42974d02751,0x80435aa1227cb077292fa14ba6,0x4668d42b9497a872dbcac9b,0x80d0515ca4bd4b9453f612c9f,563796339869855,0x100e46d05531327c79e6af,0x2034132c1423dea486e618e6ab,0x8032b9c86826539807e68f7baa62,0x40473b4b26a120b2afad411a99884c4f90686cc86fd014d9e6c3b,282234668726089,0x808e721a590905957d6a54228f7a99884c4f90686cc86fd014dd7ecf3,0x200c424120b2c0a548ab51,0x4019a0a0a0654309d4bc7d63eba321,0x28e7b551e3eef7e9,0x401880995401a9455bc7cc,4404726498434,68823851538,0x215d400be98b4983abd77571,0x24a505c4482a3ecc606f4b2eaf5fe195,0xa37c6282e2241ba1685005f66693074364beb27eb,0x24b4a17175032a5402fb318fcb4983a1ae27d3,0x125a50b85aea0654a805f6631f930e761a3b74971,0x40252340a25906e507c2d032a5402fb3197a1ac3b,0x7742897d7318981b30971,0x1002c93034fde12c3749,0x200c511a0512d22fadf5466,0x777474e1b445a4f46e2c1f,0x7409b4c8076f313,0x3bba3a70da22d27a33171,0x10343d799ca4ef39,0x2068136983b73d1cc5f9627f273,0x1006d025906e6d113200d,0x100623409641b946d11320,0xe87b756d8edfa,2225181283,0x1006288d025906e51b444c,0x3bba3a70da223b7693171,0x2014cca38dad2281237f20393be22ec9f,0x200c568144b48a3688bc901e0,0x80314468144b48beb6d,0x11894e2340941ea4cf1fbded,0x8031c510144b48beb,0x200c71412d02600acb4cb3fa190d,0x4018e2880969204c5182a,0x100638a2025a48131460,0x1d0298e67b2c5f112ef873e62e3b7a8f469aafb49,0xa37c62b40a241ba04cbdd9]
def lit108 : Array Nat := #[0x10124c22010652a2a635c77f67adbf5e3eab29f5d7cce0f0fc78,0x29261032a37d9b91d994ee5be7b3,0x4008c207444a8a98da6,0x4008c20744192a18,0x4231e4aa2d51d1a7c76,0x10023087864836a5125,0x42d5493064aa51b2a659f347c15d7f8fa802e6,0x1002308784192a2a51b36,72096111792252072,0x1100509ba62c6955,0xa48ebc20c900cef1708a16336686f512c497c26c59a,0x400881d784192018962c,0x42493075e11050b173656,72096111792252056,0x100050e9b46ceedf9955,0x101e4a76e42c5e5b5dbe9b3312a9c99f4,0x5e0141b5dbe623c9,0x40792019db8450b16d1b3bb7e6565a,0x27280d9ddbf3308786fbadd6,0x2f06f45b2275ef9ebf4,0x4008c20744192,17601589793030,0x10924c2075e11d674e,17601589793048,0x201c983af50b5aa09fff8412,0x8011920f7551b1078b90e9166b1f55,0x4008c907bceaa3620f1721d22cda,17601589793038,0x100231e0d51a8b5ede65325,0x85aa92628d893dbd75f8353347005c0bfc66,275024840516,22469193167896,4297263133,0x111089b61681b756,0x20044083f32a15156680919265,0x285711089b6168196,0x4008811840a854559a0246,0x801088699078de3f42433,0x200421c875a3ae41e39d,0x1004610881560e353311c09fe,281621079057064,0x40e2e40a8862cdbdef37a7e,0x100441b406c5366433,0x8022113680d8966d6,0x801102411d838a,0x40088118e2e1143a89806437f4609f95a04f49077a65f55,0x4049118e2e11426ea25e0d182765679bd596be,4835676778271,0x406107865a23e557,0x100220460e8978609d95a049061b379,0x20249823083c5c2284dd1ac033fa304ecac7ab9f55,0x10023081183a8196,0x2004408c499de09654966c,0x4008c20460ea06,0x4008c56388c1c84cf50ea48355,0xa37c844b907b35672057915f979da,281625435931560,0x5244638b84509ba8978340676c64beb111c25a,0x40084638b84509ba8978056,4400397436430,0x285f08e48118aa0522866a679,0x794462a69813d7c78c8b,0x40084a8a25a5647e8b35f6,0x2004408c550250c4ad4c1a3bb0]
def lit109 : Array Nat := #[0x400882112a89a4cce335321a3ade36,622046063395,0x4008c204a8a19a9a643463bfad,0x794462a698264f5b22f8,0x4008c20460a1895a9ac,0x1002308118286256a6,0x84608c54916b4c0cb3,0x40088107e7514309ac27a,281625435931270,0x2004254512ed7323f0,0x80110200bea28cce4a36895416eefbb8,0x80118409544d2daea4a325d9dde0f3,0x2004610230534224aa0b,0x100230811829a1125,0x4008c20460a6a6,0x21182315245ad2cb3,4400397436426,0xa490225b5caebe6725bf2ef5d3e4a7df8,0x211c98408b9f4b66019dbf706e575f338773,281625435934118,4400397436470,68756209944,0x40088211144ac5b908545591f9828486cc6,17387067981,0x81ca25aee869517c9c82c86cd6ca4cf42b1ff183e,0x80109bb15c22842984f2d963fa37af1f,0x200425a86958a72132d9499da,0xa37ca4488e05583a2cd36460a5317989ea70,0x112238156c960e8b34d918294c5e6273d,0x100a484488e40156c93647e829480e363,0x448905a57ecd7,0x100a48122401564d9132b929cb3e367,4505938309108366,70405286079818,0x40088211145e386,0x100251137d883c5c874eab1f5d,0x10022112d5e39099d5a,70405286079822,1074315780,0x8113870cba5834af98f496de8,0x400a488e4065d5b431a5,0x204854483c5c80d1a26b2c1d8e8f7be9cd4c7bc911e8,0x100229ce2e4063d5bdef3407e,0x8014851c80c92eacf7b,0x94b872c8cb54c11b7,0x80e205570f7a0bc03e98f,0xb870c92d0447d65e98b,0x400a428e40649756,0x62a54d3d35d363d1e03b3,0x4a627103d7d2a69e9ae9b1e8e370,0x4070f5e93ff599,0x2014c4e20ca7a126ba6c7a38d,0x2014c404f710714994f426035d36,0xc4e207af35d15b6cd78d,0x2004414e1c92eb2960e8,0x807674194058371a1259f,0x4008829c392653d01,0x10085c60b16324ca13062cd1cb76,0x10022086428e1925d,72095013473411474,0x400882190a386,0x2005214837200b918d0a57e0,0x8073720b651ab1f9589fc21f0,0x100e7249bc21c46ec8f3d]
def lit110 : Array Nat := #[0x812148286469f5ab911e0be553,0x400a428e416c9a,0x100a409ee20e20b926c8fc5578d,0x2014b8802ad926c89cde0,0x520e8a34d959a7b28f0,0x4009805451ad92c1d3588f22a292b953d,0x2907210593654e7ecd7,17601321648782,0x84726112148b52413002e07eb,0x42e53930890a45a9283035a925,0xa37c230890aa8668f7035a9,0x84726112148b525060e26acd725,0xa37c230890aa8668f7035,0x50be11c9844855490d8ac8bf5,0xa17c23930890a45a921b0c5a9,72096111982448496,0x4008890a89aa0f1ad,40412883139,4400397459888,0x100220a89aab535a,68756210310,0x42e53930890a45a92809707135,0x21729c98448522d4940a0b2505db0,68756210336,1074315786,0x1293911d904323c82874bb8337ec,0x200523c83c19fee4261b071a81b91bbe4a7dd568,0x80148f20f067fb90986c1c6a06e46ef929f755,72096112251247129,281625438481434,0x25301c80ce2cc6dd6,0x1293b3c8f21870ac87ce36e7aca1c719,0x13b3c8f21870ac87ce36e7a52ca1c7,4400397476272,0x4091e4174349bf09f650e3a4c1bda8,0x429101979e101,0x10022191e41b90e976c,0x100291e41e0cff72130d5ae6d033a26ba948b735a55b91bbe4a7de8,0x100230838659a5519,72096112250821205,0x1024406647c0b6827c03ef2b,0x4035ad675b4b268b,0x10356441406647ad02da68f19,281625438479770,4400397476246,0x2111220bac3cf0a4bdf19,68756210566,275024842265,1074315790,0x8011840c32773,275024840217,0x407a200fa5de1eece7,8800794887219,1074315782,4297263129,137512420403,16786184,0x402952245106490,0xc4d3f220d33f6836683c1bdd81b3c5,0x2029134fca28834cfda31a0366d3c1b18dec56c,0x100250e2841926a8,0x101488458c7c1b1e83832dddbd35,0x4009438a10649a,0x202874420c976995e8095894f0b72d]
def lit111 : Array Nat := #[0x10143a2451064bb4caf40684e82ab0deec,0x100e46a1c544d25cf7145106498d7da657fa8,0x405227110057af25fb094f0b70d,0x8012871427680c97ec,0x100251c4057ae7af5b4,0x2004714200af5c8d653b,281634128019858,4400533250310,0x20440a2645be4d3c6c7a3bb7bd2387,0x807235220513248b7cddbde9,0x4088144c8c7f5a387,4400533250322,0x1002522f94513231315f82731c1a4fc56c,0x1014287a77a5a9eb,4526458499408015,4400533250330,68758332036,0x202822e3032c6343e0acabd047a406a5b0bf,0x101471818c587c15fa55fa406ab07,0x1035541189c60658c68587c7d15fa55e823d20,0x206aa822544e303346342c3e3e8afc387,0x80a38b308afd06922f,0x400941129c60658c68587c7d15fa0,0x2004a0894e3032c6342c3e3eae1c57e,0x201ca8318b0f81b7f5d17572af2d,0x80a3832c2b068c9f,0x8012853832c62c3e0a86dfd5e60,0x2004a1c50cb236a6,0x8012871432c8da,0x100250e286ed15615a0,0x4009438a1bb455856,276249532432,0x80128e2e2f5d960,1102284367184,0x80128714324bd7,4400533250450,68758332038,0x80a08b9944bcc60,4400533251766,0x40d552461d65522d7d675a47fe,68758332058,0x8052a3882b9930de460,0x40483a8c6b61bca9cdf6,0x2028702b0eb926c8a89cdd647137,1074348938,0x89e263c8063bd3087,0x5240a725f7a7994ddeeb9b,0x8012872d1a24cf9a30ac295f,0x4051e19a12cebc7d563fc2b30739fd07ab,0x100250e19a12c9be15,0x526361477e3affd,0x2004a0cb52d8fba2b87855018efc3cf827b3,0x206aa8f0cb0964cf5e3eab1fe5018efc3cf83eac342bef4,0x400acd1501e0b1ec016773,0x100250e19a12c9be,0x40094386684b26,0x80f0cd096339e84a9c7ffc,0x5e1960da24dec8325,0x8032c258ce7a12a6ac7937c7ffa7155,281634127061292,0x202c908e4bbd08792b9bf885e113,0x8092a0cb08e66cb7e5de9b3d1b9c9,0x5e4834471076fbc2113,0x202822f241a239833afab87e1]
def lit112 : Array Nat := #[0x408d317e656076482c330be2a5a6cd4,4402550728834,4402550728854,72131391141520998,0x20649b39079053b977bd9c866b9bc5,0x80218f1d12868799,0xc6a8e2ca7efe1,0x2014cccc0e661a3bb0d7a868f47fb8b2e2bc3e6,4402450065556,0x8067fc0e883546b6e419646e74349,0x408d33fe19381aa30b721e2caac791b9d0e6,68788282274,0x100431e190884b4fbeb23cb05699,0x4011e38250b7259c50e1,0x100433008b7056c543f57beb539d85,0x200863c73aa7ec250b7259c7150,0x4010c78e19094c96,0x101e1985784e6483f4bbd086113,72131391112095026,0x40b0cc084b7a5699,0x4010c79642ad21e971c1,0x4010c796425084b7a56,0x4010c78e19094,17610202908226,0x4031e39643487284f91fd0,0x200863c7175f60d21c96,0x80f60e64462995d08628b,0x103d4c7b0386434b5cca150,0x4010c78e19532,0x200863cb25d7d83487a56,0x80660b25d70d2173a5450,17610202908244,1074816910,0x80219835a9212b3f34a40b,0x200860ef52b82156a4ceab1d659,17610203239465,4402450145428,68788283522,68788283540,1074816930,0x11176370a025c5954212d096c151,0x100433229a2b484b42f9,0x2008661438b2a8427ef,0x80219d645345690969fac2,16794014,0x129982a0a124cfe250752423a0,0x4010650fab1d2423b02a5ac7d3,281756872745878,4402451136654,0x2008323dd43e3a9214aabfe760,68788299010,4402451137440,0x7d63414757461a732cf,68788299022,0x2008344bca50fa47d243656760,1074817172,0x401016e0883a5966c7,0x20080b70441dab2cb,281757069476758,4402454210574,0x100405b822369557ff41a31d,0x200835c111b1ccaabfd6,0x10015cb82daf657e1d,68788297888]
def lit113 : Array Nat := #[0x401068b039661,0x2064c83c0ebd98bcd3d7e6c4f,0x80202dde216072c73f,4402451063702,68788297918,0x100472ef1c0258694a,275153191453,1074817154,0xe48457320c09e3bb392e67f72a54f1ff25,0x2064c83faf4e98bcd3d7e6c4f,0x80202c5741f1c73f,0x8020d7403bbe1,9109150903083817,1074817184,0x80202dde21b8429ffe84a,275153194593,0x100405bbc437085d8a,1074817166,1074817174,4299268705,16794018,68788167182,0x100157f6ebb10fc2206c68f7959d1d,1074815112,8608803284947,0x10041823961d859d,0xe4eb85ec45d936b03,17609770898973,0x110a67ea0b523381c7d3,1074815118,16793986,0xafedd53f62bf1fbcec598bad4e55f23f9d,0x7275faf5936b03,0x40332417f6ea9fb490278afd7b6a7ef39fc45ce,16794016,0x88533f505a9190dc0e,262406,1074921630,0x802101029dab2cb,0x405df9036b098d6838c9f,0x802101029d2cb,137589969615,16795650,16795678,16795666,262432,16793758,4402363392421,4299198049,275148684882,4299198201,1074799506,16793742,4299196246,67174941,137574403071,16793750,2149600255,262402,262430,0xc6aeff00d05219b26de3ebfb,1049697,2149777382,33590271]
def lit114 : Array Nat := #[4100,0x2020d59b6a22fba323fe1a1,0x1e551b53604fb70f7f,0x400906acdb5117dfdd1e1a1,0x80a359afada9ba3027f117ef7f,0x10029906a5265acdb5117d09fd4dd1813f88bf,0x10029906a51c6b344427c,0x2005320c33ea294710,0x808434cc6891489f,0x1e50984aab02768151,0x4058794b74a521ef9f75f248169,0x80130f296eb561484be7fc55,0x1002998794b75aa047c,0x31a16895422128ef7581a5694d51,0x80168914d0884be7cd60696469,0x3ca158126ac1f,0x801546b02bb73d,0x400a66347948a6a811,107223685,0x40198d095229a31f2c55,0x80c8a85c02eeb7,0x1006998d09522ba6a83191f2c,0x2c69e242d206593,0xae7d84a53f307938,0x401a6634257948ae9aa0c647c,0xf285a58849ab0a6b3ae04ef5f,0x2004369625201223f1b7a7cd1debc7b2455614d51,0x8010d331a58a451888fec,0x40086998d16b115257948a,0x10021a66345ac45495e52,70405534952527,0x400a631a7090e4b735,0x2031a18d39e4804bc9953893d4,0x10266342530a69cf24,0x80c1851ef8daa3f81,0x81330674520e78daa3f,0x1002998d094ce8a41c,0x80140c18534126a36f5552a,0x2005031a185341341a8dbe05554,16820782,0x8014131852023f,0x2bf7634a14f364b26fcf11,0x4058d14f1f9e32653,0x2018d2ac7de1ee04f,0x10266342531aa14f156a,0x10266342530a6a8f24,4400740876944,68754737546,1074292774,0x2adf099a7328c7b094ecf76551,0xab7c222a41c669dad8cbf31f8e0c94ecf7,72095158921266276,1145214642485,281621311881884,0x20003d24187db0d64,72095055842257973,0x2010951622f50ef11,0x1010886117ae0c6e9a528bb49,0x10108845e8c4f4a51768c7,0x40422114c7e8c3d1,0x1010884982a8d917ae0c6e4f456e19b69,0x404221260aa2c609ec61345eb831b93d,0x8010c424c3455166d2184d6,0x100218849060ab24]
def lit115 : Array Nat := #[0xf285550bad27b1c74d09eda93911,0x400862124182ac,0x2b9f08849830daecc1d21721ca8dd6,0x10021884987d30daf1d6af30748587ae4,281618997118474,0x80111520d5c639297391c,0x2004418fca627e38f,0x100222a4055ab8c5758267b10785be4a5cea64,4400296829976,0x211156dc292af95fc8b8657694d11,0x2bf70884aadb82a55f2bf917087e65769,0x400862124382a26a645c,72094566341741193,0x100222a43890a69c,138056928399,0x8084425b70522d1da7a2b70cdf572a17,0x8084425b70ba61329168b121ec13ed913d,0x8084425c21bca6917b4c766e43470b7,0x40086212dd39e2429ab0c7656,0x4042212db8437ae94d22d1676ecdcfca17,0x200431096eec73c486131529aa2c,0x10021885d30daf1e3cf13f3fd969cbd6,0x400885ab9f0e27f6272ff87870c7,281619399772426,0x1002210bb261df0f789,4400303121444,0x100222a436e1b4a5135a5c,0x8011092057bd8e786d2ac,0x100218849039e1b4a,68754736272,0x4042206c6a49be4a5,0x808445513329974ab94a17d5a1b5,0x202110939129974ab90fd0454a51fb4995ce56,0x20055475d31e2b0b7ebe,0x801109227c54a,1074292754,0x4008830a1555d511a1,8800661760238,0x200441850aaaf1aab23,275020718698,0x400a020c29089,0x100220c41c1b1ac77b,0x4069cba3feb2097,0x801107b71b0c7164a7,0x2004634e74b3fa1fd51,0x4220c6967e128bf,0x100220c41a71956914,0x100220c29069c5a4,70405372669225,0x100220c41a7197ae1654,0x4008830a41a716,0x801581eb71fb27a,0x1010975c421fd92531f7,72095029660833436,0x8011063ed109f,0x4008831a93663ef30749,0x100230a6ba8fb8e0e8522e64b,281619397674404,4400303088662,275025725802,6147939588623139,68754735760,0x80110614b232d1a8fd0454e56,1074292746]
def lit116 : Array Nat := #[0x1002992497110e4e,0x8014c8a96492e2234b2339,0x200535d908d256c7070c7,0x200535c8a9644b7497111a,0x400a6b9172910a9,0x10029ae456d25bc2df464,16786964,0x1002304692bee0c4a3,0x40084b1aa5aaa463d,812766029109846,0x10846997e41f4dcd,0x200500841f155a39694ef0,0x4008c12c6aa6e464d,0x1002304b005a72a6e46,0x55bea2b4d3cefef7f,72096120171830441,0x40084b1aa863d,0x4008c1084afb830abdff0,0x2034816c6de00fc5,0x2004608400b4e168c6b5,0x80118508434e0cf7f,0x801096342a9b10f41b9,0x7e3235adbc2f3fca0b21f2f551,35256860855439,0x100230a10868553621e5e7f95141,0x1fb6f3e4f779a993,0x3f04c18510d228de70b7cb8e47bbcd,0x100260a10869c1b0,0x4009828421a706,0x856355a4b2ef5983677f51b5,0xfc15802d2292cb7e5deb306d47c41,281638354323100,4400599286298,0x10ac19e5a99ae487,0x1f82308711de32a222c1be55941,0x2b9f086794aa646f,0x18908cb0656f6527bd324f,72096120469298361,0x4008c224710590ed2a2b2c1b,0x2004608448e22e482c87695159,0x8011821120ce22e482c876951,0x806084382ac8f,0x4008c108019067117241,0x801302103162de4ff7414fca74,75085144048867645,0x4009828420671e29,0x4009828420671e,0x801185110b9408c94c43d22e487,0x200461440ce40812ec490654b7109,0x80114458a13bb28f748b952dc55405e3d711,281638354321820,0x20312ac3510d163ca497,72099418706382942,0x573e640548c1779f9,281638354321822,4400599286278,68759363848,0x201855036f4017052,72096097239531636,0x8025dda85acabe34b6a09,0x4009828469ec1,0x80614d5036f40152,4400599287454,68923450770]
def lit117 : Array Nat := #[0x8061425d4a2bdab23810109,18341413391961,18343303639667,0x3f0465ce0c2ab46f0e27b7c1,0x4008c12e1ae568d2ddb0,0x4008c12e19ab95a34b5576,4400599286170,0x26243ea8fbae881d20682309,0x4008cb869281b7a0c87,68933010486,67871937,2171900491,0x80c1855d2505a77f,0x2005754874c1dec,4400599286174,0x312638300ac95bb575,68759363846,4306163090,68759363866,1074365060,0x160c2b04da8b69500e7fb35f509,0x3f04c1856095f4d2d3cdd85280719e,0x80640560ba74c7948c00f025a11cc5636b,0x20190158475ce5d3a63d76e79ba520a468109,0x2a0b30a8ebd85230aaa87cd08ee3277,0x801185611d74cba63d76ee16984c829185565575,68759364102,1074365064,0x189098317c7516af0d646eb1f7611a8,0x7e8174ee16ba87cdd7ef5f,1074365062,16786954,0x806247e7caad5b0e4da5128,0x80625137d919,0x40092863f1273,4400598769976,68759355780,1074364934,16786952,0x40333dc95b39340b7ca00f,0x803576d3f3d4667b84a104adac8c14e,1074364712,0x1002638591d68eec6,1074364720,0x4031cd5b961ac,0x4033245b9641a,16786948,262296,281621342315162,0x400948efc8787637b23c876,0x4008850418a930,0xfc164ba720a309fac8e42a43d1cfe277fa9,0x4008851e2a441c,0x402140d1f0ba40b983ce8ebcbc9f4b5679a80e0,0x400885062a66b525fc4c1c14f3af27d22b5,0x200690a0c1a3e1768660f3a3af2f27d20,0x8010c6135d0538ecc63f,0x4008850418a99ad497f143307053cebc9f4,0x100221410629060bd6a4bf8,0xfc1ab253482c506d9a7a928ef,0x1002592909131058a0653b6,0x806ac24973d21,0x1002356192bc2b2d2bc9c3a224973d,0x100221e2909105d228194e]
def lit118 : Array Nat := #[0x801a41a952263032bf3c847787a,0x100221478a42441748a0,0x51be1184e61a99d09f,0x8010c52061b310598e,0x801103148305da4c4166,281621342314890,6598708256,281621342314928,4452476586138,72095055850845304,0x402124247d73c76,0x1032212420d2489b88ddf5cf1,0x400d212420d220589b88ddf5c,0x8092104ac4724a3be18f04f02f81bf6,0x404a289bc3dc09e357,0x4010d52420958814e493d2d5d,0x20069023dd24c83420d34414e,0x203cdb032cac40b237b2af755d,281621342314912,6914365100140089,0x200440c92130d4ced38,0x4008810ff653f6d42688e7dd1c,0x8011023c53f19b509a23b4,0x4009240e4d477969f8,0x10029a27d19473c31fc,281621342314894,4400333473670,68755210526,0x100258a819685988e,0x801a415068cb227db5bdf0bf3c8477a,281621342232992,37014771713459,0x420d58a1a63a8,0x4009411628698e,4400333472390,70404217013366,4647954107718065,0x3f04b00c690fc964db170,0x400941162894e,68755210506,0x2004a089443ced939,0x40cac50459218e8a0,0x400ac116e9218e8b0,1104475438105,0x10025164867d8a6936,0x10025164863a29867c,0x1002b14116e9218e,0x2004a08b24c4f39,4837172596704764,0x400941164824848e661bbd8a0,0x15cf84b0c61bbd8a49bc,0x40096e9218c372b322ee8,68755210502,0x400941164a64939,0x3f044a742f884b19dd,0x40096489668a43bc,0x10024a23b67760471664b,72098903664240910,1134984474492,1074300164,0x624223f72567643fdd6179d345516f67,0x7e08853f57c793d207d676bd3c5dd937ca9de424d60,275020841566,1074300166]
def lit119 : Array Nat := #[16785940,0x400a842a3169c5,0x100220640a38e56f64a3,1100115896438,0x400881a840a38e44787a,0x400881a84004e39,0x400a84006ac531,4624745669845,0x801a357118b6,0x200440c854b7b3875f0e4a3,0x100220635a1028c4e1d7ab90be1f87a,0x8011031ad081462b7b3a2ed,0x2adf0bc4458a743d2a7fcd,0x2005508e4b14de5ef27a1e9,0x2005508cc9d623ac53e9a1c1,0x40086a84664eb11d199d3d,0x201835080eaf8d8dec8f215d,0x8011031ad080098bdfce,0x100281e2aa319199212f7bd5fa,0x102861a88440e497,0x81424bd84cb7510b1bd94140b6217,17601319636993,0x201821aa5d44df4,0x1032b0c12848eab57c,0x8011023c3c748ed5,0x8012091d04f83b89bfc,4400329287566,68755145118,20013736,0x400d30658a8df5edda4de5e7c5,72096094550496176,0x2004c282a88978f6,0x4008c18a3b6505599113d,0x4008c1065804e,0x10034818a21993c3bd5f8554c477a,275020580353,68926645160,0x10023123cdede1efe07809,0x102c306592153b0d155c19d,0x42b0c153dff1a3313,4400329286576,0x40cac1ab88975db5205af09,68755145102,0x8011820cb25d228ef7d6570,4517118709769225,0x80642b13e564d5,1074299142,8800658606643,1074299146,17601585632414,16785924,0x99fadb53abc7fb09,0x3f0467eb6af8f25677bb26f7519e,0x3f05919fadabe3c959deec9bdd46,262280,0x200424c40b6924e,70404338764089,68758290864,0xc4e4a08d15ee0,4400530654106,0x8012192f31f75d21f94ca9f4,0x4009440a9e7488bb,4400530655118,563267923809242]
def lit120 : Array Nat := #[0x81914334c4f31,71234345868217,0x2f15020acc735f5,8903806110799,1086890394,8903805958904,0x20643108102e449330,139121968107,1086890416,16982662,0xadaf25e9b12d6460bf3131f795391adc,265354,8903682556907,0x8190d83005bd9,0x8196005b4ad92baff4,4451847073304,0x40c9adbea1894,69560020024,1086875312,139120034795,139129585048,0x73577e7751b71d,16982426,265350,4146,70658510162786,68989594648,8114448310758431,0x7350dd3223acd511f3e42823,0x4ede84eb916aa49f7,0x2021927bba62ccd11d61cac42115,0x100f4cb13e64246b015abdec288ff648170bf,0x14338f1f26c0d6759dce04ef2f,23981496452207,0x101a08eb1221789070acbf2d,4552047764760611,0x80835f1e9811c227cde85,0x2020d7c7a62ccd10471cac4,0x8086eed1378825e392d,0x10109dd8c625c4de208e09f1,0x10109dd8cc2208e09,0x10106be3dd8cc2608e,0x4041c3d311fe10ca4c23678901,0x2020e1eee99804c1f78652,0x8086eed13789e092d,0x10103226e130f701,0x4041af8f76330982,17661336457072,0x2020e1ebf3fa436242ad01,0x40427725c3d317061a713084,0x10109dc970f4c5c1869c4c2,0x2038fcf0d1ad964decec87,16818586,0x27334c40ecf76149,0xa515292d09cec51e2b10f,0x8031024475292d0a8dcc1cee27e,0x404062128a956610456c,0x10101884823a9566244115,0x10100162a4178f765b7,0x20101329d2c7af11f,0x4028810260980b08265f49793595f6ce1,0x4028810260980b08265f49793595f7e6c,0x2014408100b1220bc9acafbaa4a3e1,0x201440811c02c4882f0dad3595f7e6c]
def lit121 : Array Nat := #[282168681620888,4408885650326,0xe68c408144759aac168ab34f0444d7c,29843601084287,0x200d1585a715c139dc888c902755,0x13b7a516a96e094889a82804d4,0x100621208f376305a5a715669e0c8c8c1b,4408885650328,0x8081111db238c15e5c65,0x201440811c63e7dc01,0x80510204719b3e7de54,72235732250600981,0x4028810238c79c0525,0x100a20408e32673c05,0x100a20408e32653c,0x4028810238c99354,0xe688123becb98366b7a1a7e3,0x201440811c64d7306f8,0x10084821d41a92945017c2fcabebb7,0x40b2f744359d6caf,0x100a21209b47506a4a51405ee2bb77d,0x201440811c63c0ada3a92a37a543d101,0x201090563d7b53a2521a73f,0x10084823ac781444752496f4a875310fd19929,81726629994,0x4028810238c7815b44476425,0x56d69a0b1aeb7,0x404a678e4b4747a5513fe1,0x202c8ec75c49643b,0x202533c723a5a3a3a9d386a,0x1603b04ec7a4f8b59d6caf,0x10081023ac99e4d39b815b7091c,0x100a2040ac79b4774a9417dd129,0x8163c723ba3eec3a38a3b2fea,0x402881023ac99e6d1d9307489,0x200473a18fd1481f13f,0x201440811c64c9ac1b,0x2b6b20e6099963d77ed46af77,0x402881023ac99ea9a8774c1f905,68888838286,0x4040811e194d0162a41e1,4408885650840,68888838294,0x2adf6132a4967becc0de8,0x10101961111f999e14bddee5e6a,0x73504ac484343c681fd981bc8fe8,0x202417288995ae3aa88f425,0x8082562421a1e340fecc0de8,0x10120b9444cad7342575,563825282549311,0x402920ac444ce2e54,0x81cac6f512c9dec8fc506277,0x100a202e5e95933c890db98dec8f5ab966e8,0x40288e559318de8e3647bae87f325,0x40288482b1338,0x4028619618111324a94,0x2014324329f36132692a,0x80910b4a2fcbb77999fd,0x2020910f4acb4a2d6c6fcbb70f1a07de6268,0x4029209e19211191a516d54,0x573e574c95a1e7,0x80824f10c0f4acb4a2d6878e8,0x4028219e532469adb5bb425,0x80424110f4acc81b7165e25d7e]
def lit122 : Array Nat := #[0x80510904f0c90c81b6b7693259779,1076388098,0x40120310151baac5,0x100a204829604a686a65773d90bf45f9edf44b68,0x402167f05280c2fcf6e95f,68888839594,1076388118,0x4040680ca9473cb9fd,0x4040622032a51ca3c,0x4040622032a51cfa8,0x4040622032a51cd3c,68888840852,0x8042cfe03188879f9fc,0x10062206303f39cfe4a3e,0x4018859facb0e273f39ed,1076388138,4521297159157149,4539006433380749,0x4040622031154738a18,2164576787,0xadad03840e667ed,0x4040620480c4551ce28,569334517043061,0x80811018a783f3c5d18,0x4081cd261151192a56f0,0x2040639a4c22a237925,0x102031cb9d261175,0x101018812031154738,38590738533175,0x4018880cfa48da18,0x100620480c73e92368,0x204061f6e42db9c5d18,1076388116,0x401881203116ea18,0x40803689a1bec87,0x80425022eee2971,0x805102401a8bbba89b8,0x80310240606a2eeea2691c,0x100a82696fa01c3cec87,1076388136,0x401881203116ed18,0x20144090181a8bbbb49bc,0xaebc459437ccb23,0x804403bdb11729,16818564,0x200c4048402a3107638,0x8013100a8b08bf49c5,0x2010120252a3520c3dcf7e3b7,2207632077483,68888831374,1076387990,0x401880989e318,0x10024caa67c528fd,0x402024caa67c528,0x8031012da64d54c9b1fc,0x100a1a645fe12089d1d4,1076388010,0x202040498e280f03101,0x200499e2940fcf0fd99,0x8081012678a3940fcdd70,0x201012119e28e5052b83,0x404080908cf1472829,526119,0x80904842aaeaa09d77c415a]
def lit123 : Array Nat := #[0x8092c5255c14454,0x8092d114aada9575d22e8879f9fc,0x8092d136e0e29575d05a59122e91c,0x8052aaea898ad08e1e7e1,0x8052ae0ba0a92a2543315a11e8,0x100408a887c836b5175,1074880650,0x80905d343154ce5e509a86e54e,0x55beb6c72336ab53,0x4011609a194d9,4402711208340,0x4010c62d8d6e4d3ac15,0x2008621743b71b635b934e,0x4010c42e876e36c6b742bf8,0x2003318ba3cdec7b7,68792362630,1074880666,0x10167e6217440c6a7304f8,0x20086217440c6aa178ce,0x202c7362c32a37fdaa,4402711127352,17619857534314,0x202462175425e31961210d3e2c835b,68792361364,0x802452489d2c5597e524ab6b7f,0x10048ba1ae91a644e768306ec1555,0x1004310ba2068135b8e,0x4010c42e8635bac78,0x4048c62e8e46b9e1969f5,72375052684858392,1074880646,0x400ba8555353aef89e6e36578,0x10120954d4ebb2dff1059569f5,0x2024174442aa9a9d74ea196ff8829e6d4,0x10120954d4ebb2dff10569f5,0x2045d38aec0c8a035b157d,16795010,0x100483a9dc9d9c655862,4402712260500,0x2009075b7d742be2,68792379070,1074880922,0x40116ebe95d985c62,68792380948,1074880952,275169514741,1074880916,16795014,0x8082715ed8129a,0xadad786742af8d646e31f7ed812902047c,0x4059fc10abe3591c83d2bf8209dc454a,16795034,16795064,262422,0x100409a3847e6a5533995ed,0x80204d7c728c87,1088955292,0x103a8a61279ca42fe448d68f715,4402382078868,68787219982,70442261326783,281804073093204,1074800312,1074800270]
def lit124 : Array Nat := #[17400724,0x1dd3bac94778d7e62ecd7,0x2110f54b921ac8b95127bac09f019,285093188400,4454581068,0x10ba3d9e4b22e5685186eb02719,0x84c7d427e738f9ced78eda08f5145,69602829,583889853707589,72986231848873,1113645878,0x8592c171afa8fcd46be36d,0x2e27ce55d660ecbb,0x2e1d2aa2eab7b983a8de47e4b315,1113645872,17400716,0xa37c85176c37a145,0x4e5e38eed03eeaf87,142546735100,17400752,271886,570165031081,138684275,18245281038763,71278611510,1113728304,17402004,0x10985104badedd40,0x2130a2a3f04becb7b75,17402002,1113639990,4671800762376005,0x109354656957aeb7b15,17400624,271884,2227184596,17402934,271920,271892,4248,4444036692,0x84702e0541bc0,0x8493cfd55eeca0301,1491961619375,0x4259a84df7b04f988,0x84b3509bef609fb195e6,0x2124f3f4aacd48c3137dec13f6,0x109e566f47568bb4b9cabe6,1111018506,0x2128dc49e4313779,582493675869632,71763804585,284420740137,0x4251b893c84479,0x42388616f528e0a3be60ef77,1111018516,1111018496,0x85a28e0eaaf1d6e70b7,0x108e8887451c1a529,0x423a221d14706976,17359664,17359636,1111016064,17359626]
def lit125 : Array Nat := #[17359616,271244,17361940,9377598219135334,0x205712a5a7802c8,17361930,0xeef4b2425e300744,17361920,9363700939879171,0x211a7f421c1a5d92e7117,17361928,271280,17359488,0x10946f4a71fd08f5,17359496,0x10946e71f4ab8d4ca86977,17359526,271242,17358868,142203720451,71103956134,17358852,271232,4238,17344788,0x8527da363117,4655338213156597,18184914895142,72739659580661,284139295236,36601540061343,17342476,9426397855237596,0x1080fa84810a7feb117,2219839367,1109918212,284155111583,270976,69371909,270984,17343290,270988,271034,4234,73053134533980,71202644484,4436912287,17383458,271616,271624,4244,1107329820,17302028,69347420,0x8402c7c4e9f5,17302020,270344,4224,4232,4282,66,0x4a0186e22871ab2a1c230e906fc,0x44637a030ea50af,0x543b846787a4a1701]
def lit126 : Array Nat := #[0x94030259523a750ee94135a1978461d,0x1280d846fd2f1cc26c8f35615ab8c8c1245ff17739dcfc,0x9403025953b29d1c1ac8f4135a194646,0x9421c6aca8263f86e475f0af1d,0x94010c08a74706b23d04d686519,0x12802181143ba504d598f432ac7c6,0x128022260453a38372,0x4a12a583f1df0d5b5962c61d,0x4a20459f98962fc,0x940106e712a7a60fc77c356d658b486,0x4a008898114e8e0d,650937461017459,83318939773633358,0x4a89811372e874a531e88f8975fc99fc,0x586ea0286a6aaf40312f0f773bafd296fc73c6,0x1280898114050d4dcba,325464239392050,5085378740500,0x12806d1074ff0e9dd28284b7c6,0x4a02213e1d3ba4d59504c7dccabf8e1,0x2044c09f24c6f263b31ee40655ebbf,0x250113026df0e9dd24c74135663b2a098f29,0x10074ff243bd44fcbfe85b,0x1391fcbc72c7f0a17f8,0x4a00889813e38372,0x4a00831810e0d,8822804958067,0x4a018f93557a0179fbafe5befa08b2519eac6,0x3130dd24d5abf8bb9dd7ff23bb1e1c65ee4ec703f221931dafdd9,0x102261bfc926b06f25abf880bb9dd7ff322f4ddc89c786057354d9c65ee78,0x6269d937e47772af4232f7277750d880e0,0x4a00c604dbe4dcba,0x250063021c8f6f9372,79459042820,1241547544,5518,325492319399612,0x537a018948646,0x80444b58a06e5d0091ade1eee749c,83318843958680762,0x1790ad9339cc67e4ff1a725,0x1024f06b8666412625f5a5476afbc5,0x4021693c1ae197a641278ad59fe862369,0xacabff066d44543ef0f93bb20e4fe4abd7,0x10083161246bc1ae355571e984504971e143eb3f,0x1586b9c984505d853dd1a55f6b033925,0x405a4f06b865e9904969c5897d,0x200d03c868c23e7,0x405a4f06ba07a64127469c561,0x202d27835d03d308a093c58c29ee859b69,0x131611a19c78450718dd0945674e6061ef267,0x131611a19c78450718dd15fe4a2b3a73030f7,0x4031611a1ae81e98450718dd15fe4a2a72c73,0x315833832f08a1c2ed6c29ee8aff2565,0x80644b0963435d03d308a0e3c429ee8aff25,0x80b0ce698a2a957,72527766670829923,0x4090681e434c58161,0x40686b9c7a611d15fe40f,0x40586b9c4971e5d314b46817,0x100c89612c5246bc1ae8005e984504971e2c6174,0x10083225845246bc19e6ea2029,0x101612cf0679ba882ab11541e,564063707153803]
def lit127 : Array Nat := #[0x130b634c467df8fb87ac12657b,0x8062d60ce16963d0458d227ec23706b988f651ce727df01,0x5a18f7660488f0f74dfa8fc6bf26f,0x40316b1af06b9ca8b1e822f07a4a44f953ec23706b9cccc46c83d981,0x201062d635e0d750aadae5ad53a804a2f07a1a311,0x80418b59935e0d750aadae5ad53a804a2f07a1a3,0x4020c5acc9af06ba8556d72d6ad5e54025178,0x1008584686a105b5caa76650093111,0x80418b08a64bc36bc1aea10555b5cb5a900945,2573536123,0x4a00830453293c,0xad62afd281001fd95fbd225bbb5abd7,0x80b09602b490d02002f4496f6eea6cf8,0x4a7f24087ecafe440c677761,0x128020c101646921a04006679fbcb3f,0xa4320fb6a5cb,0x101612c0591a486810017b9767778,0x10049121a040666b9e11,0x302137ecafc347225aa23,0xc523490c80c8088a54f978,0x128020c11491a486810011d3ccf3f11,0x4a0083040591a486810299b8b5,0x4a0083040591a4868102998b78,0x128020c11491a486a2029,0x1584b121a87102d3d79606093ed,0x5619c5daa2fef0a903f4,0x1584b1a486a1c4176a2d4a9c5fcf615e,0x405815a48682ae024867b007d906ba77d,0x406921a882a95219ae7c13eb2b,0x40216b34415a486a20ab83d09ed,0x40584056867174b1e122a40f1d,0x403166921a872464bf1a2b3302724afab07,0x40214d1486402523eb03,0x8062cd24350e48e6c97e3475e2b330272b0725,0xd8d243488accaead60e6c3,0x4020c58451a486a20ab8,0x902280bca62a27ed,0x121611405486a204176a4a98decc5e,0x48b1405413109ed,97204267395116267,0x1216b14056921a8416d7244c4267666b575702b07,0x8042d629a20ad243510205b6263ba13ab5b347,0x10121955c2db10915d561,0x443109995d5c99f6,0x1016114486a105c2359884ceccaead0be6c7,0x128020c114ca41a8,0x402121874e71f,0x951648dfda0,0x40584c92198e6a0b496119,0xfecafd68eb1f2d,0x1008584ca44863bbe6afbde29,0x12045014c79514367347ed,0x15921975ea95cee0a903f4,0x242c224320ba37b7aa573b895315,0x2010b08a6882e490c62777418e6ba37b7aa573a486cdc,0x20119243237c346bef7aa573b2ccd4e953,0x40216114d105ca448646f9ddc347b2fbde,0x8042c265224366afbc255bea0b29,83318843958680710,0x4059a4ae7107a601309e4c31d26e5a7,0x202d23490f1ee5571049857bd32d5ca404c2792817,0x1692810618cffcacffc5f50bf9bfa72627,0xd8920f00f15b19ff97afc2c4f8a17f3409e7262b69d9,0x2b59225020f00f0c319ff97afc2c4f8bea17f3409e7262b69]
def lit128 : Array Nat := #[0x941081b10db250df857a8e7a88acc67f15ebe021a765,0x80338b29bfdd,0x8090ea8ba80b217d,0x10020d1b6487545d716501635f21,0x801a338b235fdd,0x20041a36c90ec37d45d716501635f,0x40282103621962a7ec90ec2bd45d73d4456633ef5f,0x310db382319f4b3997cbaec73,0x80504206c432c4b528a54f15d921d520,0x1083464b74bdf42e24235f,9501418351,0x100211651a0f5b1cc0484450ae26b,0x8010832d610928a2d00eec31e17e422272857,0x202c9280d751dd863973c88e853,0x200420cb58424a28b5e00eec31e17e4285711,0x883644294309f,0x20042068cb584250af5145af00775c618f0bf1121,0x2014109806c432c4b528b6153c576c94,8817792321311,0x10836218886f8d4eb4c6fa035d60e72367,0x10020d88658886fc2bc7de353ad31bf90bfd01aeb07dd9511,0x801081b10cb0a910df857da98dfc85fe85ab2b,0x868cb10942bdc7406b80acb1dcc0e717,343058970471448,281617272288533,0x40282b9e54506b2e0829d1c,0x400b0b9e4d47de667e088d25f9,0x40282b9e544d506b2e0829e9,0x100a0a6c2e792d635a89aa03ef6b2e0829,0x80505360db73c96a89aa03ef6b2e08,0x40084e900de1558448e36f5d,0x40904e90550d5b3dca4026b83,0x2048109d1aa01bc2a86ad9eec2524a013,0x108d6b55471ebafc9,0x4e00a9049b035,72234085435475477,0x2116d48d6287e906c31d29,0x40a0213aa91926c50fd9d232,0x1024a02130eaa4649b143f6748,73150080208005927,0x1380902126c3a1a0,0x8424d75881172a3f45f1,0x8024d70dc64a3f45e9,0x200424d85cf2a237003921a117252a3f45,0x4e002126c2e792d51a91b86874050d0829,0xf5c648024c7066c3,0x4e002126c3a79a91b86874050d08,0x400841a855575f09f,0x4e00a08498670e9e6a46690,0x80160370b0fbfe48,5360296413616,138647997299,0x40a8210c19021288460,0x30a6202a57f39e9,0x402aa084306408154a211,0xd41488c8101312ec0cea69ead27b4fcf347,0x1380aa808491310205764a2ba0,0x12a14c40552b9a3d6195e9,0x4028210c408154ae68bde83b95,87823096425482261,0x4e00a904610220,0x100aa0231020e469a92ba944be26e83b8835187347,343058970412040,0x20554042306cc610d949251867d4178bd2c9b]
def lit129 : Array Nat := #[5360296412688,9143952313985831,0x9525410860cd242412e5882233479565,0x40a8219621270c264be203d5f61af81ed,0x149c0d57de4d68a9c6be267e5,0x4e02a0843162128097c39407abefc54ad81,0x9d504218424e166fc3940790f8a9925a7,0x232412e184d14e502eb03532454f72267e5,0x1380a8210c5884a011f102e80f3d21,0xd410c42413138824a020573efe4c39dc54e5,0x3254118310904c503967aa092f92a02aff05,0x4c19289c309d88a7281757fbedca94f954,0x23388e74f7a94e5feba7,0x270054822cd24243b140bbea82ea23347,0xd4141daaff21,0x402a4a8210c1b64a0f541255965,0x8125410cb1090eb861325810d7f8afbed,0x1024a8210c196d921d809564f7c21,0x8125411836c94503967aa092acf802aff05,0x9c015208b6c90ec0ba593f5417511,0x1a0219270e673479921,0x6aa0212446692121d0989c5d399a0a6a4a9347,0xd50a60ccbf49776e07bcb369aa6290ae8d3f60319f05,1114083973501,0xd54050a60ccbf4875776e07bd74b36733b935254c50521,0x12aaa02106d51d0971256655fda5a02aff65,87823096423210400,0x1084306d926835c44485606afb0f5815f4,0x805050a60a904a71f,0x1024084306d9268f5c444e7421,0x423084a26896c57f803d4,0x6a08c20249516c412d0f5dacaa7bd1ce26b,0x205414898311156b0b8a7dc06c41052bf803d60e8e7c5,0x200441c8295fe07efa85f,0x102a0a44c1888ab585c444e404e476209682c0fc01f6ab0795,0x20495052260cd2425134c2e2227203a1c8ec412d05,0x84424d2bfdf54,0xc4d30ac1d1cf434a1ef,0x4230834f9ca7be94afe85f,0x4230889a6134f9cc19ec583a7bd1cf425cfa5,0x4092a0a14889a6125b058f6ab074f7d0815cfbe1ef,0x400884fb9cbec0fcafe85f,0x1024a828530622268c6ec269f1139d0e476035df458f6a9b395,0x402a4a8210c19615d9a11,0x425884ae7cb96076289c35e0a057f9,0x192a08c5b221ab9f2e5160761ccd44f9a1af05,0x192a08430658576ca2896ae7cb94,0x206d134bc3b93d68a433,0xc862c7733105,0x20042a430ae7d74efa8e7,0x4e02408431615d9a3dbad74,0x947b6a47b21,0x1477ac2a907d55e19edce4f2bcb22f1198ecd04144767ab,0x1016b591791ed23eb03,21441185650709,0x350493dabef6981,0x81550109223308e74d49ed5d48750605f79ccc8,0x80549504218330b709362e58befd96d,5360296412704,5360296412726,0x81254118b02dd9ad7803131cc869b14,0x1024a8210c5816e49cd897b47be44c7321a74,0x201525410860cc2c0b724e6c4bda2afafbc8,83754631448]
def lit130 : Array Nat := #[0x4008485322ff4a727,0x108c2d193d7326c48b929,0x40282306e865f78732526c48,0x4e00a08433a197de20,0x40084306bb2e084525,0x100a0a960ef970d10a3f45cde9,0x8050426060d752e5c58d10a3f45,0x4e00a084c0cb9d694b4672e2c68829,0x4e00a084c0c6db9d694b4672e2c688,1308666116,82490456,0x4ec3a79413c6878c25777267c5e535,0xc81304e3af7168e94a67ff66a922063be613190,0x27012058304e3afd0ea55ca533e8278dfd988,0x2704bc383c5b541771d9fc417a57d2efb2a1735,0x40fa05058a9d2be9674cfa85e16e32c9d0,0x1fbc52bf1b308ed6,0x40a3e83c63aea0b1538c94a57d2fe9674cfc6ccaaa1785b8c23b,0xc75d5616e307fd0,0x2701204bc3c20135f8b04e3afd783a95741794a57d2ee97f4b3a67e366,0x9c0058754be0ca55d47e66687fc8,20447908,0xbcc0c836a57dc,0x100a7845ebb034cc9b,0x80f097b17fa181b8664034600f8a0,21441152816678,0x94f09c69430318c9b,0xbd7b17fa2c601465384c8a0710,834632624081951,0xa867c3312c6f,0x9c03c25ea9de2ff4589a0aa19138b7daa33303,0x20268ca7098e7c32c6f,0x4e01e12f54efc45fe8b1850c8a0d519,0x68194718de1a7c775,0x153bd00a328e2c1aff8766c6f,5488935121068245,21441152816672,335018012760,85764611270197,21441152817562,335018012774,0x4e01e10854eebf74f598ae7d19e64b7e0,5234656449,0x4e01e1214299835,69323491191919,0x81f0ce2012b27,0x421908995fecc2301bd,0x4a7840867284224c76611f84af0d65,0x1086422657fb308fcbd,5360288163360,0x100a7840a66061989045,0x449108668f50d14bd,0x4a102190b142cfa5133237b21,0x1284086690d14891bd86ccb48b9e9,0x942043345a742cd1489991bd86cc8,5360288163344,83754502552,0x42352d3ccfc88dc8,0x5ef9050b86ad75e23f,0x80f081746a80fbcf36d304e67e74,335018010165,0x13807829ba190a3f716748,0x13807be6d4f58c8396243fd9553d9995f0,0x13807840a6e86420]
def lit131 : Array Nat := #[0x203c205336a88c800e1a1040ff9,0x9cf4dd0c8355b9686c3,0x407840a66d511902d380e1a7cc2fc8,83754502544,1308664102,5360288105504,0x8922118343fd068f74,0x402ae10231841a2f79c7c8,83754501648,0x129e1023063eface29426c40a404b4cb5d97f7572,0x4008c1b0714a0262763f7dea7eccaeb27,0x4a78c1b0714a19714fdf7a9fb57db1dc352,0x9c0142310112d765,0x5e08c19859c5284d881486996ba5327b781,0x95718a34a5327f7987cc5d60723719,0x2700508c4041b0f2,0xbc360e291b763bb1fd2,0x138078c61c5284d56dc6bd7cf1b781,0x1314a15c71af9879ebd2,0x9c0142310106c3,0x4e00a11880865,0x2f0460cc2ce29426c40a404c0cb5d299,0x1782306616714a13620520260662fe4b5d2,5360288106504,0x4ab8c50b4fef3330f98b80fda5606cbf19,83754501664,0x101e08c19a214d2c4b2,0x4078230668f48534b12,0x101e1244230668f48534,0x4029e102306cd59a214,0xa3bd858f36bc33dbcaf2c8bc4663b3483ea88ec54e4e7ab,0x407985a85e1c56bcb22f23d8ecd20faa23b45,0x4029e102306616688,0x100431ad92c59cfe654,1308664088,0x138078408cea0210,0x9c53c2046369896ae9e02025665,0x100408c18c545ca085804f6e52957,0x4010230631752d728c9b12163d713db950cfbec9b,0x2700f08118bf7317580858f5c4f6ec9b,83754502152,0x4e01e13e33a83650,0x99b3237223a10cfbec9b,0x9c03df18da9ebd955135cb5fa646f3b2e732b911f2,335018008677,0x2009f18631ab709efd9ee7b3,0x80f09f1862eb446aae2ac53c27bf9d,0x1004f8c31758d5b84f7e7b3,0x80f09f183303cc5d60a2c6355563d29,1308664096,0x4028408ceb0c8841d9cfd0,0x138078408c6d756b2234,1308664072,0x4010c6b735543d6cf75976e77b,20447876,0x62fb84c4f4257d29d,0x1d160fde34c82f5d4362a7e185b989e8,21157521089,0xbda311037c1b3a13108268199d7979ccf2,0xbda311037c806ce84c4209a066772,0xbda2c0c806ccc4209a067c9d,0x2f68901048c8d4f2,0x17b4583f78d3201b33108268,1308665382]
def lit132 : Array Nat := #[0xec8c7ef980a559c,347239768086,0x1d989299a47b3003b310f6ee20eda,0x3b234494ccfdf3002689eddc,343788513664,0x89aca6651035bba6f21bf0af863955e5503e532b7,0x84e37390aa49826b299947ef206b776ecc6be27ee22ec979986fc2be18e55773b65527e96721,0x3910ee7b9f7c73d7b6547667af59,0x2138dcec8c5333f78eec81adccfa6be2f5e22ebdf9986f955dc,5371269526,0x1b9d91a2667d13e71a,5371269532,83926086,0x50b94995b8560,0x211d9d4162a7ed49fd112aea47954bfa59d33f1d7b946ec13708388487e5a7,5371270016,83926094,0x1112af2b7304e60087e5a7,0x212dac44abb510f7260216252,0x10ae56d62255e563af7342ac13708980,0xdcadad2444aba91e552ff7342ac137267d8d,0x844375ab88957523a67d46f10f70899f6252,0x5009c4b4642447,0xa026b112ee04f41f879cc570b7,2750090158881,0xad5d48e99f51bb84168c766447,10742539683,1311345,0xa01006a73101ffd558ee2298ffd,0x280401ab23ce62078c55,0x5008658e8db9a,3323637148783,0xf953d2157acb4454a3a4aee7,0x103c7994162a526fab1c972,2632617,27733,84961931,89223535,82995851,2710357,115029,85486419,103934803,87649107,736726,103344523,82405771,84044875,85945315,83782627,88108003,104131555,2868053,107861,86207563,92893623,88370251,92890771,2890581,19542,22029,679126,637142,695510]
def lit133 : Array Nat := #[660182,21590,2775893,123305,2882473,81321,2928553,2702249,2769833,2534313,0xa1fca35318e692b,0x46b6f5f31c143efd7,0x231847f009be6ba40be7f5,0xf0a231d98fca1ef,0x78200cd618df43729f65117,0x13511cd30abe010c65117,0x2b2789c9fa4ee763d5,0x28df4a7563e32639a68b,0x58e73a621321c4de80b,0x402118ea50f037f,0x2b5730d72539e9b34ddc9fe260,0xb31e356ae7f795b8eed3769cf,2433250733853,0x7a98291797f677741,0xd4a7343f8d4df5ef5f,0x119146f2d0d3d6088,0x119e5af55878e54b,0x1795fdc002c7e6973a7ade1e8a394f853b2ef,0x46799d1a78c84432ce53e533137afede2ef0f,0x40505c172ebc2891978bafed96792b1f,0x4661e624a9634f0885fd8893289bd4,0xce817d40990e37710456ae8cb,0x2f312b33a8a7234f0374944388724efe90433214777,0x2c08ae7e7469fea50c84a0ddc44a5ae1aca5d34a9c2bcefe08f,5251532039606583,0x534603ca8cad2af595b416888b6949bf2b71d,0xa68c0796b054656dc55eb2b6ea82d0bdfcd88b69470f2b7,0x4603c6207ab594ecfaa0b152937f2,0x534603cf9aab64b8abd656d2c7d1c691689ed29b5c46c59,0x1180f2aad90abd656da22a5eac611d,0x29a301e5afcb043054656dc55eb2b68a9cecfaa58f05a17bf9ba25b4a387,0x50086016b53a0,0x425ddb04c0398215641159,90108827678152026,0x5008601638855,589064164461351,0x20304245d42c6f203f1117fd,0xa010c0787304245d8ac6f,0x5008601670e49,21161884786,0x4540f0e22f64a343df125,0x210a80b1cc117629524f91e,0x201ab042415c157cc4588bee88967f2,0x2804300b5a9dc157cc,0x10082a878857989bc45cffe3c7,5499806377742,5499806378394,0x1085404a6218c555,0x5008601672449,0x108059cb59886316e2920f2197de,0x102687ff1da59f45,5499806377740,85934474652,1108934678]
def lit134 : Array Nat := #[0x420048303305a9dc990e9f74f7f2c67e34e99f19,4548445005261,0x10b600482ac183305a9d49,0x76f8012031a5246067522f18fe334172,0xb1dd8652e9f76d,0x42f8240120321be733302917e334a404ee6bd7,0x2008914b3624dc80f5a1cf,0x85f0024183c914d293323020d7e0e665202f6f5159,0x89025bad362c240711fa7dd3fe9ef6d,0x4200483048a694998106bb4f0ba7332947b963ec0d3b5a7fc6be1a3,0x85f00241824534a4cc0835da785d0539994a8a3dc6a761e86a39d9de76b,0x10be0900483061229a526645a631fc02f4a23532d,0x7e00481286feec0b4e8bb6202c259fe56479dad3fec87,0x44830665879447e9ff25,0x7e090048305286feeccc0b4e8bb6202a30bf612cff2919d91e76b,0x10b60900482ac1eb560cc1694,0x100428b4bdf642bc764df27fad877aca4ce10ea0729,0x84008f2450896f45ef05b2051ee4070e7ad5e15e3b5b0ef59,0x20090145a5efb20449f0af1d937c9feb57470ef6129,0x10be0043a0ab079229a8ac91,0x80255848915a1ed836f295d3bebc95fae1cf,0x108012ac2448a8b4b06de8f37d3949dcd74ebdb25,0x42f824012ac2448a398b4b0b9eb236f943a3cca573eba7,0x217c1200956122451c98c5a31ceca1646df28729,0x109ab039d269e8340ea3cf84049543f26f,0x210481561d2726316940ea3cdf4fc2024a773,0x4209004ab093a5239318b4a07654fc2027ab25,0x217c12009560e49d29089c98c5a2e9ed0b3287e101,0x354863a0ebabe7d0fe47b,0x81750613752543f91fc3d6863,0x29a224d501ab81,0x29a009f3548935a1f9d0681d1b7984d1e6d2eaf9f25,0x10be18013e6ac1c8d6a2d176859,0x10824010e82ac2448a6a2b28610d2925,0x3f0c241824568a0d01a527171d,0x85f0c0087415604290791229a8ac610d29,0x42090043a0ab0724e949a8a801e125,0xa68c009560e24d68aea0d003c27171d,0x217c30021d05583890793a5229a8ac6101,0xa41cc4b2eea623,0x4210e81229a8814b9eea62729,0x534013e6a9126b43f3a0d0eaf9f313be9c74c268f36925,0x5346004f9aa35ad1d0fceba8343abe7cc4fc2fa71d,0x10b618010ef982ac1c8d6305a,85934474144,0xcbfce911724f7a0d6dfd,0x852ff00438891229e4569b0f51ee3af851b5f891afa0d296d,0x210041853d925bc7485b19,0x10b60043883147ace2146d7e246b01,0x10b618010e20c51ec2c,0x8041c991ced6f2f4fbaf3d9de437,0x85b048021c418a3ccdbeb819,0x22112203a20ac87,0x10b6090043883147a1becdb01,0x42d860043883147b0,0x214bfc038830a791727a2d0d19,0x216c008710628f11ac06c,0x42d824010e20c51ee99b6bcf19,0x85b048021c418a3d1a46b01,0x42d8010831e11c975c9451ee3af19,0x85b0021c418f7f78e645d7241,351987606013214,0x8a8021061ab08d85149,351987606013228]
def lit135 : Array Nat := #[76912378861271341,0x11500420c3f7995cd5849,0x115113f66acdb3941,0x205c4286b931dce78dd,0x85f002106288a7ef4fd995c85e6b439336d8,5499806343956,130345138,0x420043882a2d145e91,0x14d150082ebd01a9ef45,0x10854010e212290614846d6a532ebf888d862f02d01ad276b,366139659429957,397219562566311,0x10854010e224e948a60fce830a4236b529aecb5cbafe246beac31781680d69,0x210a8021c449d2914c1edcfce830a4236b529cb5cbafe246beac3178163680d,0x6e208444c4e5eea91f,0x842a008711274a45444246bb0c5e,0xec304c2b41b347f80cafe56eb83,85934474124,0x3b0021022c162ca1bdccae0f86b2,0x1d860900421e4eee50ded441,290683528799685,0x10b6180108793bb868d4,0x1117f7d20a3fe15806a32bf35,1342726158,0x140200499828c51e49,0x140200499828c51e,85934474004,0x4012630b6c4e4aaeaf3,0x2100214944a25cfa3a19,0x2e0eccfbf1a0a021b2a7,0x40126212706a65ef1d9a0a0ecf544fbf1a22d680aba4b701,0x401262121d18d4c3d76a83b512e7bc3c44c745d75643c83df4ec4b,0x21254c012621828c8ad5e,0x100498c88b6c4e72,0x10b60044a23d3efc890dfa0dfd,0x4a707668df21bf4d0686cc95ef2f,1342726156,0x85b0c009310c3c9ddd4,0x42d801306462e8f4fbe4370dfd,20980096,85934564244,0x467d23c3a18f158eaaf9f2,0xc97adac2623,1342727566,5499812135710,0x8c44ca19425a7b761ca9,0x1402196911bf73439431d84573d7b4addbac49,0x1402196311bf439431cb584573b4a11,0x500865a446fdce4c22b9ebda531bee49,0x5008659430b58,0x1d854698c2999fbc651ff0c7d9,0x211132861dde8518f11f6395c95a9,0xa010cb488dfb9c984573d7b654a49,85934564620,1342727572,0xbef910e8ec6ed578172,0x3e0e8ca3da0c4fd5821f2125,2431698282263,0x5346f1c1d1e2947b2500a627eac19,0x233ea5de63db8e8ed6ebd6dd5934,0xa68cfbe445a3a3b1bb14a3065e,52952090621,0x421519f52efe2f5e68b14c,20980118]
def lit136 : Array Nat := #[0x5176614b3fe19126e4d631f82b2b,0x9061ceca17382afbd8b173483debeba9f7591b5b3bc09f19fc5,0x4845d9852cff5784e904d9e5412557f726b18fc1,0x4b4c29859f835f34c5f0eff2453de03b,0x120b7030a6167fc3a2265caf55d58a2b2b,1646380590,0x3110e08a1cb7243823eb7540ba03cef9,0x3110e3080982b2b,26974299096257,0x65fe5a61422f7290a89d92bab1df9,0x246053dfc45e12d5e7e75c91d8531,0x241698530b3f781af6a42a2937cd317967e1dfaa9ef833988cfbe57b,0x1225fe5abf3c0c29859fbdfc450108544ead,0x1204794869409e9f75e1af3c4c72b7,0x188870450e555fe8dadc86dc669501ff26535df125,0x6221c1140455fe8dadca88c9d4a80ff9,0xaeec46a583d2ac8c3d6c77255d,0x48c0450ab46d5e4ea5787a4bc331,0x9590cc2972f6,105368355844,0xc4438225333ebe0c6bd8eeadb5f3c4ecc6de6,0xc4438c20b2be5,0x5176d2e1fbd8ee89f,0x3110e0894ccfae9fb61c155feccc5a3ad,0x169304503f79f5d3f6c382afb63bd2ecccb23b9,0x3110e08a05333f79f5d3f665761623e0aaff4697666,1646380560,0x313853dfc457deabfd1c1ad,6585522369,25724696,0x5cc0c29a5959a7d0c1,0x1c335d44bd937aea89c80f9323725,0x9181853553d12eba2275606bd7618e320d7,0x482dc0c29aa9eb98975d113ab26435ebb0c719,0x482dc0c29aa9e518935e1d1904eac5d,0x21a54d3eb5756f7092fcba7d1f4e1b749,0x1cdbd25f995f5ea23,0x90bf3c0acd9a7d6aeade55ff0e88826fbd93792fde2caba7,1646380078,0x4a403bc22da917e1,0x25a6173d3df7aba7,0x969856c9edde5175116dd087553de91719c9bd,0x2416e0615b27b73f3d6d4f294d45d445b7421d54f7a47d22e1af19,0x7030a3dbac8cbdef5cc4a2bab6e9aa9ff48babef6bd,0x482dc0c2b64f6eb233f397beb6a794624d445b74215d,0xe051f9eb4a5e45756dd084c464ebd,0x48730d93dbaf0ea5d5a41ca5458e626862746c8bc4663bb1d9c89c8f69ef,0x90d2e60614d241ca5e5145751110c464e,0x6b520f728aeada2003d0ce19fbd,0x121cc0a6b3520e52f28a2bab688533,0x123030a3f3d6a41deb9639a2bab6884262afbd9f3e26fbd,0x2416b981853490729794624d4444,0x2422ef030a6aa414675dce626c7,0x121cc1a896d0f5803c95e733,0x334fa94896d9d007867c6726f523e737,25724688,0x244bfdcc1a9d5033eda91f19c929bd89,0x4897fb8bf3c1a9d5033eda91f19c9a9bd,0x244bfdc5f9e0614d2fbde,401948,26342814022,6585703808,79619661088133,0x2434f6f2e2962c44e]
def lit137 : Array Nat := #[0x18889dd94ef2dff9,25724438,0x1217fe62f27eca814ab5d514ef624f2c5812df0eee7,0x90d3db52f30f7f9d2ae81006812ad,0x1ed957bf94318be943579b02761,105367396358,421469585581,26973113945337,0x2d3daf7f9d2ae00c66d824cc8e36361,1646365568,25724462,6585450669,25724416,0x121e29160ee9413ccae58b,102897837,0x169ed9d027806c40ec27,102897913,0x90d3a2f7f9dc9a51d5a4c333077,0x90d3dba2f7f9d2884470a57978ead261,401944,25723142,0x86b4f6bc62f2bf516e243e8277300,25725828,1646452742,25725824,401966,0x91daf1edcf367e75239483b7545117121800,589249842646759,0xf6a91dd5b74bd,0x2476f2bc7b73cd9f9d48e520edd51445b44,0x121e68a45c8faf04f,0x3da7b745113ddbafc0,0x121176c0f21bbd0312a472947e8a636ce9f5f0bd,6280,0x20aa2436201865ff9,0x2c00835ea424089b988cc7e57f22f893e1ceb9b,0x2c4a8cec12044dc6b08be717,0x1898b579876a9487a0facc8afc12022fc6,0x18944858507d4e00cf9,0x100126f275e3849f7,0x7d40467824d7433ef27503af1c2,0x18ae62d5e61daa521e83eb322bf04808bf,0x2c7a848cb2904bb117,0x65504542401bc59914a009750168c7,0xa91970200974f4fc6b9b,0x80a9522b3196c3d600f7d,0x202a2c822b4223f4059ecc57b2ebc2812ccb6ee7,0xf003baa2c822a9b4205162412ea02eae8f66f1,0x1e00775459045632e9b42051625004baf87e8f66,0x3b0a84801068d0d6a3f7d,0xf17312a03baa2c5283ea2b1974d09a1006f28b12802255d,0x40584445f801a8b1280c53e7e331ed458b,0x4054a915f8e319a14cb6faee7,0x101c94a94057e09380a0c66aa1433665b7d,0x302c00e4a2b0881c00d458940118a7ce6,0xca8afc12078940639a8c7,0x58534246f0baeca04f,0x78ba0589501cb754486c561103a8401a8b12802,0x16254654d82401ac80e2efac6f,0x82b0b0800d25890f9ce2ec6b1d,0x20ac2c2003496243e738bccee77d,0x1056161001a4b121f39c5c01e7258b,0x10581616609888200d2243e738bccee7,0x82dd02c2cc13110401a4a121f39c5e6]
def lit138 : Array Nat := #[0x8cec2a1205894085381fbe87fd74e8c7,0x80bdb323c07d85bae9d51e9ef,0x101a915fd81f8d7df440e1f3,0x82dcc2cc8f110006928490b669f7d,0xb12a72b19582401a4b0e2e80f,0xc57304362b304d91e220022ec6,0x82dcc58b094a0fa84806243eb,0x8cec12018940fa8c7,0x1b15232e018ab0047af87e90debac6f,0xf0b07b1536998cb8062ac013e9ebe1eae8cbe86f5d,0xf0b07b17951629998cb9daa018aa94013e9ebe1eae8cbeee7,0x1e2e60072583d8bca8b14a0ccc65c24e00c1b5a50a1eb8027d,0x203909ea0189408c7,0x1583ed320187b57465f0802e9eb5d,0x78b9801cb7560f62f2a2cc13426632e9a127006250b01ebe1c2,0x8ca9b0480655d167d0a7fafac6f,0xe40190b5197fc7c,0x4072583a8f6cc8ff5998cb8480642d5d197cb3e853fd7d,0x18ae62d56609b23c4400,0xcc84e06409048c7,0x15191f21738ceac4823daa55ec6f,0xe289217c0c863d16255194ce7c66,0x1c5505b782aac9ca1bf346de407fd,0x1e314072dd399bcc3b323c429f8ec0c863f54589047b530ffc,0x1e18c501cb74e66f33cd876647885283f1dab8190c7ea8b20482,0x2c00edeb321267491d8c34f117,0x8ca9b19d589214ff655ec6f,0x714072399ac2606431faa2c490a703ffdabc,105708619140,103225501,0x2c4afafc12b22a301e25005117,5911533479947383,0x1e141124a35650d554d18092c4a0d87627a7a0a6,0x785044928d59435655536446024b128361d89e9e82,0x5895399a4946a9bb551a42e7ec3bd2717,0x3708520bd1a3012403af1f,0x1e141124aa9355a3b286acaaa6c88c04962506c3bd04cf7,0x2a08720403ac6f,0x1e0648541124a78d5943565563536446024b128361de82679ccba19f,0x3c0c90bca822494f1ab286acaac6a6c8c97c6024b128361de82679cc9ef,0x78a55044928d59435655536446024b128361de8289,0xf03242f2a089253c6aca1ab2ab1a9b2325f18092c4a0d877a099e69ef,0x1e2946485e541104928d568e1ab2ab1a9b2325f1809128361de82,0xf17312b4a039109ccde4440a180912836,0x2926b1a049024dd9eeba3992a619f,0x6d5e541124a78d435548f71b5488c048940937e908759ef12b9b,0x3c6edabca82249552f1ab286acaa91ee3536a91180912832526fd21743acf7,0x2f2214f243d548f71b22300964a4dfa42437b3cd91eb9b,0x1e376d5e541124a5f9d4bc6a90f650d595523dc6a6c88c04894192937e90ba1d,0x91eea03a575e1b37d,0x10d5515a80e925714f98f9cc5dee23f,0x7895cb76d5e5410a295f9d4bc90f59551523dc6a6c88c049e5894192937e90ba,0x1e2e95cb76d5e5410a29415f9d4bc90f59551523dc6a6c88c049e25064a4dfa42,0x62b98b5110286,0x315ca28272bbb3a3534cf9,0x1cac5e5410a78c571a6010a5d71d,0x1c8c5751800dae17c7a,0x1a80cd049cc3c88657b,0x754366566a300855e1fe844a57f,0x2f5462400e0c126cef51f95efc,0x2f2eecc57ab518900383049b3bd47e57b,0x1cb54366566a300855e1fe95fc2,0x1632b1399bc8852fcde315a6ef563534c480,0x54a95dd9c1168e61f3173f5b3be33eb9b]
def lit139 : Array Nat := #[0x78b15104928d4e650d917c85cc4b0e1902d8766,0xf190cd8a822051ccab322f90bc97cc4b0e193c0b6,0xf042a20926abbb39943645f217306e6961204cef987a54e6,0xf003910d89ccc440a3994c4b0e1902,0x2a249a992173c7ce853499ae6e6,0x4a33a2e7eca3f,0x72195124a3533864ebc2e78f9d0a6f977d3910f6,25807768,0x82b4b0c01c21485916cc62f,0x1e1a818403844280b20d59f86de3aba3f1,0x169e0106cca551457143662bdbd7d0168e3,0xb4b0c01c5214aa292d29eaeedf3f9a62f,0x5a58600e10a42c9776f9fcd,0x1056a058600e9044280b22d,0x4e08f6457763accb,0x786a058600e110a02c8043541d,0x786a058600e110a2c0b201a10d994,0x1e1a816180384428b02c80684366,0x786a058600e110a2c0b201a10d,0x3c5d02940b007214581642b1974d093d01fa8574fbb0abe7526,0x5840410857c09311ad7d4061eb431804c47e63f,0x82dd02d40b304c600e9044280b2,0x82b902d0edd6180390a02d26f940d,0x2d308086863e12fde28a62f,0x81a12a1de8454336127accb,0xada12a1dfe4f98ae2a6866d0de7a72c6b65,0x16969600e9044280b42d98950eff29729f3f145,0xa484d42a78a19d266ccb,35085824771,0x82b406863e12a19cf16722a9262f,0x82b8d29dc0a0a743198954475a19cf1693383b9cb35ea15,0x20ae40b43b758600e910a02d0b66f94,0x3cae40b43b758600e4280b499256a330d,0x2d2d3c30081d9f4f1c4950ef42ccb,0x2d2c01c214e863e3892a1dfe495a7cce4f6a45,0x5c58600e40ecf428eb39433866c8fe1af,0x5c58600e40ece62e2ac7d5a14759ca19c47eb9b,0x415cba05a58600e910a022d9be,0x82b4a7700e1100b49a6558e59f313a86d4,0xb4ec8c767f0c4eccb,0x5a5a53b80750767311b7b8929ddcc4e37f4759cd43ac6f,0xb8d2c300721405a7836f713bba86d2568eb1d,0x10572e816961803a442808b66,0x16969e180402d14a6e342ccb,0xb8d2c01c85016857f395163598bfc,97058664989539,0x20ae34b007488501685a57f0cd967fe39f14,0x169600e10a743171f8e4f6af0950ee92b45,0x82b8d2c3007488501685a57f0cd967fe,0x2d3b231d9cc4eccb,0x20ae34b00721405a15fcb3e62739f14,0x5c696180390a02d0afee2777f1256c6f,0x20ae34b0c01c85016857f2cfb89ddfc,0x415cba05a58600e910a022d,0xb4b4b0c01c85816813f188dc4953e6ccb,0x5602c0b4c53df9c4953e672c6b99465,0x81442b8d532819f,0x10571a53b81414a0e88f331b9254759cb35ea9944059e2c47e86764bc1dc33659b,0x20ae34b007505283605a009efde389cb35ea994,0x82b8d2c01d414a0d8168027bf78e272cd7aa6,0x415cb9a58600e910a02d007e,0x415cba05a58600e910a02,0xc00583e7b9f2958de5a19f,0x300025885bf31721afaf1d8df1372d]
def lit140 : Array Nat := #[0xb806853328dcc6fa159,0x81a08a8ed72f1db540e0a82857,0x81a08cca3b5cbc7637b6d0a81c17241,0x10341199476b98df43273,0x159c8220101b4c0a5939090ff5,9122859624213615,0x150c516200e434295bf9ca43f3,0x80368239a46c902e4b1b,0x564500d74c08da44e444904172c989,0x1015734441c96ce40781,0x564500e19570236487c8dc72c1b4904172,0x1800d01de22a39a46d7240a9a857,0x5680038d7059391b1caee31588cd74814b2fe35ab1b,0x14500e55358dc0a236b84e54814961ce857,0xad500c0e201c6b86d71ca1cfb57cf92cb0b7a1,0x514d74235c77f691b897b7253655dce437,0x2b22b8806ba11ae3bfb48dc212f8f6e4a6c2de57c75,0x15915c403920e6b814406ec72b91b8e440525f1edc96589,0x15aa0181c4038d70dae39439a0fc967fb61cebe7c965a1,0x15aa8355c4035d36edc95dfcaf90b74d,0x152c567115c6200e5d40655c08,0x18dd302e7af1d8de9281ee,0x1618271589078dd302a8f5,0x8042f124efe29ef,0x1600403954d63702a8112e5b9bb6,0x58016098072a9ac6e05500a7221caf2,0x16006200e55358dc28112e5bb6,0x58a5018803954d6370a0e44395965ee,19432608098,0xb00260041ab477d3465c6d7307b0a,0xb860043487d8b307b3d5e,0xb0e00b04cc00819a43e983d8f0ff5,0x4c0261dfc65ce5e,0x58700402066be593e2d90af0f3911259,0xd8b0b3802c1330020668e42c,0xb860087d8aa227912bc7,0x90d8b0b3803074b04cc00819a390,0x6c563000d1984fae437f5,0x130088bd09c89e167ca,81506265733482081,0x911bf23fd79f2b7,0x242c38030304cc00948190983b48fff5,0x130023e1b5a3fd210a,0x2c380201037cb27c5983b454b4079ca4242bc3ec,0x24362c2ce00c1d2c1330020641a,0xb0030180106b1bf0dafd4a,0x13002098e6b1a87c3bf2966daf1e1539ebff,0x5c300210f877f8abc711e,0xb804ca252c6fa1503af9f459,0x3518011f4ca236bcd4e788964ad9fc,0x161ca804c008358d43e295e3b1be8540e9cf10e,0x90b0e5403018010321f243f0f5,0x2c00980106bf0dad210a,0xace5403038980106b1a81ca42335d9507c,0x5859ca80607130020d6350c0e4466ba1cced1,0xb0b39500c0e260040c86072221cce,79595962630662,6840683503,317861973217872,0x1b118029fa4b0ac7d7f5,19432212549,0x201cb884cd3cfac6f,0xea80168b8122abb61d934f0dfe04159,0x563d7d82d587e867]
def lit141 : Array Nat := #[0x7540d159c2d09153d69e7d8104ed7f293395,0x2a0c00422ce205a122aba7b61c564d3c1ef1bfbeb1ae0a1,0x75400b45c09985576c3b269e791bf8ebe059,0xea81a2b385a1330ad8534f3ec0933f995,0x11800939e790f7825d7ce0a59f41,0x100e4266b384f7fe9dcc75e76f,0xa8300108b3881684cc2abb61c564d3cf237f1d79dae0,0x4070245477e764ba38fba4dd2a6bdb59,0x15060028911859c40b4266155d8ac38ae3269e79,0xa830014488c2ce20b7f2d095d8ac38ae3269e,0x32f71800a25831710091588ec9a4b05f6059,0x42454ee676f7595,0xcbdc600808460c5c422b0e2b8c9a49e60,0x1506008084616422b0ee3269279,0x541802021185905d8ac3b8c9a,0x801330a9d93de2cb2869c24e93341,0x1a80084702661538ac8a5ef2059,0x1a802024046005b5843b6a99e27e46775,0x460080903b079e60054195,0x11802024174f4ecb079e600541,0x4600809011801610f2adaa6775,0x8112b7ff01610f6adbcb02bd7,0x460080902b4117bc04fc00b08795,0xd4005b4c7aa2508ddfb0421c7677a5575,0x8c0041bb04cc7aa27142373dfa1f704fc10871d9d69,0x11802021035c4174f4e2b2c1ef1e7f60,0xea801330aa45def19434e127e595,0x8c0042381330a9ea45ce2b2297bc59,0x460080902b4114db9ef016095,0x11802021034c5c4174f4e2b2c1ef2079,0x460080840d317105d3d38ae32c1ef20,0x350016d345a616b5b3b087cd7175,0x46002d82661588ad30b9eb5ad9d95,0x1004d3a0fba6fc8fe42fc5,0x754098aadfda9,0xa830010863315a15ffcad1d2d3f4aaeaca1ef,0x8026923d2a90bc8fe9bf317c7de10e623,0x541800a244590d8b662b8d322bf88dd237b83e56cc8e969fa5575,0x460021362b2f080ec831de956071540e487,0xa830014488b06a1b1684cd11dc6457f11ba45e203b20e6674761ce5a769,0x34a86c5b9197ef4b4edaef7,0x1506008084a5583505d88ee32c1e,0x5418020211c40f4e2b211b9283f7a75,0x40710294b07a81cd,0x15060080847103d38ac8a445283f7a,0x5418020210c5c40f4e2b229114a0,0x5418020211671038ae322bf88dc9320fa75,0x2a002388049da6452920f503723f3,0xa830040422ce2111dc645257f114ba,0x15060080846295641762b0ee32,0xa950016c1330ad85704a57f69e,0x8c0101088585704bf165c152e1ea0,0x6a2021262beeda9,466396963335617,0x8c01010882f0e2b0ae095a4b87a,0x6a287734c8f6a04f,0x2a0c01010882f0e2b0ae095a,0x460020dd8b42663d5138ae0947446e7a0699d65a9,0x8c010106ec5a1330a9ea89c5704bf165c7446e7a0699d75,0x11802020dd8b4266153d5188e2b825051d117a069,0x23004041bb1684cc2a7aa311c5704a0a3a69f117a0,0x2009a26ddd26ff148ff267,0x1a800845b62dd13646ebd4fff4aaa3f317a6fcc4647f,0x3500108b6c5ba26c8dc65fbd4f7a7ffa557551f98bd37e623]
def lit142 : Array Nat := #[0x118008498ae076ead65a9,0x1a800845b62dd0753646e32fdea7bd3ffd2abab2a8fcc46b1b,0x2300108b6c5b315c690e71d114d91b8cbf7a9ef641a7ffa5575,0x121180084d8b62289476e5d1f93a80fe956071547eb2b,0x121180084583762d099a2e0961ce3a229b22f320d3ff3a80f69,0x1ab62d2894b3e3b7b6adb9aef7,0x1211802021160d422e095e,0x8c01010881ed8715c12fc5970511b92e5ea0,0x1a880842b4f87536e4bacd,0x121180202116422e09704ba,0x81369736919d3aeb67,19898585678882,0x121a800a24460c426633e693de59ff385e9a89c74a,0x90d4010108c1884cc2a67cd27bcb3fe7100f,0x100889153097e69e6d66db3cca,0x1022557e6336cc8e0b6abd7,0x541802027103095a7bc6d,0x486400861069e,0xa9200404c18af0ccf9a48a,0x480980915f92e1e9e1e0a79879cce0,0xa9aa409dab2b,0x2a0c010108c18b812bc31533e69285eb859,0x150600808460c5c40c69285eb8,0x3200408e20624617,19898585678874,0xd4004819f439ca534a99,0x6a00809033e29114d7b4f0a,0xd4004e4c614f89bf1d59,0x80405319e18bd979416760,0x6a002307676d6e,0x200862eae15966416b4b9e6c3,0x4600808459c40c297bc856569,0x8c010108b06a0ba3bf30a44535e,0x5418020211033e29114d48a,0x100809033ec12e565ea0,0x808189320c13eba3,0x1506008084710321ce529a942f4c8359,0x15354020440c4ba64198bee,0x5418020211c40f4cfb04997a,0x3500444aafcc66daf3c706647b505,310915401232,0x152a0021184cd9257967ca987969cd46b7f,0x4600210cddf2695fb08d7a6b7b,0xa9200118b099b3ba4aff264a,0x2a0012c1a64c98bd9aebd7,0x15240025834cf07e73262fa95bda7ee6,0x2a48004c2c1ac266cee92bfc79,0x486400260358775e,0x54a800846133649505e4a987adfe0,0xa920013062c266c868f8505e4a,0x15000960d31266b8fce6615746bd7,0x549000960d613034730fce66153f662f,0x1524002583584cd90d1a5330aba3,0x2a48004c2c1ac266c868d24179,4858053144,79465493336656,0x1524002318764c47465cfdd9978a,0x4029fa4b6d4abee6,0x152400a7e12498c2b2afd3df0ab1b,0xa920053f0924c615b677665e,0x350053f084493304c47463bb4b8504a,0x8c00492c2ee73187fcc82f9f,0x400961dda529f49b92ae0,75907080]
def lit143 : Array Nat := #[7617589447852830,35292476015857,0x541e8a4a8e3311f0b4bab,0xa83c071306b64b2b7957cc1c67c7c,0x6c460284560c2547186988e56f2af23596f0cc1d45a,0x64180a0c51583034a,0x64180a0c515831c0d,0x80b0908a18c488bc99da,19432214872,0x102829f8098f0cf8b7f,0x6c40a1029f80a498f0cd0ac9fc,0x152402801e94931e19,0x152402801e94931e,0x230141880b8a3ccc1d18eac67c4a,75553239485,0x32009200f593c29f6fc,0xa83c0a160171491d58ce29f6c876b7f,0x152402801e971479a4983ab19,0x2a4805003d2e28f34931a,0x20173d254622e3af,0x3623005cf49c140ebff,0x3623005cf492ebe1e2a07,303628357,0x80b0476fc11905433b6a2bd846fa7e9,0x205076fc10d016d9a7b08d4e7ba78b,0x1900a160ac6b046436a405b4a,0x64180a160a2b1ac1190da901,0x1180a02bd19a9989bfc1424fad,0x35014057b82324df127c126b,0x1524028098a58ac69e,0x40635b35db51d640781a1,0x19060285828ac69201,0xa830141ce88911cd238d8d62a320a5709177da1,0x4088e6854150f61324f59,0x4603462d1a48bc59f3649f7302bcf2969,0x4055ff4af5d0ef0252cdbb5,0x1180a0288e6937690a8c82a45c75efa7e9,0x103ed112239219057d59,0x150781f08768d34c93d6ce8635139491ee4ce65b8ef86cf2,0x683b78c9dcdf4eee7,0x1392b96951394a1bd757267,0x54180a0212c39376970aafc64a7df9b96951394a3ce06b50debab,0x1506028084b0e69255f8c94fbf372d28639d927c0c9df2,0x2a0c05010961c9bb4b8557e3253efcdcb4a89ca51e7035abab,0x2a0c05010915873492afc64a3b9bea8eefcc1dda50c646b,0x15060280848ac39a485464a3b9af9d4777e60effad2863,0xa95014688c82f112f,0xa83c0fb4448ac39215190559,0x11800ae579f039265b1d,0x15240280988ac39a4865f4a,0x54900a02622b0e692197d,0x6a0a9525bf997ea78025ae0c49e017,0x1524028098a58ac39a19,0x1524028098a58ac39a,0x192a0280a97078a,0x32540501528ede2c1e,0x192aa02122382444ae874c46b1b,0x35056689a9005cccf72437c9,0x64aa808488ec122ba00b803c7654eb1b,0x64a80a02122b0ed3048ae802e00f1db9,0x3255404244760915d005c01e3ab1b,0x64d5a80a0212962b0ed3048ae9dce72b,9626638042927,9038949113690025]
def lit144 : Array Nat := #[0x26581a52418bc1372744368541,0x2b603e74dc989d3648bc1dd453768eb5d,0x1b1628316f0ae4c4b472b1b7f88e1d4a70ef,0x13145834a090f1862dec165a436,0x1b58943c5e7a99c01f03f41,0xa8b14f0ac4b442f5e7805e1dfe236f,0xa8b5a941e30c5bd82cb487942233,0x188c5834a090f1862dec10,671671722379,401700576051240,0x13ffa41235bea56f33818e8a1f39f9,0x2a2c5241220d6cd54657f2b7994f9dc8fdf67031,0xa8b149048835b35694657f2b7994f9dcd68fdf670,0x562d484ea57f329f35019c98ed167,0x1b16284513618fdd0c67287f,0x5458b5213a95fcca7cd4067316731,21493495105424,0x434edf3272b7d3bebdf0eee7,0x2a2c1a524132a200d4c46b3199,0x84f080d2ee8863397aeac4eefd7933c7de4de263,0x4c5160d28278654402631,0x4c5160d282786544026,0x15882d1257e8eb627ec91f,0xa8b105086aa32bf4759cacd86c4f31,5247435328,0x13120f62c1a524121e310d5650,0x2dbeb62c1a414904f0889a2679344131da8,0x6c58352116665d698,0xad6a12226adfded143f320aeecd1cbe1ff2a7,5325746878038010,0x15ad4a7e970ace8bbb3472f87fc99e3ee91f,0x2daa2c1a414fca09e11166631,0x2b0488b313a336cc8e3831fb9cbc86e6c3,0x2a2c570898aba7abf0d8f10f,0x2daa2c1a504f088b38a7ab66df89b38eb8e0c7ee8e7,81991177,0x98a2c1a5083a33500c50,0x15078e8c0d26d985,0x943a300c6b765368,0x2b14fc6d90577c,0x13160d3cd94300635b2bb21fb5d5bebdf4e91f,0x1b1670a196fe83b34fae0e8,0x17065bf87ed7072a7,0x188c5834a1801e018cc83bad41,0x623160d28610031,378458364520528,0x15160d2274b460286685,0xb6a8b393a79b286a1c525,0x623160d286100,0xd8b5a943175de8951,0xad6a3490ff91,0xd8b0690524308b32b347,5958488521873,320278,0x3fb948e302f3e00838b000867f6,0x7f54e0491952329015c605e6ef0041,0x1fd5381021d708c85635c45b7743de940ea150b9329a4c3f31,0x7811e1d216ff90a8292b23e9404252f72c29497e8,0x7f54e040a45e1d95708c328d0567992b8c3de940,0x5b54e329205e6ea5f19507176,0x220594953ce2aad0819e8,0x16d53810262548c9c605e6ea5c941,0xa9c0810eb84642ae22dbba1ef4b03fe90ed329a519f31,0x441dcba456a693965ed498de35f49]
def lit145 : Array Nat := #[0x11021d232e9157969396561ed4a8,0xf020e919748ad5734a2c3de947ce72cbda65349a49,0x7f5b54e04098911efbc3b2ae159c8c328d0511,0x315822afca0100141,0xc4a702043bf786475c23028050ff4f9b,0xc4a702043bf786475c230280a10,0x8814891aba38a76f,0x62538102911dfbc323b2ae1184694026ce8,0x62f5102c13722b448f508541,0x3faa7024ebce609a5ba728092f50ff48634a9b3bfc458b3fc373cd31,4793069574201673,0xc4a702053a3bf7865c230280690,0x317ad9c0810c91aa900d4cb2b,0x1507f122329b246e8437415df36,0xc4a702053b223bf786655c230280,9376637367625,0x88976acae1ef6a35f,0x18ac106704dc854ad1281fb2a10a86b41,0xe09baaa2b2b,0x2a0833826c695a306d96843b7c31,0x113290550edf2876,0x6c10223028e50533b36d9e76a35f,0xe0abfd164baf34ff9,0xafcec10219230c8a59654146859b6cf3b5,0xc4a0810c8e9184694c1b5965a10,0x39411d265c5554dfec9b3,0x6c124218d2a6fb6591c3bc6be47f,0x1b04908634a4a6c5fb6591c3be9536e35f,0x62b0408653729157f04721aa34a4a07ecb32ac0b2b,0x8ca6c91ba50bbe26df6,0xafcc419c8ad1048f6ceb,0x1894102606476548c208e431a5306d65968,0x4420e5ae93768e7,0xd820590a949289cce56e8e3,0x6c1021d232152923969051f36,0x625040864748c0a5965690,0x22049350197fc4df9b5f6,81986057,0x647994b8bbc1407a8,0x7f541e20ce323ca2ca5d87a19177e42aebf050335e,5501991694632512,85968620228633,0x8d23cca5c0cd057a8,0x8ce3828bd66829e8a815cbcf227a991,0x4ffe20c22b7f61eac500f96682bd72d1e8eff0,742232225991835,88031867114097822,0x12562461b1403d6b1bf0,0x118871a587e4874b794fbebc7,0x4e30211210032,0x2348e06dc85e6a94bb08092f7a8,0x166380a81d79e525d7,0x598e007bcbb603f281d79e01b,0x9c60ce548009b3bd2ed80fceabff,0x9c60c4ae10d48215c05d578e26b,0x138c1895c21a9040380a1779abd,0x166380ea9f3ad01,0x16d504198454184079186c9b,0x2174000c19e0a92d,0x5c7051584099152ebc0de10e86b,0x119c45b7760f403c7cf414540afab9a5e791,0x24c73fff020c22c0b6eec161eac500e04cbc7deb968f4170,0x1263b31f810450617921d5a7cc3e6ccb,0x2718308b120b6dc0dbbcdd835216204cbc7de]
def lit146 : Array Nat := #[21492155057152,0x270810c4a474b0d8a01ce597b6b68,0x931d98fc08312b88309f6d996ee7,0x138c0894842c4e554a6b4fb6ccb,0x8833891774720ad1f6d9ae8e7,0x111c5a706a4975eba71583e013c0dc40e35f,0x138c1163a5a70516a31da8d8e4aa94a48e35d7ae9f0,0x62263f020c4ae5481cb35d7cff3aa07d39e583,335814922768,6232691416866657,0x210c43551000baf,0x84310d5a25ac6f80b3e025303,0x1086624219b44b58df0000abc7,4952825522397141,0x84331210d5350c6f800,0x4408621c21799a8,0x2718310e54d26ed3677a92f797fe8e7,0x4e30621cabe013677af2f1e95d579e8e37d,0xf010cc1f4e0516a01eef72bc731fc01eb2d,0x4601d43d6be701,0x138c088814599a02606bff,0xa26d98e355f017a1ef3f1976c0578ea072d,0x4e3062521c21a86d7f3405ea01d27d,0x2718e303e347b73629408e7,0x498fc0c4ac4090d405ed898fc3d6be701,0x9c60422401303,0x271830890e10d530dafe680057d,0x2daa7010c4ac1f4e048516a0016035bd31f87adeeebff,85968620224701,0x5b54198817116a99a026414d5186c9b,0xa83088b6ee69c19803d051d351ada4021ef,0x1fd53811c48920485e6ef260016472,0x1816901281fc21c4ee1fb,0x271830890c49022db79b9a706a99a02641474d5201,0xa83c225456800580d47561ef,0xa83c6256086e68f4160487568e7,0x9c604224001ff,335814922752,0x138c1895c21aa6f9a39c949,0x5b54102a954a551f0275cc0ebff,0x2907189583e9b4d4521eb3b1d8a400b,0x3136a8204312b07d32169ab24760bd,0x5b54102a9a5529547c0bff,9702995386960103,0x139408958e969c1abc9b2554d60497ce1ef,0x9ffc66998a5219,0x14838453f189583e9b4d530094c08c3497ce1ebb175,5247108168,0x31331c646ff4cedcb53,0x2a0833aa5ab4a557418465c82f3,0x541062a1ce95efe7589bdc96ae54a557418,0x4e306e92a1ce95efe7589ba5aac47ca950,81986065,0x138c08842800ca604b,0x4e302210a12548602f75,0x9c20c516a4c48abfd1c428cd494a980bee,0x462a4a336b405e9fb01,0x4e302210a007d,0xc5604315a010219fa01,0x293004059f933a9cdd51ff2b7,0x15040862926347100202cfa19d9afe28c99d196a7375,0x3ea10dcac49a010167d0cf432b7,0x6c198d1c40fbe57b2cffc953f3a3bbd0991df6e92f,343874547646510]
def lit147 : Array Nat := #[5373039806976,0x6c106292624728554a9a48d7f76e,0x9c604442d072aa95349,0x3615ca4067d22e6aa204b,0x150408a428892982e31,0x6c18a6243d5aadc737,0x1198461b35ce76b6375,0x1b042a24a61ce9d7f1,0xc4a0810c51081eae889552982e,0x4e112851581fa6ff7502e04b,0x2718126a10a2ab303f29817537fbb00f,83953746984,0x9c216994ea501e04b,0x270c516f2a4e007bb2d9ea63eef7df2583,0x118a2de54803da98fbfdf35a82301,0x9c20c516f2a4e007a93b2d9ce37528b1f77bef9,0x9c6044007afbb2d9e56e71b,0x2718110800fb3a04b,0x9c3145a9007aa63a9f9d901,0x2574bcbf93b78eade,0x541e10c9687dbad5e5d4bdfd02e777,0x462ba5e5a2fcbc76f,88031884156066742,0x9c60442003edc2f7,0x271811080093429539d,0x1897e7608314e007a92bcfa9fbc5e01,0x4e30221a0127aa1647d4fc71b,0x4e30221001f6e,0x138c0883999ea4966eb54068ab2b,21492159217789,0x18ac18a603fe01aaf0eee916e543e2f7,0x4e18a2d498010ee7aa28af54ecbcb5d,0x62b0218ad0080d7a01,0x138c0984003d83c515d7bd5200f651d5a7cf6,5373039804462,0xc560810c52dfd002001,0x18bd4229255fc29ec0b2b,83953746944,0x310cc335d56e5d,0x3608314e4494f8ad9c04e9d7,21492159225710,0x13bd422922214e524b97bab2b,335814987901,0xc560810c524c34cd789552982e,0x3118204526c8e20d14c1ba5cb41,0x3118204526c8e20d14c09bfddd1,1311777296,0x4e3027124b07f78b4f2d9c0,5247109245,0x621b5589ae5d,0x4e50218a624d2680d7440f1,0x952686b401b21ff01,0x27312686ba206c87fcede3abb9,0x13940862889a035a00,0xd854d0e78929f1,0x14983e9cc7dfd115299ddd85,1311777320,0x62f50862922206809d417d3bc3f6,0x188c0862889a06805d,1311777280,0x18bd422927268137fbba25cb85,0x31282043149307d391c48bcd03592b23d1,20496520,335815260889]
def lit148 : Array Nat := #[1080263170,1080263048,0x28a35b44adecc47f5c5,0x446e5921ee6804f192c949,0x58b8e2967241b752257acbc2917c7dd4,0xa28d6d12c909c5836,0x2bf3a0a5864963e96749bc21c01e953,0x15f9d052d72324b1f4b3a4dcb610e00f,0x11160e28f56487b9a013e4192fd,0x6e396773a53ab7b,16879110,16879112,0x78e53d199b8524353f7b7ac0c23e92d7d,0x22371dc729eac90f99ce1d1dce87f69249,0xd0b4c02f70e8c292bfd65eab22f8fbcbfc36e43349ba4ffc,0xdcb70b0a4b1f49ba59e10e953,0x1b96e1d185258f96a4dd2cf087,263736,0x445828418a677a0d,0x65ee427148096a42833344853aaa7730961fbec99e445b640701,0x65ee427148096a42eed4199a3624a429d553959dcc2587efa857933bcbe4664eb7f,5219515668251479,0x11160e29010621254c2963624a429d,0x2c1c521a58310a4c731a5ac3ffd,0x486d484553d587eaa57f01,0x2c5c71486820c42eed1543929f5,4530058271282233,17695540122196,0x12538a42c1a08d09e,0xdc50834132aac259f099d,0xb0a85cc4250eeccb,0x90896a422e4aac2a173109f501,0x92dc71486820d6a424a2c1846c4c37c2,586601992859,70782160488761,276492814409,0x32f72138a404b521f554293384a8332331dce2587ec24079d01,0xb2fce29b563e1499f29a64f1a52653c9,0x2cbf38a43658fbe8526794b9cac2466466993c6c494c37fe,17695540122681,69123203604,0x4844953da90ab91884b0e0a17f501,0xa43f20998fc77d86261bebaccb,1080050056,0x88ddb24a4caf3,0x2224b71c520a220d287494,0x494a51b06482e9,0x3714341944dd78e73f,16875782,0x160e290d2c30b8ec6f837f,0x58592138a434b0830ba44c770637c,0x2c5c714869b5884f688,0x6ed9252699fd,0x22371c86d55892930482f0f01,0x12639c86d54aa483f2f9d6ce733,0x11125b8e436aac692502,0x2c5c721cbb589288ab01fd,0x88931ce436b12199837a1d,0x88b0721b25dec4940d01,0x2b272133b9c7764ab8d,0x88b0721b54977b1a494,0x92a0d2eede91f42,0x12541777374c8ccb,0x1112539051b1a4a001fd]
def lit149 : Array Nat := #[0x88dc721b5894190e969ddc29d,0x3735065d18e0c9137f5,0x11125b8e41476b1a4a001,0x4e2903d83e3d5c65c2fd,0x3a32af0f5e7815d40e00bd9,0x747e0940e76f,0xac931f44e41a4be410979ebff,0xcafc8332bc79001ebbb,0x159263e89c86d54aa507cf0f0ba5e7a7ad7cf137,0xac931f4582671486d534941f1eac2,0x138a40f60f8f57197fd,0x159263e89c86d54aa507cf0f0de979e9ebd9,263684,0x27ff38a416988194f0542a11d954fda6eec,0xac2aab152d5213,0x6828b1eb0ca782a10ea9cfb5969626a,0x342d30c1af158a09f4b0b213,0x2c5052c3413c36f0b26f298d0d,0x250c8de454b2b3,0x10181940876553d6a73ed65,0x406055550ffdb1484ea,4530127040020973,283132936167873,0x9458f6d5bc1555c5c8299fb369626a,0x341c5163db569835fe62e5339a9cb65918986fb20e16c,0x341c536ad3798b94ce6b2c37e54f0a8ac25d3,0x58a0e28b1edab4c3798b90533f32c8c4c37e1547e8b217,4530096366843237,69124252930,0x40606550d677c13d02e80f65,276497011713,1080066452,0x1582c161611be9ec,0x1252905881a00b61dc1e,8187622433890284,0x496e290d16206802d8770,84025405,0x1a0a58681945609f906dd7470ef,0x128655fa1dd9b657fb17aecef,0x15f9d052c340cb4a2b04fc836eceb,0x128655fa1dd9b6a032bfb3bec,4320265729,1278658785993,16876038,0x27206175d5b2c8bf2ed1d,0x90d071482c4491cc2ebab2db5a1d96515,263688,0x121482505523ea1b,0x2536ac904a4c3f2f976a,0xd0536ac9050e7cb37c61547f2a7c9,0x199f2f7353a713f,0x1a0a6d592182873e59be30aa3fc9,0x162e38a416486094,0x125294564860a0e9,0x250c73f66daaffc59de977,0x24341c52090c73fa1597c97d24e04f66daafc5642ecf3f11d,16875906,263686,0x24341cb24d04827d34da153c151d,0x3420b306d23d95094adfb65e,0x6e390598369341209f4d4,0x24a868b249aabf813f727887fde,0x125592139051d1649a9941479a6d0a56d1601d,5514069767774]
def lit150 : Array Nat := #[0x496e38a41474592682,0x684145648f4b6854987adfeb46d602057e991e,0x1a0a8eb06f8b7fad1b5815fa589f07741,0xac90d0720a279b5926834b6854f05661e36b1d,0x13cdaeecf526f7b50af92eae41e9aa738fbc8be4,0x58a0e4345a64927c15bded01,0x2b24341c828f2ad31e8696a2d6e03e75e1aeaf257a6823f3,0x686d592952d5bfd6debdd30ff5e9a7ff1505364,0x56486839051e55a649a0d2d455bfd6de8f9d786f64af4d3fe91fc541,0x1616484e439577731ea2a4d6e03e7cd5e1aead7a720f8fbc8bc4663f3,0x1616486838a439569926834b515415bdf9e,0x16d51983527c1f3f43f3,0x342d324d4a86f82b7bf741ff,0xdc72033325e61f649a1fb41,0x162e38a4345926a854,0x24a868b24d409fb91ef14d41,0x5843459268b6002ba7ee47bc76,0x222c1c82c9345b000815d3f6a1b91e,0x88b0720b24d16a2d0a56e01d,6339841,0x9c824930615a7abfb3455e,4120,0x9dbe87d8f3986bba6290351d8c911dc7664,0xe51e7235acbd40b01ab878d206ba351d893dc4f1623b,0x414431409e35c0e774c449ee278b,0x4010c71409e35,0x2008618edc646419a9,0x100431e6928e368c3,0x4010c1942a4a9,0x4010c20651e692a4,0x4010c70819409e,0x57ef518e27ce61f2777519b1,0x414431c4819aeea7cca6475d919,0x10510c706e8d702ab9ceea7cca64,0x20a46b31c0b04d19b1,0x8288675814a6ad9d7cea3b69,0xad5ea8f38d0a6ae204f,0x20a46b3175e1b35b3bccc23f,0x8288638305d1f6d75f0a23735c0a537c,0x10510c7060846f8155d35d62,0x80218e0ca05d1f6d75f0a23735,0x98e7453884a30e2,0x2008638305d1444739f30,0x80671d152303117,72131502378648193,281763681166594,4299621901,0x8153cd28cf35,4402544388126,0x10510c7060846f8155d362,0x414433ac0a5357cea3b69,0x4010c70680fb70a2379d35,0x4010c73a28c7722493922,17610230072961,68789961222,0x10510c69e0948b0b939,0x100430869e0948b0,0x80614e2a45c2357,0x4010c21a7a4795d,0x4010c70869e094922,0x1b1e2fab027db39,0x200861053c5f55e0a070,0x81518434f48323bb39,0x100431c21a782524]
def lit151 : Array Nat := #[0x102a71e798a4ee4475d,0x2008638d3ca6ebc929e2,0x4010c70869e094,0x2008610d3cd28cf8a439,0x2008610d3cd28cf8a4,0xaffdf4c68a718894ff2c6b,0x4010c70869e0a2,0x80218d3cd3037271b,281763211487106,0x416a31a0d894f9,0x81519aa86fb975,72131297453070500,281763211487138,0x102c30878beadcc0c80a3,0xd0fa1b020a7,4402550179486,0x98e14e3d44c4f,15343932665,4542900206638909,0x100c7357a773bc9f4c25d,0x2bef31c29c7ab1f9,0x81518e10d747dbb1,1074843144,0x1c8c1e1c4dd74672f3ef8c822c2,16794424,0x2bf7ab04c4336eb277b1,0x101b51d30c43369f3352ab94ae86be764ee12ccb,0x6ac1310cdc99d836a3f,0x57ef5583b82618866c7fe11a94aeba86bd89ec1b,0x82886206230511ae0557295d,0x105a8c406c34542677771b1,17610179650101,0x11b5c8cb7de488ebc75d,68789764258,1074840066,16794376,0xa8a1be04eb73,262412,0x1c109313b9c09caaeccb,0x8023812d2ea9f331b1,17609529598581,0x40102e0819762,0x82a13df45b721f90b9c50d02a3b19873c83f3dd75,17609558984285,0x80738134bf2777b1,0x80718ede589f109ce4a9,0x9dbe43e714f2d290339,0x100470831dbcb13e2,8683267459,0x105a8e282e025e520636b39,0x1caa7d8f38b6cc4fb70df2cb8dac0ae3307769,0x20b558714170404a2911de4c70,0x20487c265be8a4475f39f5c77722ccb,0x10040a96e78477730f409964c6ae32ba3,68787339782,0xad5e06f721ffa9,275175840373,0x80238d54fc98fe209,0x8284e1ea84ca8fa21ebb1,0x2008138d54fc98fe2,0x20a82711ab537278b,0x80211ab521b781,17609529629353,275149359197]
def lit152 : Array Nat := #[17850563669625,0x3b487ca324682598ea131dc1,0xed21f28c91a09663a84eef11d,0x207851834aa8cd06e,0x15cfb21e36463ce2db90f95d31323412e38788e9f6d0,0x3b46bc344a30d04fb61eb55,0x1d990f1af1460dd312d230d05c701d,0x81e1460d2aa3341,1089511942,17023624,0x57eec8729c025e4ec1,0x1dbc119dc026a5d6e3d,0x1257304d095035e6a510eccb,0x50bf2172579cc1342540d863bc9cccb,0x15fbb21e35e706b73b804f8a90c739d4e43d657b,0x3b78f3851c9c24638e6e,0xede3ce14727091834e,17023622,0x5afa5be7d3a9,0x18d8efbce08aeb0a44cf0ea3c911d98eccb,0x1da363bef38508951d7584e5e9136b34f0f72f1d4,110873820841,0x762a3cec1bbf5c6200b,265994,17023502,2179156167,0xa2ce45691a80246a9,5674013297125,265992,4156,8822337849543,0x402a7b09a10abe1d0786ec1,0x4030e282d107678576e,0x201c505a06f0aeb88800b,0x100e282d10764378575c44,0x100ed923582f062017101d48b5a24f,0x4030e28253441,0x3b1870cbe1ee4176a81,0x38a60590ac4242fd2,0x1c50aec9e040e46f,0x100c1d282cb4aa2c1c9873f046b,0x4030e282cb4b878f5447ac1bc1,326604923509,0x100c38a0b2d2e428,72272591698337390,0x200c8abed50ef11652,0x2018715a2aa1543bc4,0x100ea9141754fc624b,0x2018714129a2ac27d0,0x8043e88d882f0667e5,0x1393148181bb288c95fa578eb67,0x2adf304582f620ab63,0x4020e2825345565,72200041596793941,0x8061c9a1642b12020efd2,0x37260c85948c424cf145482b,0x4030e282cb471890128,0x100c38a0b2d1c62404,72106669473635878,0x4030e282cb471890,0x270423731ea3cf1dfc35496687785,282031412487476,0x8060ca0fb0ef6d,0x4030e29750a834481]
def lit153 : Array Nat := #[0x80428fd3425320d122856d,0x100c38a0b2a849f1708f7873881ee,0xdc983216540911eccf082b,0x4030e282caa127c5c23de1cf92653,0x4020e282528404,0xdc8ea01bf479e05f575efa7,72202222922848784,0x4e4830e53d5944446f1e792bd8f0b6781,4406740820116,0x272547053a28eeec782d,0x201c5025e5ce8a3bb,7787889471963,68855325314,0x100c51fa6b88a1b54c5cb5452a62f3,0x2018726b88a1b5164d452,0x2018714f2022f9e8,0x100c38a7101244aa,0x4030e29c4043d912,72270704343666346,72272593406725988,657042403,68924516228,70478197265448,0x403075cf81626a,0xe2fdc6e9ee1d28b5a7e32d,0x100c3987be9905e10,0x2010c3cb73e0468,1075864458,0x8061cb04850f9f,4411172070440,275287204004,0x100858284fe0a2f9f,0x100839665c05696681,0x4020e58265c056966,4512642154185796,1075864450,1076979476,68960250896,275706774632,497378405,70576607886701,0x40306584643bbc0dc4,16810382,138312451459,70819758884454,0x1b909049c23ee5a4ab01,0x20341214249cac65c494,0x20341214089272b712,49760797611756,0x2035004239fa6243fe94,0x10066a009811c1f9f4b18dec,0x3b19fb6a02cf32d,0x8060cd401302383f3fde96,0x100c19a80240aa04,0x100c182a3ee015c883a29f5c654,4406737699496,1075421348,1080624550,1075863696,1075863690,0x80640b28ccf9f,1108196934996,0x8040cb306ef5466,0x4032009651956d]
def lit154 : Array Nat := #[0x100c19a802584bd70558,1075863684,16810370,0x2018d40f20214427b36d,0x80d3c83cc87e8,0x2034224a42a27390f0e583,0x761127463ee27332da40c09f087,0x80634e08525a31f79227e466a,0x200cd2527ca30ec,0x4041252d193e70012d,282031444501652,17619720158828,4406741320338,0x81d48c9b91b9f7e56e447,0x4019e10ae809f27ad2a8c9b3f3c45f36a,0x4019089f5e5a54afe002b,282031444501804,4512499919094225,17626965281281,68855333130,282306497602582,16810384,4516905521357933,0x403066a078444,262662,1075904782,0x203084947dfb47a69172d,1075855506,0x1da460408f660a3,4407040254090,17628160628369,68860003970,0x4021e4bb522f147b142d,0x8043c976c51d47e8cf,0x1008792ed48bc51ec,1075857298,17628161094486,564060006547943,4406711462676,8813422923559,68860004234,16811012,0x4021008f760a3,137715794083,275431598932,1101726395693,4303618733,16811010,99486857932583095,4513463664093451,550959919933,0x9cb0b923f255c33f0b7,262672,1075847448,16810116,262658,0x1dbf60155af5876fa7,2151712575,262660,4104,0x842250b6a20731,568151464110,0x1c50844965985e5b531,0x6e42243aebe201]
def lit155 : Array Nat := #[0x80108c24b121e67535,0x10354c76587e017b5,4400267478166,0x8020ca24422337d590501b5,0x40114488565a053c780c99e6,0x7608419455119a42c05c,17601051103829,0x1002112218a6057569,0x10021095250d90c561accc33,0x10021095250da1dc862b0d66,0x801084a6ae4add426c37,0x80108a12a4f9f218ac,8805837740518,0x684041433637395f999d4526ec37,68754105874,275037619542,275016423509,281616817768864,0x9c94d0dd347,0x40087ee53d50c4baf98d724d0e653,0x2004214f44312ebe635c9,4400262777638,0x2721306faa11e3b9e3ab2b7cd,68754105900,0x253d30ccae235e3b1b72dbd,68754105894,1074282904,1074282898,0x100695367d8934a233,16785670,1074283672,16785682,4297136333,16785688,16785696,262276,67148390,262300,4098,138226256672,8834959721811,0x4048a465165a56,0x101776306dd04ebc7,0x80224a2cb490a86d786ea3cf,0x40112251943569,0x1009540d2bfa1dd9b6f5f,17610583598380,1074865670,0x204ea472f837433ea3f,0x40137401662c27,1074865686,0x8022eed8414051f673fa1485a8653,35221198484151,1074865684,16794776,16794758,0x2036a4df4642ec23e7,262418,0x802148ca326e0,0x80214a8d26ab30a3cf,0x10042919469355985,35219976653979,0x800a028f382c,72130801760158560]
def lit156 : Array Nat := #[51149808551,0x17d60d9cbc3ff137,6243873,199803815,1561008,24390,3123247,381,9043,9123,0x913b6320f51c1898d29,0x48c19649e4a232b631df0551c1,0x1230f57ac505d535a52640,0x64a905d534a54993ae,0x91854f7cc1fb141754d68a54,4763957,0x145413ff82ec9ced7add5,0x4e464a228a820a9bb2756b88db,0x24a22820b6bb2a56b88ab,0x193d494451504ffeea0a9bb2a4c9ced7ad,0xc9ebf5ec93c944515d415376549909380b63e3,0x8c6107b854f7c62f,0x130842bbd908a296b8baa8949dcc0894d9c97e354,0x1308c2a7be9129c1,77589942952987,0x48c2a7be91294d500b1,0x46308c2a7be9129500,0x118c230a9efa44a54,0x46308c2a7be9129,0x9153c57b4541380,0x91821dc8d6ca23d31df510925c1,0x123d7e235dee4228aea74c8492a68f8da,0x483d9dabe94f88a2ba9d32124a9a3e3,0x4620f70a9efa53ecdb114560ff4c77ce9925,0x913a877235f4c77d45e426357ce773c1,0x5e57ce773858e382976ee,0x463083dc2a7be91,0x1308fb2d97de1bb35,0x48e3e473812df0d7778efd8541752c87,0x463083dc2a7be,73532561,0x90200a233cfbe81715,0x8c61024cf20289ad0edf2,0x984463de401dbf098c43e1de95f,0x46308c2a10a40534,0x902290307b340ba39fa,0x267e8ccb7ce767ff,0x91fb0205c78ec97,0x2318461544dc429014,40050812475058,0x98471fbb179d8620f0e735,0x26542179d84274,0x4c238fd8c7ec1a5e7613996f5a,0x7f53d7b06a47f2492c3a40fa1595,0x1188103527948fa812c645873d9a40fa,0x8c4089201de4272196478f1e0,0x118c2040d4985e523ea04b19161cf66c87,0x46308c2a78429,0x27abbb5ca52f4bd393f8edf2,0x2439728bc325a5e97a72678fbcb9c8d6b2301,0x8c6107b50909f02e51a,0x1188e1e1249ea4130719933cb7c78ec87,0x231841ed4f0909f014,0x8c6107b53c2427c0]
def lit157 : Array Nat := #[0x8d21e89b54d287cfa933921f2,4939147808670324,79026539542584021,0x118c2195a48c6a6e9501dd,0x4630821e231e734b2348c6a696e9501,0x2baadf39a31a5ba56615,0x121c65fa974c73ff9dd,0x118c2086a11439a95,4939145929622106,0x118844d946ec64ce30501,0x118c208787840960f66ce395,0x4630821e1e110ce12730ce3,9861127235044829,19293538814622,0x984215d0d7916b8a8c680a0efda,0x121951569b32d71f1463405077ec26ef4,0x1308c10d79493cb5c447a7c51798d014,0x246eb31c46c97394a81dc,0x4c230435e524f2d7111e9f145e6340,0x19d663a88f9d3e676b,0x2424bcb4e468a231a123f78572e0f387de0,0x118c230c9497a1afe,71144433076,0x2121100f2c3abdd,0x160fed29f92ba8dd861,71144310678,0x142800e39f094f43237,0x142200d5e72cfc0ae7237f,18212943531573,0x8484401cb3ff094f4304f,71144310670,1111629854,0x4242200e53c71,4553235817788,0x50a20b803a16850ef16771,71144309652,0x342c8eae2ce322b0b7,0x8484401cfd371,0x108d3f12d1c5b7217d139f901,0x4242201176c33,1111629838,17369216,271394,22016017113430,0x140681269b96217c39a0fc713f19,0x280d038934dcb10be23fce404668,0x3b40e4eb4b10a8ffe5,0x84840e24d372c42f1e23fe80119,0xa0300708da8cf,71135453460,0x8c01d92932ed6,0x109000e10e685e1b3dcd5fa2b47,0x421804e714d5ec17,4661933076670489,0xa03007088cf,284541813761,71135453480,1111491460,17367054,4445963265,0x210da64aecc8bfa16,0x16921e1646aa3a04b,0x108c7421baeb8d2b2d10f0bb719,4752213868]
def lit158 : Array Nat := #[0xecd2d10f03aaa26f,0x1090d04688575fc1abd42ef37,71135414828,1111490856,519026167478636,0x725a5a609c39c756,17367044,1111493156,142271122427,17367080,17367076,271360,150589950486,9105494374610,2223016155,17367336,0x42c969609921d6,271364,4240,0x84c87b9292b811669cc4a7de4ef1fda4,0x42128022cd3b6,18161806652238,0xf6c87d547714cb604b,0xa28f4c5395af807fc,70944557206,0xae7d90ec1fe1566973bd5f6,0x1ed451c87d82fc68aa3a65b3945c5,74390861844151860,1108508706,17320448,270632,0x21088a38b4c500f89cd8,1108437172,0x10968f3c87d259ed4618ce29f6d8488e5e70d,1108346274,75200992863922,0x2632b6dcab31ceda6119401b,3510266504981,1108435380,0xacd8554bcf9f,0x2660040b290f62c481955295361,0x575b686c98bc59c0decdf,0xcea4b237f192a04ef9f,70934161802,1108346278,283736640073,0x98200b40331614a1319,1108346250,0x42cdb921b68901edcbc49,17317910,0x33a524b2c0dfc660611c2fdb7a,74379789056191561,0x4c1005d798cd6ad121ce,0x842003153427ed64,290546051000748,0x4c56f9574caa73b6984707771,0x26083154b74caa3b077,4539782046886,0x8420031495837f49,0x420063151bb06d2bae407c85fc2ded58,0x4210031496407cb568e,290546051001124,4539782046892,70934094482]
def lit159 : Array Nat := #[35653851,17317898,70934096300,1108345254,0x84976e5750dc8d1203e6c7e349,17317894,4433380196,69271565,270592,0x130947ee08bad31a90d,141873531771,17318546,270602,0xae7c77f9407df,154481067142,4228,284139234889,0x993757ac33677c0d8483,0x130c66bd677f0d86b9a957,0x986294da5eb3bfe786c35cd,0x8455cf510f920f24bf267,4546227759392,2267931419759,1109918886,71034808600,0x12807037c5a5854e,0x98500e40d92d7f95c3e8c0d2d0af4fde8953,284139234325,0x157b800ae56952da4158e,0x9862940ae1f460f15915e73f,1109918884,0x844a0ae449adaa4bd8,0x98500e1cec37c5a58e,0x128ece3a36b00fb5d27eec,0x844a0ae448ef4822a7ab552d6d,0x42281624d4553f7347,0x2114e0e8eaca9717f90bb4bef,0x845029d9dc891d2d15,0x4ecee08ec753667204f90badc2b238fbc83ec,0x21140ae4b9d04a763b35d75,17342482,0xabdcb43df05c92da47f,0x94016d0d81ef82e497cf80bde5d6d,5360056909292671,0x4a65f805a723a15ac0f7b105c92f9f017bd25f5d,0x84501230e27ef47a,4655341998183693,0x422809187057a,18184929680405,4546232420154,71034881564,0x4228081635797a0d,0x40e5e885eda3e7,0x98578c2bce8355f3f823e3,0x8450102c6af2a87fa,0xae1d681497900d736faf,284139526157,1109920024,0x130a011b6727235a05a70e,81848024162069,0x130a652d5c3ad032d769c457c05d3356d,0x2cab42bd15e6acdfe1f5,1109920028,0x80b24dc651cf4be069d4c7237]
def lit160 : Array Nat := #[0x4408049049bb8a7df466f92a8ff0489e08f,73417336756,0x2e349bf8136e857,0xb8d2ea0a26fde60,0x3b24baa26fde59beb07,1147145886,2282144171,17924104,76983434059833963,1147143072,0x26300236c35285a9018974,4588572313,0x110246df8bfb8558e775280d3476535,0x98c06dd2a8ca683e8d137222f1f21,0xb9b5483b5e9a8f34322f,146834312991,0x4c6364aa4064d9b37c477545d21,0x44736a9076bd350fcaa94322f,17924110,280064,17924622,37401708365766,0x131c08036c2434eb0bf50f951eb5e82e,4588707349,17924638,280072,0x98e05a09be154,0x1318f127b7b889dc6,0x4c607cf9201bd1850507ba9ffd2583951eb5e,4376,0x90d3c71087bdc4df582e,4793905085828373,0x44202006e9c4d,0x27322334c0e114b3db5d633e5d3,0x5a3991f0621019a081c223d967a89c0de68b,0x590e43411c81e3c31d32421ef7006682e,0x88d05e0c7748db8259e7a73b037900ec,299619067864864,4681547935388,592627,0x90100f56a7df85760b2e,0x197b92f0c5db19f69,4681548146732,0x224bdc200966405c767866d05644e1e7ed69,292596759209,1142956090,5108704362,1142958862,4571825777,17858702,0x12969c912a3c50121de,0x88e04428db06fd81ab,408076266284163,17858732,279042,0x8c9042707bde82e4d,0xa83ec5d3bc011df1a8e3,0x1507c5832df6d50b86de32f1a4a02f1d,0x16ac1a59e4b15f05,0x90c52df18f4e632eb9b,299664267544622,309144781453133,0xa83d98e558ba7780201e34efe8e3,4682254180384]
def lit161 : Array Nat := #[0x232414a776198395efc89,1143128462,17861382,1143128110,0x16b3625d90bf803cc8bd27ea47c9,0x2235660b8c85fc0036e2adbda0a08f,0xb31fc011febc7c9,4572512261,17861376,0x22699ac2f46c03c7045dc9f731,12412101759,0x1134cd61ad7a3601e3822cc6e,0xe6da879e26e717,279084,0x16439ad4fcdaa01c0387c60b15f5d,292601632313,0x13ff99fcaf98ef98b49d15f9540fc4c2f87,0x99fcd6d6558518e68b,0x3b1ffccfe6a554fcdac77e42e625db693a2bf2a81fab96261,0x221115f1e1a07c476f87,2341012808299,0x952172edcad5ca04b,17858566,285766037,18287214953,0xb23e3688814fb671725,71434433,279040,4360,299761593633658,1170943733293,143600507,0x463950bbcd5b485d18f6accb,4573998958,4573998970,0x884a3135d4f572d,18295995705,71468733,18734677367156,292728977965,58433040751348,0x110a01a84fa878f203937e8,9592152477354875,1143472570,18297088557,0x9494fb2e76d8153651098ee287,0x25253ed4d40a90dfd9442,0x1aa9680f9bca77c14afb8b03,29215745108743,55905391,0x110a7da9aa2048ae1f33c7a90df7b6,0x2554d40b08ec5442,0x2214fb51cd50b7b,1143472552,17866758,0x88e2e6d6b197812500e08f5d,279168,18467117,0x256853f68f1ea2c0dc,279208,4362,142976467,17453,18718821868143]
def lit162 : Array Nat := #[293297841572,0x441a6542e9adebb253f,0x110699f1780784f5f10f,1142427318,17850426,4569708085,146230657647,17850422,278912,1115701,4358,1114265,4352,17541,68,106,0x8470ea0bcbd8463af,0x108ae137c3a2c105e5f920bd14c,0x84415c26f873d160f2f3ed8f2f2,0x4008670828b74,70404770236973,275018633738,0x10020de31454772c223c79cecc,0x2006f1a611255ca4952,0x81406f004b45da32f4cb04159299d,0x81406f03a04b45da32f4cb0415929,4505937020957036,0x80106f07628ad49cefe74,4400308849080,0x8011131994480f1d4d,0x9edcc89fad8,0xa89ce0f36a2c8bac67d04fd6bdf65,0x4899a39477e5844f1ea19c940516e,0xc47a4b72827eb88fa08d8,0x400889bc692d32c223d1d,0x8ca5107dfe4d,0x462147c6924778fcce3c3e0f0ebc8797eb98,0x10862147c6921f99d844f01bc8063af21e5fae,0x100219c226f1a4ac,0x9ca477ca7cc84fb6f8f9d,4297166152,582819557699020,0x1090312967f2405e7616,0x80b3f80bcec049eed17e7b7,0x2004868ab7dede22f17f8a,0x2120713d1a53844356338,0x100f848a3410af0af4f11fa65997f12bc319552d,0x807c219146842e8d2bd3ce11fa658c,2760635395263,0x10284314e1159678,4297166166,0x100240443424c4b8,0x20048369c4e95ede220a1b904f4a1bcc,0x287ceabff15dd3ddb04f0,0xa1f06baaffe415dd48f76c13,0x40a10f83425d57ff20aeefea01d2,0x20048afea33cf7eb47,0x205087ec45cf7e7b3,0x814201318f15fd88bc07bf,0x2005b65d2b22af9117f11787bc47d19e527bb,0x40a10098c78afec45e1ee7bf,0x8016c83c5fe0dcba5678,67143221,5384]
def lit163 : Array Nat := #[0x4249389a1bce416338,724633853404,74860547849737546,0x210c82c83bd19a4b91d9902c2261b3,0x4219458c194a4,44204109983,0xa0b44cc220262c737bfdcbd9fe,0x421945aec54a611013109,291738148923355,0x8482c62acc03f508eeeb1cd8,0x8482d12bfb98058e6c87e9,0x8482c62aafee61101311b78f2c17ea1,0x4219a5058c555fda530880988dbd98e3cb05,0x2120b182262a1fa1,0x8432892b4a5cc,13997101215,0x6841659fa53e223235b,1074292114,16785814,1074291512,0x212990cd8b08cf744a,275018624100,0x4eb16a3afeb72634a828a1f305,0x118ecae19b18ebb6fa9ed2cc40b45a1,137509310219,0x42506534a3d3d19fdd1ee73f,0x100218664092bc7e,0x40086199024ae105,0x109f542990a63b9fbcf4f472e7,0x685024a81f1698ee7ef41c1c,0x20043192147ef6d,17601191807645,68754655498,0x1194558879fdf08960726fd5,8800595904319,1074291492,4297165869,0x4009431559475140545205f9d7570,0x8015caaca7e71d4509992681574f313,0x100250c55651d4501097146649a05f98,0x80128ca8aa2da0ac87,4297165829,739868419991907,0x1194b8740646157b7127b3,275018619093,1074291480,0x200ca18ca7e71d4501714664998eb9bf1d5,16785804,275018711928,0x8010d21fdc2520d,74631985137363835,275019016018,0x1028c96575ea471541fa0f484b03c55e5df29b1,1100076064041,4297172125,16785828,345871544,0x401895250c967652,0x34249d92ceca91d078,262278,0x10847e3af7197e6248ef4fb8dbd6,0x855b94bdf041797a1dda57967e705,0x32f78bb5a633eb9b,0x21568fcf297bdc953d1f3f9b845da40b]
def lit164 : Array Nat := #[4812584298254,0x108ed6234a230123cf55,75196629660,9447416807,18358552,75196575630,4699785813,18358538,73440836,73440876,1147513,4699892845,18358956,286858,36718571,18361516,286898,4482,0x119146610bddda5e3eb83,552787892308,0x4610028ef0c5ae,0x8c20e82f4a19ca5a7551521c9fe6,0x11840076c29b4ef16,0x8c200e1c6169892ae6,0x461001db0a6d3bc,0x1785475f6a625d35f399fd6,0x8c2a76bbd5f39ffc152,0x46100cac29b4e,48197028718,0x8c05acc1fa05314,0x46007649e12bbd2882989f39214346f1f,0x11a5ee00eaac93cf4c4fc6133075de947c,19258686507629,0x23080153a8cba242eb2f0ee,0x230805852a903d6,0x8c200504c9dcb4c3a6,0x461001d2827a5d512df0e,0x11840074a09037f5307a17544b7c,75229244170,0x46100b247da92ed5bc,0x8c2002b62e6d6,1175456940,0x8c20124f5ae2bc,4814671539082,75229242798,75229242762,1175456918,308138975218066,4814671487782,75229242044,1175456906,18366514,0x178038bf47ff5de5a53f5a30cc4e,0x5e429869f9694ae1,18366474,286976,0x2308b10a07de3ed2f87,0x119146b10cb9deeef1f69787bd5d4,0xcab26e7476a,75231741358,4701980502,4702145358,0x2caa47201a90028f1d442660fd27cf8,73468445]
def lit165 : Array Nat := #[286986,4484,75531215508,19244551625360,0x8c05d5128fc6166,0xbcb012e7787f90267f31,1180175242,58002543,17791994202887,18440238,0x23000aa2ba32efa33d4,0x2300812c97f14bae4a7aa866,0x4600151494a40fa86c55f433ba40b35f3745c,0x460015045ed3f7eabb9ca,603508904179,0x8c012c9a39a3cf72862fec6b,0x46d1c5a284f46c6f3d7b092f,0x460014fdf269a39b8a3cfa1c,0x1180052589bc9569a38b263,9851675104185547,0x23000a81fbe47da1c,288128,288174,870239626775,4502,286736,2348865510,0xb38ed6a61fc889f,2348896499,18350758,18352418,286730,4480,4496,4500,70,110,0xafdd579515ee82,0x80bf75ffaa988a9278f29399bc807635bd9da,0x57eeaa922ccacfe821,68993247416,0x9492d1d266521eb73,0x2029024cc9ac43c4,16844054,0x80a18740f708079599635c83ca44,1078020024,0x103f64ae640f307c4a253e1352cb3,0x40fd5d92b9903f3de60fb05c419bd2356894fbd9da,0x80828f18d042cb3,0x80a0cea979d6ce1f7,0x80828f18d0f67,0x1017effb25732062bbcc1f60b883255322894f927da,275973114984,0x202ffc848fad9da,4312079921,16844062,432627942095428,0x62fe92d1cc0a21e4ff897c83ca48,263188,0x1796597693a611a3dc2,0x20286ca766a4a096148,0x1aa2d809703d504b0bb265709,0x3c4404b81d932ba07dc,0x80844211ac9614a]
def lit166 : Array Nat := #[8831601586454,137993774788,5543163527334,0x5e4b0202499b1de23ecdf,0x7889221d2e68095e6cdb,0x2855132a58507f7202,4522039180396902,0x40294ac70d08f925936,68996900232,0xa1544ca960b033c794fc042,1078076566,0x3c44ca910e9734484df202,0x100c294ac70d2423e76,1078076552,16844946,0x353cb289fd2e42,0x253450d8907af581fca57f6,0x102a7964a513fa3b7f36c48,0x207110fae067764a7e0204b32b92a57f6,263202,0x6a99887c4bc8084,0x2021a7c9636039e5d3,0x5049ba5a2b1d5cec2cac39ef87,68990083238,1077970050,33688803,263176,7501289752817796,0x354053f01645ee93fe30f2cb,263186,4112,67437257,0x5a5482f4054762701bd0ffdc,0x169522602c5857a02f28ec4e035a,69055684920,0xdaa885d2b73,16859298,0x2d2a1ec17a03d3c09d068ffdc,1078993178,16859268,263426,0x6d4f52d989eba46b8f3c77e2444c8197e6148,4116,260638503,67241058,68754114586,1074283040,0x12d0a4446e7d654e587093bb5cf926ec18f2f,0x100210868e73e60c,0x4008421a39cf98,0x10029044e48f6738b67d55e5988e3,0x4008421a39cf8c,281616851724094,0x9689260a3bd358662fd04a4901d736a1b,4400263308188,68754114190,0x1004c1477dcd4cc5c25c89241a4dd9dea1f1afa6ed8,0x40477cc5c0de7b1235f66f9decc,68754114204,1074283034,563233697225164,68754113470,1074283022,0x807e35e59decc]
def lit167 : Array Nat := #[16785672,9011766066388901,0x3c6c7ae162cb0e02c4f49a9,68754196108,68754196120,1074284314,16785692,1074283296,0x7679913d6254ed089882b3531beb19f64791ffe,0x3b495ad18031247fdd,4297131084,0xe0d6b4f9f75431b3be2649e76b15,0x401307864c6c08b8ba80a18d9de8e3,0x3b7080e695fc4ce9bfdd,4297131134,0x1a8211c47cf1a2ab206f,0x6a08469f3ee2ea863498d15,0x763d75012bf899ce2efa9bfdd,67142673,0x6c7976582c39c9fd63af1f77c3a45cc,262276,0x1abc61dcf31cb36cb071c7967bd3d67e,0x400934c6209ac3919,0x90901b324aff8141,0x4c77394731a773,0x242445fc364664907e,0x2bfb0b04d61639a4caa0b,0xafec2c084d399b086c8c1331cd241,0x8012698c4135877339,281621210695718,1061913,0x38106a9ac21b220abfec,0x4b525e207456d,0x200441cc4820741,0x40c178722f2d219,0x4008830e62039,0x80111e1cc017f4,4400331417120,0x4008d4c3b04364a94875e1f719,0x8011a98706cafa9c9dce34a,0x1088dbc8bf86caf8d81f745d3e,17601325668409,68755178392,1074299662,4506026649431321,0x7020d534f57230d8a1f41,0x8011a8ae4d68ebdd4a,16785932,4297199129,1074299786,0x216041ab886caac8e07e92fb9226f15,0x216041ab8f886ca823d25f615eee3,35202656143125,0x40088203c21c34e9b779,137510375559,16785934,1085131033,637220292379978,0xd046cc24df3d45,262280,4297362457,0x2160900d2994ff62,0x8582482c734d9179,275031205521]
def lit168 : Array Nat := #[142136658927,0x11b799e06810252a78f9947b6e,0x15930e361a04094d42af3,17350666,2220885327,17350680,8749923847523669,0x322ca5ca94f54f76f9906b9f,69402701,0x4c4f766d3b587bc346b9f,0x664c5a07d25ba2fe9534a8546c50aec83,0xcc98b40fa4b745fd2a6978d0a8b6966ec74,271104,2221047504,34705279,4236,18142220816930,0x214c50dd10d24bc75fbb15fe28,0x84214374434ba65b497c8976f8,0x8400850c58b218,0x843668eda9e9f7fc6a,4535555222536,0x28009aa0f2862d712,1107313286,139540357,17301770,0x28548c5ae7aa7af2,0x214c316f0e2a974c86016a,0x90f0e2a8288911e8,0x8467ff9b52de1c552e9c0fc85db0174,0x4298f485d3a07c6551e433c9,4535554343448,70868036662,73588242,1107313048,17301766,0x42b8ffef316035c8,0x847ff917ad7e784cb69219ea,0x2018aeb876b4ba4e37117,283472442601,1107314228,0x5089a5f55d73a49050a680f,17301784,292474731586092,0xb0dca6091ffecd94ba7bf674,17301768,285615809708,0x586e4d516c1fb35c94ba7bf4,0xa1744d298adb25d20e480f,270340,17303046,3371497352,17303084,270360,270342,270346,4224,66,10979,12667,10283,337,11259,118]
def lit169 : Array Nat := #[11439,10555,10819,10039,10539,12995,0x118a415bf15e90d72e07d732a,0x100610a40e22cc0c,0x12a271ae51ff9f5c8476268,0x40184290388b30,0x3d1481c434b41dcc,281891760562732,9388943813659,0x4d44290388f8c,0x8021c47c42a7760b9f6f0,4404558758792,0x6202f94c99da,68821230606,1297630308,0xc45232d123e8,0x8c2145d78a5424c0521a,1075331720,16802058,288014,262532,521029049,0xf8bb78065c59ef077,262542,4102,1328088699916,1077428880,565303145,23146,821151,936071,5543169,8134017,8132993,564340663,208308727,108013,233382888,5110948311,2340725,838763,5825692831,104825,93153843,3307517,2662361,838683,4677480,824127,25853,821407,92695539,117013,624872776103,677839169,3811143,24633,17465,2663225,624272807]
def lit170 : Array Nat := #[181125021,181561245,708367,182069231,2896673,75591823,78311271,139216271,21977671055,2317121,16501,5120124335,3485607,2205615,3191375,2682757,83765709929138147,2699175,79490919,3516223,16505,3483439,2568303,870591,870607,208442324,6509745,7474,660978,5288661575,0xc8a7eddcebd3,0x38ae5cc7789ba81d8df970b4630df,0x527545596695b,1173688506661,1298403621,0x5e3a22e1252ca8cbbd3f7b3beb4068,0x139956405c4cae483,0x2f1ccb3ab202e2483,0x2f1c8b28f48547424c05ab562,16834826,404670980194,0xbd237095c1c13c8,263044,4110,16481,64,12867,96,10403,68,12399,10347,114,100,473,11995,11251,102,10767,8875,8867,9675,10083,10971]
def lit171 : Array Nat := #[11163,10587,10611,477,289,8439,11375,84,10047,9691,11491,12755,11467,13003,80,9647,453,11295,10143,11131,12963,11123,377,9751,11287,293,373,441,10771,12119,12515,70,72,10107,9531,457,361,10167,12563,10211,11043,9775,12431,12027,8887,10743,8227,449,11967,11959,86,12363,12355,8711,9067,365,9811,465,9239,1]
def litRead (i : Nat) := ((if i < 5504 then (if i < 2752 then (if i < 1344 then (if i < 640 then (if i < 320 then (if i < 128 then (if i < 64 then lit0 else lit1) else (if i < 192 then lit2 else (if i < 256 then lit3 else lit4))) else (if i < 448 then (if i < 384 then lit5 else lit6) else (if i < 512 then lit7 else (if i < 576 then lit8 else lit9)))) else (if i < 960 then (if i < 768 then (if i < 704 then lit10 else lit11) else (if i < 832 then lit12 else (if i < 896 then lit13 else lit14))) else (if i < 1152 then (if i < 1024 then lit15 else (if i < 1088 then lit16 else lit17)) else (if i < 1216 then lit18 else (if i < 1280 then lit19 else lit20))))) else (if i < 2048 then (if i < 1664 then (if i < 1472 then (if i < 1408 then lit21 else lit22) else (if i < 1536 then lit23 else (if i < 1600 then lit24 else lit25))) else (if i < 1856 then (if i < 1728 then lit26 else (if i < 1792 then lit27 else lit28)) else (if i < 1920 then lit29 else (if i < 1984 then lit30 else lit31)))) else (if i < 2368 then (if i < 2176 then (if i < 2112 then lit32 else lit33) else (if i < 2240 then lit34 else (if i < 2304 then lit35 else lit36))) else (if i < 2560 then (if i < 2432 then lit37 else (if i < 2496 then lit38 else lit39)) else (if i < 2624 then lit40 else (if i < 2688 then lit41 else lit42)))))) else (if i < 4096 then (if i < 3392 then (if i < 3072 then (if i < 2880 then (if i < 2816 then lit43 else lit44) else (if i < 2944 then lit45 else (if i < 3008 then lit46 else lit47))) else (if i < 3200 then (if i < 3136 then lit48 else lit49) else (if i < 3264 then lit50 else (if i < 3328 then lit51 else lit52)))) else (if i < 3712 then (if i < 3520 then (if i < 3456 then lit53 else lit54) else (if i < 3584 then lit55 else (if i < 3648 then lit56 else lit57))) else (if i < 3904 then (if i < 3776 then lit58 else (if i < 3840 then lit59 else lit60)) else (if i < 3968 then lit61 else (if i < 4032 then lit62 else lit63))))) else (if i < 4800 then (if i < 4416 then (if i < 4224 then (if i < 4160 then lit64 else lit65) else (if i < 4288 then lit66 else (if i < 4352 then lit67 else lit68))) else (if i < 4608 then (if i < 4480 then lit69 else (if i < 4544 then lit70 else lit71)) else (if i < 4672 then lit72 else (if i < 4736 then lit73 else lit74)))) else (if i < 5120 then (if i < 4928 then (if i < 4864 then lit75 else lit76) else (if i < 4992 then lit77 else (if i < 5056 then lit78 else lit79))) else (if i < 5312 then (if i < 5184 then lit80 else (if i < 5248 then lit81 else lit82)) else (if i < 5376 then lit83 else (if i < 5440 then lit84 else lit85))))))) else (if i < 8256 then (if i < 6848 then (if i < 6144 then (if i < 5824 then (if i < 5632 then (if i < 5568 then lit86 else lit87) else (if i < 5696 then lit88 else (if i < 5760 then lit89 else lit90))) else (if i < 5952 then (if i < 5888 then lit91 else lit92) else (if i < 6016 then lit93 else (if i < 6080 then lit94 else lit95)))) else (if i < 6464 then (if i < 6272 then (if i < 6208 then lit96 else lit97) else (if i < 6336 then lit98 else (if i < 6400 then lit99 else lit100))) else (if i < 6656 then (if i < 6528 then lit101 else (if i < 6592 then lit102 else lit103)) else (if i < 6720 then lit104 else (if i < 6784 then lit105 else lit106))))) else (if i < 7552 then (if i < 7168 then (if i < 6976 then (if i < 6912 then lit107 else lit108) else (if i < 7040 then lit109 else (if i < 7104 then lit110 else lit111))) else (if i < 7360 then (if i < 7232 then lit112 else (if i < 7296 then lit113 else lit114)) else (if i < 7424 then lit115 else (if i < 7488 then lit116 else lit117)))) else (if i < 7872 then (if i < 7680 then (if i < 7616 then lit118 else lit119) else (if i < 7744 then lit120 else (if i < 7808 then lit121 else lit122))) else (if i < 8064 then (if i < 7936 then lit123 else (if i < 8000 then lit124 else lit125)) else (if i < 8128 then lit126 else (if i < 8192 then lit127 else lit128)))))) else (if i < 9600 then (if i < 8896 then (if i < 8576 then (if i < 8384 then (if i < 8320 then lit129 else lit130) else (if i < 8448 then lit131 else (if i < 8512 then lit132 else lit133))) else (if i < 8704 then (if i < 8640 then lit134 else lit135) else (if i < 8768 then lit136 else (if i < 8832 then lit137 else lit138)))) else (if i < 9216 then (if i < 9024 then (if i < 8960 then lit139 else lit140) else (if i < 9088 then lit141 else (if i < 9152 then lit142 else lit143))) else (if i < 9408 then (if i < 9280 then lit144 else (if i < 9344 then lit145 else lit146)) else (if i < 9472 then lit147 else (if i < 9536 then lit148 else lit149))))) else (if i < 10304 then (if i < 9920 then (if i < 9728 then (if i < 9664 then lit150 else lit151) else (if i < 9792 then lit152 else (if i < 9856 then lit153 else lit154))) else (if i < 10112 then (if i < 9984 then lit155 else (if i < 10048 then lit156 else lit157)) else (if i < 10176 then lit158 else (if i < 10240 then lit159 else lit160)))) else (if i < 10624 then (if i < 10432 then (if i < 10368 then lit161 else lit162) else (if i < 10496 then lit163 else (if i < 10560 then lit164 else lit165))) else (if i < 10816 then (if i < 10688 then lit166 else (if i < 10752 then lit167 else lit168)) else (if i < 10880 then lit169 else (if i < 10944 then lit170 else lit171))))))))).getD (i % 64) 0
def litA : Array Nat := #[0x26c4788e0ba170148254988f51d22e2bc09126a4648a908fe48dc9c9251fa3e2de15527a47172150428ba10c,0x4fe698c418630b32a604aa7f6fe57028944f30a5645e8b8b7943a4a429312572b856cb69582ae3b07690b2bc,0x32a58cb091b0c918177ae7598b2163a4a46e62a53bfb65ac1d70ae051e5807506560a6162f1c40c6b716d001,0x65cb99702062363643582339e7348628c2e8be96f22742ccb16d1da30ab6ce28635f6b743c85116eb9ce38d3,0x5c261cb08d30f247655ca764ec858d9cd666cb57fadf39ec1d82afd5f672d73a2938a7256eadb44e71c8d985,0x1ae3483ccd338e5343586560c34e55abd44c018001c62980058d9dc0c4ce0eeb3345618d7d09d83ab6d1bb3f,0x58c1899f09d000b7541abc0f6194691e600ca758d8d564e89d7aa26670be99994d298af431b3f456b6d1bc1d,0x89acc8b09513b68e4ed31b49619d641dc0f6c844d94c0028b57aafa1a400032a2a0c65359c33383ab6d9fa37,0x472720310020007704c1dd3b6768a62dd618c9c69b3e4541ed1332d67e8b4690635b65360eafa1368ad9ca37,0x4f61ac03b272c0af8a8a2d642cb59c2fb6665359f2bd42a899dc8d5672bea41adb1a40011b8010c67699fa2b,0x1aa3a4a9a2665aa0ddca390c4afd15865000c8593b33670cf8ed8d2672585169da0c68a96db3f5f453400a37,0x2a08f47db331aab195eb3e5f68a996a2664e34d90a151a419ca8a2b0c6ce400338002be9169da67e5351badb,0x38c3b86d0001f6194e38031f4b759f32745ac84a7b1b58c775998d244cce59c22b5b6af4a8a3767ebe831801,0x2c6bf9161515de85ce44a91de3a653c7731ab3ce24390c8cfd9986229abd1152c767c18d6da36672cb17d801,0x97ab197ea173fd2a4fa0658ee7219614d1a8188b0a2a58ecb4c58d21b2bf18633e0c729d6da36388ce400afb,0x5f8ccd9614d1d27d0ff1c542e58ce40d445a8b19fb0c2a28a8c5ca70c6584001c458e3499f2360cab6d7db39,0x64e720ed2fe58cc7199a2d3169bd961c4932cfce2afc45434cff06342e584328d2000b1d9f2db46c5457db39,0x5dc8ec0047765a18c693215067218d14c3fc3ec33ac667285d78c993fe711648d358eb6c00afc2a28d99fafb,0x608bf5909845e26296a9630ca7fd9c22c5f8a0c6a2171aa7f996863000544692c96643a51b001388b6d7db3f,0x642188e52c75e30ed0b0d23170e4ff98a1ae0019c4a766618d96afc1d2b24e29c82a2cc8ff236002b6d9fafb,0xd60023b8655067207db381d662a4c8d367c85c33b325928b1168ef672ccd96afc2a0190e22365b6cfd7d801,0x63685564a26672bf16fae758e3ec318015f4710a91c845ac84a80dd666cb59c23600085c33a2c5f6b6c69b3f,0x5bec695eb2f1aa34c322142c2364e4ac942a1956d9c81a400590a17388be8000670c6c6d73b3346cce11633f,0x5be858b0adb29a58c6ba8d634b246c9531a41995e8000c485d163214287257d33346cb9d9c063390c6c00b3f,0x64329d6f28345926d7a2bd2beb7ce28d891b2a567217314b191547f316b68690d9002710319c90008d99cb3f,0x1b07d0b0a261a63a5742cf42e19ced0019569ed5f9c92a28ace28655cec85152bd45a34964063000ccd1b33f,0x3281ae4c86239234c332da55eb999c32f57a89915ac929b2ac31b3345ac6c691c45dc19d9906a5b68d800b3f,0x856c84a82fc59253ce3b3d65e1917da26670000318e91a61956f86757accd16b1b5f4bb8693324560056db3f,0xca238749df3ba5555e8d3672b7564a2c0c45896f8d25f48b4b094d0c8ce199226456ccd968635dcb6c00b3f,0x5b48bd46867462535638fa666b24a61510c68b0b08623e8b7516aee3ea3499c8fb5c234d96b320c889800b3f,0x2a23bc699f41f600c00ae13bec89188024587d564b3358e5343222d2c0779968635ba5846906544cce19933f,0xca189649da38c19d6d9de2a68f4b0a365c2b20a8afa456cb593b3867219031abd6647d06922f0028999fa2d,0x666bd16d2375f47196fadd3b63a4a894f0c87d1939603ea354b0adb0008ad5e8011a419517b2d0c68999ca2d,0x58ca751516145c19915953666cdca69c90caa0ce386246c53d6fa26670719968d20c8be9938635b6ce516801,0x3b836615cbd642724e40000c90dd93c3d1aa54c690fb65ab6ce39c667092cb0afa29a18d9ca2d0c48d90b801,0x2c70ad9b98411b0dc6aa161ae535969c957ab6c313215cc3ed0b86438e8b173a362a618c6c9c85f4c9d9c801,0x26b2e5380066ec3215953592cb56aae61b0af51616329a545738e9002be9938d91a4b6d9ca360ca18ce4217,0x42ccdd1c1c861a71d7394d5f4a7590b2d64e19d70b1d4728dc6c2db672c70741c9000004318e91b2ce2538d2,0x60ece1962ef5b47187d8d45c2a446a8640c41960ea1b00018cef984316365969623bc8de539c81d2b74008d2,0x5b70c5632916663e9649c429835d932ef3ea1896e06b43676d16a2c64e1911bb2c1f6cb5900015bab6800067,0x4f4720312da44c3ec324c558c71c31b336187d661acb0d6af57d3200ca8ad93a2d298cb586a2c3b60019c867,0x64076e61add57a8ad0aa2d0ca9516db335f6be96f23761b264e3ac61dcb687d9f52a0531738790ce8b19cb27,0x4728b4e40f95d485ce295057a8e0e386b5f4b6d1ba260f0b547eaeb2a253401b0d5b4ce4a60020f28b1938fb]
def litB : Array Nat := #[0x2c0400700c01401a5c4b69692ca534628c0ffdfebfb712e1dc2b836aad1d722e25c0818ea9d33a273c880d616e1f038051046022484808e0b68ed15c2b4560aa14c2544a03405a92d222414768e4d8cb716c2d45a0b3156,0x31c630c5184304600bf17c2f531a5e4b894918a1b3ff7a6dc59932c624c157dae457ca311c1f63a673ce69cc38a710cb1789912fa5b4b49652a250320618bfd732c6580ae95a2ac516a053d2063a25d2534607fabf5712c4,0x1f83b8740e01a834c5e062001352684958fb1e58b314624c257fae95c6b6d6aaca58caf95e2ae51aa31412444849011d23645c8b115a293ee7d4fa1e73b6768e59c838e5d06ccd29252123b42d7face57d2e65c4b7916a27,0x5d2b9170adf4ae8ad0a9d83aa72ce215e298474850f81d43583e06804c06c0c00863a92d1aa334628bd16a143d274ce49721da2a805801666cb593b055c47444d83d05200d98321636c1d6e2bc4948a4d31871f62e43f853,0x656c0d76a634ba96527a4747e86c76c7f66ac0579a574aa91520a3d4728c50c9d31f72b64ec9b92f23591b0f49690d1da3745e8ad0b8b794acf59bb2f63ec4d86af145a854f3c9967ece58eb093d2744a7823952bbd75ae9,0x29e4dc7d8ef1971d5edb1d5faba0fb8bd14730536256236354678a111621e4ebad61ab7d631e61fb1f59cb0f5c2b79419601d70fc74b3e65abd53da393b23243986664ec856eac14fc89ced9619a28b9160676648b5151c8,0x94b1158ea7e4d87fce39882a242c698a911a04d57a2a406774e40c98fa951099da2e659803c8365a610a78eb90aebd869d92ce009991c69169ecee1612c03e84d87f672ba16f801912a1916c752eab78ed8ea1421e5258d4,0x1f03b46bbab61ab753d2194267d0e30ea1b61fe44c8588acb57bae14363c40149767cb787d8134583756f9e63ba54c7489c65eafcfb8790c4b9d4e9ff11ab250bb27582af1138075d09ed418ef00cbf13f2bd1d634e609c7,0x2a02843f8079a322641aea46285ccf9622aa35409c7589aead962c050e9f8fbc978fab9d3f9d934e3e84e2de57e71c7dbb953a5840348555e2383cafe44eccce32fb5bea0d7e2c63fec355e15167019c00c8b29ebd55eb1d,0x64cc8174ae159eb1d4a2563fc610b30f88ea3b86d064006b7d6aac955ec718da273fe7d086a7d4d895d640fa8c2b756321d42ecc97aae84063659d87b0c529d862bf4fe5d44d0675ccb9cb409b47a3ad1f9612a6195259db,0x310598a791e1f43659aae849e59c7e0eb618b551fa27842cbd25a313ee434750d41309b1709f413419a15afc5807107730d5ce8657dadf592b050a9c853a8f4b02f558e79877a2c58c9ec7dadd43654433864636af447217,0x29e428810785ea864ee0e98c2f4d41a7b3fc650774638bebf95f2543fe26034b20618c7186ae95c27e4ed8f8590b053ea4b47ebf0a98ef1bab250e96021a9bc758650c4b9d63a392c25787d0d74367d001abf5be761dca17,0x3e8770ca8d3956b790b8d91a81e036b1a5a29f8f51672c6c3d863065bea0d1b22e2c0554750e90d090c78c4365abd167a853083bc3233761ab843d0675d0b1d13c455ea8b0e442b55ecb17dabc454c986a8d8772584a624b,0x2ea57c770eb12abf570a1638d2fd96ac952a90d0c14f5fea086abc33e83f4340673b41e24db2743277435ace5065d87c8d297a9fc9406585ab9d16c3d1aeb44c58db55e361dcc41618c187d9dc38a5848d0d931854c6a1fe,0x66e86cfb1dd2aa53c7c8ea8faf24bd8fd8fec851dc9990b0dd7f86f60c8b4b48eb986f0d748ef44c8588d07a0cebb8e50783b41925fb3f2ea0017a2e71aa77074866596a0d159c938acccb1b2055e6298e2fe64eb84a9951,0x1b53263bc417ce8ed172142c026c3e869872c0177abf44c71e07b2f5dcb3d832e14fa9e90b1551e23a25ec8d64eb9c339f62a61ee16bd71e6bd168a6e638854ee9c93083657f2cb2d23ad7fac63943543fca93b876a4298a,0x772bd1782ef5d4ac53f2261dd30e15a7a3f0724bd94d1d02da4dc8d8eeabcec8eb1ba5ce54b205ce90cc215f2a618997acf3ed214baa2c5968590a94c24235433cbf5a27fcc52ff4dc3ed3e0e90c800435b2d618b85158f1,0x3c2778aa1031af1854314f2163ac6a07b00700d932af51a8f4fb1f40d019a429f81e21913ea2d43a72653a2c2eb31597ae74fc62c6acbd67cc8e499c50d72cd9c33244c768a68fd1d30e4c20652a44696f9dc243104312f0,0x1d636a2ab225d681cca15f0f48e50ea1b43080ced4c18fb1057f2df590a1ce48649327d07d81364eb9ce406b0c4b191db239570b46ccce97ac491328f64c4697f98b2c254d99a823bb2150494d8eec68ee4a75d0b1d7822d,0x43884ca90648fb1061eb2661ac197fae751a3c576ae942a34c09cab90ac8d912df4743e57eac81b31dd3724148085e22af55e063cc214d5aa8b0fa1731aa2350a1630cc710359754de57c7427d0f0a5d9f23b2a7264e4865,0x4dc8c5141943085522fc495eabd175a8d3b871a5d9c72423f47c8638c2f15039ff316354694c55fc76d90a7d4965d834b0d0ccbb9589f494ea74e49510c510593afd58eabd412133f2b9d0a9521d32cd131fe38a1e59611a,0x3b85d87c0ea1361e660c638c30b5862fe5faba5151741fa3be45c2b58cac5009fe35237c6b06498acbd93aff5072163baf151a8c6619c70db264cf0eb2a2c69708690c4bb95eb3238c1986ba7a3e876c3586567c76811b2c,0x2a04a809bf361c86d0c9dd0e2a1ced8fd1f000e1bae8496899019670f12157e2f04f6858ff8660c51f5f3ae638e54996a834fa714fa0e8916ba4ed0697d254c3faf1472770c21514703c53d1635dc3a615cab6645346a23b,0x1e2c99749978eebf10c1ca2ea1a19a30e50e9e93723938e7146a0670c8b213ea414367fe55c8d58eb18c495550662cee11a876f9cfb0656727dcc20fb1d21ad78ae62e635446869664cbd3da15388cb51d9511fb0ad37c37,0x4849051f16323419986ae75b8a353f27c47681c758d40f00555ca9451c971179552a2b6d131c72c05347ec9990b17d9922d0da3ec313e97ceccd902b11d0be8ff8d36588647c8e95ba3cc3fb3865ac48e41840ce19563961,0x2aa54c3ec8350e8b0cb8d40f0cd17c26c3da798ee0d70d24843301385eba96489b86eac4ff9842d03e8743b95eab853d1c72be35630c3b670bf14188d5829be15a153905356f9db388cbd7323940662c6c86257c7dc36b1b,0x2423e84987e0cb30630b235bab20ef9d92343661bbe7786c190d9f73b471c74ca751ca35438ff1fabf57e2fb3f23ec77b3d5788c51621942e3a86dc2b642b7caa9e632a53c6c3345ce778ed98b204cb50a9f50c8c3ca8950,0x2043aa30b0e5bcafd1c97521af0ddcae839c5d0b095225636c33475678cd1632071f43b47427e4967e4fb91e50e9ed151fb3be7755e1ed38c7d4fa0fb61e76c772834625306ac4364cb74a886b0d418a22b2d3ccabd1ea27,0x2063bddcaf45d2af11b9ce388628768e511ab855f24b3d0728b49532a03f075c4358295d151ec3b65807d0d91a81e187a562c6c192a1dc3907186a867644c851c9e63163aa0eac73ea71ca8af5506b78a7ac60003ed7dada,0x44e7dcf61dd38c3ac3d86c8ff11620c3967ac496fad45a6b192a23039c62c6c86b98b1e578adc59e76ce41501d329e4cc3b658c34aa91a1f83bc3cb224aa6558228e3bc58049bdd51ea1432ad547471c76b0f5de1e033338,0x2c443c3149991721e3cc2d84f04d74a4546e3cc4d87a98b07587adc4848e4a794c1d63503686b02b29d771842221fe55a8f51a3b803b0d4c67204d0133d8655181f72aa19cee9c63163a43daf138ec15630ea982ce5428d5,0x95b29e46c83796c117a2ee2ea5cc7d8ed1b41ac348170060021bace4fa8c5161f52423f47e0d811f1d59db3742a5346f8db65ec858eacb4970757e06d666c316fa834fe9ecff9db316580868d31f4b1a178d95ba8a8778d5,0x39c6c4ca0fa1dd2a63ec4566ecb141a271d404e53b3861a951151df3163c4778d895b10d752af51a92d1e96813624e31c3b5febf1679635c2b2d63ad5298774a686d59c9fc3110d640a4475b216183b51b1da590b19dcb3b,0x1f41e035c978becbd65ac049689d0a98b1f63bd6f2c850c7d4f31a787ac998d3115c2b3d2b9c82a25406c08d000bed5f22f42e7d0ed95f242355992f447658074cd15d4abd86b0c594b04e20ed1b219d6eabd640bf07eabf,0x51a58198ae75b4b65130f17ba53c758e91a8c8164a2b952af4fa0ef9a2cbd65a8546e61046ca58facdcb1878842f6d7a0fd1d0b7543b0d3b529e4ca2a8eeb856f9ff982ccd861db58ca0ce2151472afc8d065476b55162c7,0xfe199992eb5d2a7546a7a43e77597aee596b1d60a393ee36d9dadd57e6243c44d85e8f50140f6628ec6c06b50e5883532363ac710a2372a219e1ead54fa1959c24b454cccff9613e83e46a0d2876711861c51d2b847eb0d,0x97af5d97ac751a90d1d8ed152f9d99a7b436714c4c77462770b98f098722e18b1d38e7107d8eb0d69f4c41842c519622b215bab0434cab58c8590a18a5c23564298b4f457c6a31c5dc1f586a2a2c23c61bb38392192609da,0x5cca312523e430624a794c1f63ac753314fa9ed22a1938a58649b1257a8c4a9be74968e8bacad8630ad74ae059277cef1952e6588788d451a904c42361fab194a1840ca190314c134f0f56ea83388ccd8622c3172ad6d217,0x472738e39652a03683f86a02a04a54c8b89b0f59cb12608bfd6fad159ea3542a3a46c81c6c2c953a3a86d88e0072ad89ae058c82c758e80f104ddcb084f890d1d98f0f6ccd0d195986864e218a29a585639632ab3059db27,0x5fab7d60abf53aa5d3e9ed3bc580a6823626bfd702183cc774e3107004ba547a3b42e7a0353325aa7d0758dd1a50f58eb0d596b1d131df2ea3f06b44546271d8da831b21b432b395f4f0d771840c730defaf12a0199dc951,0x872f75dcabe51aa094027b3ee7d0f51e62163f46cc31854ba96aa273b4718c21751dc3746e2e8592b215fa7e3b21a59d94d49685ca8002856cb17e2af46e3e877c9992ebb9151525f6b751c8d73bab6d63bc35be3b573ae1,0x56ea751b2263f277ce510b0f61e03643d86f07588aee5d2abcfa1842423f47e0ed1b310596afc5d4b2d64a834f68a8a914d20436d90ae15aa9f93d4b76188e4fb9dd2a20096f9f61de1f2229c6388bad0b9c865e1ac32003,0x236468859011f83e07788d0fb30654c9b8caf8578aee5a2b1960a7f4ae9051b22b3f2798ee9dc3b6728e49612423b06c06a02c04c094bd5f2b7565ac045486cc215f2a43e86c8d78eeccd96b21592b1cef9c429eb7d46a85]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (11 * ((x >>> 1) % 32))) % 2048) :: litDecode p q n (x >>> 6)
    else if x % 4 = 1 then ((q >>> (11 * ((x >>> 2) % 64))) % 2048) :: litDecode p q n (x >>> 8)
    else ((x >>> 2) % 2048) :: litDecode p q n (x >>> 13)
def learnedList (i : Nat) := litDecode (litA.getD (i / 256) 0) (litB.getD (i / 256) 0) 33 (litRead i)
def litList (i : Nat) := if i < 6504 then geoInput i else learnedList (i-6504)
def db (i : Nat) := litList i

/-- Incidence columns and binary digits of the initial clause lengths.
The recovered trace is a search aid. Every antecedent is checked by `W93Rup.run`. -/
def recoveryIndex : Array Nat × Array Nat := Id.run do
  let mut occ := Array.replicate 1241 0
  let mut planes := Array.replicate 6 0
  for i in [:17508] do
    let bit := (1 : Nat) <<< i
    let row := db i
    for lit in row do
      occ := occ.modify lit (fun old => old ||| bit)
    for pos in [:6] do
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
  for pos in [:6] do
    let old := planes.getD pos 0
    planes := planes.set! pos (old ^^^ borrow)
    borrow := differenceBits borrow old
  return ⟨differenceBits state.allowed (occ.getD (opp lit) 0),
    state.falsified ||| ((1 : Nat) <<< lit), planes⟩

def recoverHints (occ : Array Nat) : Nat → SearchMask → List Nat
  | 0, _ => []
  | fuel + 1, state =>
    let candidates := ((List.range (6-1)).foldl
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
  recoverHints matrix.1 1241 state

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
def slice6504 : PLift (Slice 6504 6536) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6536 : PLift (Slice 6536 6568) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6568 : PLift (Slice 6568 6600) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6600 : PLift (Slice 6600 6632) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6632 : PLift (Slice 6632 6664) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6664 : PLift (Slice 6664 6696) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6696 : PLift (Slice 6696 6728) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6728 : PLift (Slice 6728 6760) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6760 : PLift (Slice 6760 6792) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6792 : PLift (Slice 6792 6824) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6824 : PLift (Slice 6824 6856) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6856 : PLift (Slice 6856 6888) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6888 : PLift (Slice 6888 6920) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6920 : PLift (Slice 6920 6952) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6952 : PLift (Slice 6952 6984) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6984 : PLift (Slice 6984 7016) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7016 : PLift (Slice 7016 7048) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7048 : PLift (Slice 7048 7080) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7080 : PLift (Slice 7080 7112) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7112 : PLift (Slice 7112 7144) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7144 : PLift (Slice 7144 7176) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7176 : PLift (Slice 7176 7208) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7208 : PLift (Slice 7208 7240) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7240 : PLift (Slice 7240 7272) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7272 : PLift (Slice 7272 7304) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7304 : PLift (Slice 7304 7336) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7336 : PLift (Slice 7336 7368) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7368 : PLift (Slice 7368 7400) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7400 : PLift (Slice 7400 7432) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7432 : PLift (Slice 7432 7464) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7464 : PLift (Slice 7464 7496) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7496 : PLift (Slice 7496 7528) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7528 : PLift (Slice 7528 7560) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7560 : PLift (Slice 7560 7592) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7592 : PLift (Slice 7592 7624) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7624 : PLift (Slice 7624 7656) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7656 : PLift (Slice 7656 7688) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7688 : PLift (Slice 7688 7720) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7720 : PLift (Slice 7720 7752) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7752 : PLift (Slice 7752 7784) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7784 : PLift (Slice 7784 7816) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7816 : PLift (Slice 7816 7848) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7848 : PLift (Slice 7848 7880) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7880 : PLift (Slice 7880 7912) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7912 : PLift (Slice 7912 7944) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7944 : PLift (Slice 7944 7976) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7976 : PLift (Slice 7976 8008) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8008 : PLift (Slice 8008 8040) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8040 : PLift (Slice 8040 8072) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8072 : PLift (Slice 8072 8104) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8104 : PLift (Slice 8104 8136) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8136 : PLift (Slice 8136 8168) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8168 : PLift (Slice 8168 8200) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8200 : PLift (Slice 8200 8232) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8232 : PLift (Slice 8232 8264) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8264 : PLift (Slice 8264 8296) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8296 : PLift (Slice 8296 8328) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8328 : PLift (Slice 8328 8360) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8360 : PLift (Slice 8360 8392) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8392 : PLift (Slice 8392 8424) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8424 : PLift (Slice 8424 8456) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8456 : PLift (Slice 8456 8488) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8488 : PLift (Slice 8488 8520) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8520 : PLift (Slice 8520 8552) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8552 : PLift (Slice 8552 8584) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8584 : PLift (Slice 8584 8616) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8616 : PLift (Slice 8616 8648) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8648 : PLift (Slice 8648 8680) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8680 : PLift (Slice 8680 8712) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8712 : PLift (Slice 8712 8744) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8744 : PLift (Slice 8744 8776) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8776 : PLift (Slice 8776 8808) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8808 : PLift (Slice 8808 8840) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8840 : PLift (Slice 8840 8872) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8872 : PLift (Slice 8872 8904) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8904 : PLift (Slice 8904 8936) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8936 : PLift (Slice 8936 8968) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8968 : PLift (Slice 8968 9000) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9000 : PLift (Slice 9000 9032) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9032 : PLift (Slice 9032 9064) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9064 : PLift (Slice 9064 9096) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9096 : PLift (Slice 9096 9128) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9128 : PLift (Slice 9128 9160) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9160 : PLift (Slice 9160 9192) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9192 : PLift (Slice 9192 9224) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9224 : PLift (Slice 9224 9256) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9256 : PLift (Slice 9256 9288) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9288 : PLift (Slice 9288 9320) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9320 : PLift (Slice 9320 9352) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9352 : PLift (Slice 9352 9384) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9384 : PLift (Slice 9384 9416) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9416 : PLift (Slice 9416 9448) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9448 : PLift (Slice 9448 9480) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9480 : PLift (Slice 9480 9512) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9512 : PLift (Slice 9512 9544) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9544 : PLift (Slice 9544 9576) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9576 : PLift (Slice 9576 9608) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9608 : PLift (Slice 9608 9640) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9640 : PLift (Slice 9640 9672) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9672 : PLift (Slice 9672 9704) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9704 : PLift (Slice 9704 9736) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9736 : PLift (Slice 9736 9768) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9768 : PLift (Slice 9768 9800) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9800 : PLift (Slice 9800 9832) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9832 : PLift (Slice 9832 9864) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9864 : PLift (Slice 9864 9896) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9896 : PLift (Slice 9896 9928) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9928 : PLift (Slice 9928 9960) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9960 : PLift (Slice 9960 9992) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9992 : PLift (Slice 9992 10024) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10024 : PLift (Slice 10024 10056) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10056 : PLift (Slice 10056 10088) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10088 : PLift (Slice 10088 10120) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10120 : PLift (Slice 10120 10152) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10152 : PLift (Slice 10152 10184) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10184 : PLift (Slice 10184 10216) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10216 : PLift (Slice 10216 10248) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10248 : PLift (Slice 10248 10280) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10280 : PLift (Slice 10280 10312) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10312 : PLift (Slice 10312 10344) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10344 : PLift (Slice 10344 10376) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10376 : PLift (Slice 10376 10408) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10408 : PLift (Slice 10408 10440) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10440 : PLift (Slice 10440 10472) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10472 : PLift (Slice 10472 10504) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10504 : PLift (Slice 10504 10536) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10536 : PLift (Slice 10536 10568) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10568 : PLift (Slice 10568 10600) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10600 : PLift (Slice 10600 10632) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10632 : PLift (Slice 10632 10664) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10664 : PLift (Slice 10664 10696) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10696 : PLift (Slice 10696 10728) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10728 : PLift (Slice 10728 10760) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10760 : PLift (Slice 10760 10792) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10792 : PLift (Slice 10792 10824) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10824 : PLift (Slice 10824 10856) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10856 : PLift (Slice 10856 10888) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10888 : PLift (Slice 10888 10920) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10920 : PLift (Slice 10920 10952) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10952 : PLift (Slice 10952 10984) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10984 : PLift (Slice 10984 11016) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11016 : PLift (Slice 11016 11048) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11048 : PLift (Slice 11048 11080) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11080 : PLift (Slice 11080 11112) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11112 : PLift (Slice 11112 11144) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11144 : PLift (Slice 11144 11176) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11176 : PLift (Slice 11176 11208) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11208 : PLift (Slice 11208 11240) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11240 : PLift (Slice 11240 11272) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11272 : PLift (Slice 11272 11304) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11304 : PLift (Slice 11304 11336) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11336 : PLift (Slice 11336 11368) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11368 : PLift (Slice 11368 11400) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11400 : PLift (Slice 11400 11432) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11432 : PLift (Slice 11432 11464) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11464 : PLift (Slice 11464 11496) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11496 : PLift (Slice 11496 11528) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11528 : PLift (Slice 11528 11560) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11560 : PLift (Slice 11560 11592) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11592 : PLift (Slice 11592 11624) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11624 : PLift (Slice 11624 11656) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11656 : PLift (Slice 11656 11688) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11688 : PLift (Slice 11688 11720) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11720 : PLift (Slice 11720 11752) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11752 : PLift (Slice 11752 11784) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11784 : PLift (Slice 11784 11816) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11816 : PLift (Slice 11816 11848) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11848 : PLift (Slice 11848 11880) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11880 : PLift (Slice 11880 11912) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11912 : PLift (Slice 11912 11944) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11944 : PLift (Slice 11944 11976) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11976 : PLift (Slice 11976 12008) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12008 : PLift (Slice 12008 12040) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12040 : PLift (Slice 12040 12072) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12072 : PLift (Slice 12072 12104) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12104 : PLift (Slice 12104 12136) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12136 : PLift (Slice 12136 12168) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12168 : PLift (Slice 12168 12200) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12200 : PLift (Slice 12200 12232) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12232 : PLift (Slice 12232 12264) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12264 : PLift (Slice 12264 12296) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12296 : PLift (Slice 12296 12328) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12328 : PLift (Slice 12328 12360) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12360 : PLift (Slice 12360 12392) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12392 : PLift (Slice 12392 12424) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12424 : PLift (Slice 12424 12456) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12456 : PLift (Slice 12456 12488) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12488 : PLift (Slice 12488 12520) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12520 : PLift (Slice 12520 12552) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12552 : PLift (Slice 12552 12584) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12584 : PLift (Slice 12584 12616) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12616 : PLift (Slice 12616 12648) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12648 : PLift (Slice 12648 12680) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12680 : PLift (Slice 12680 12712) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12712 : PLift (Slice 12712 12744) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12744 : PLift (Slice 12744 12776) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12776 : PLift (Slice 12776 12808) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12808 : PLift (Slice 12808 12840) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12840 : PLift (Slice 12840 12872) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12872 : PLift (Slice 12872 12904) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12904 : PLift (Slice 12904 12936) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12936 : PLift (Slice 12936 12968) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12968 : PLift (Slice 12968 13000) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13000 : PLift (Slice 13000 13032) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13032 : PLift (Slice 13032 13064) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13064 : PLift (Slice 13064 13096) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13096 : PLift (Slice 13096 13128) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13128 : PLift (Slice 13128 13160) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13160 : PLift (Slice 13160 13192) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13192 : PLift (Slice 13192 13224) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13224 : PLift (Slice 13224 13256) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13256 : PLift (Slice 13256 13288) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13288 : PLift (Slice 13288 13320) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13320 : PLift (Slice 13320 13352) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13352 : PLift (Slice 13352 13384) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13384 : PLift (Slice 13384 13416) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13416 : PLift (Slice 13416 13448) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13448 : PLift (Slice 13448 13480) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13480 : PLift (Slice 13480 13512) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13512 : PLift (Slice 13512 13544) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13544 : PLift (Slice 13544 13576) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13576 : PLift (Slice 13576 13608) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13608 : PLift (Slice 13608 13640) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13640 : PLift (Slice 13640 13672) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13672 : PLift (Slice 13672 13704) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13704 : PLift (Slice 13704 13736) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13736 : PLift (Slice 13736 13768) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13768 : PLift (Slice 13768 13800) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13800 : PLift (Slice 13800 13832) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13832 : PLift (Slice 13832 13864) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13864 : PLift (Slice 13864 13896) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13896 : PLift (Slice 13896 13928) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13928 : PLift (Slice 13928 13960) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13960 : PLift (Slice 13960 13992) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13992 : PLift (Slice 13992 14024) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14024 : PLift (Slice 14024 14056) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14056 : PLift (Slice 14056 14088) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14088 : PLift (Slice 14088 14120) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14120 : PLift (Slice 14120 14152) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14152 : PLift (Slice 14152 14184) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14184 : PLift (Slice 14184 14216) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14216 : PLift (Slice 14216 14248) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14248 : PLift (Slice 14248 14280) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14280 : PLift (Slice 14280 14312) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14312 : PLift (Slice 14312 14344) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14344 : PLift (Slice 14344 14376) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14376 : PLift (Slice 14376 14408) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14408 : PLift (Slice 14408 14440) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14440 : PLift (Slice 14440 14472) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14472 : PLift (Slice 14472 14504) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14504 : PLift (Slice 14504 14536) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14536 : PLift (Slice 14536 14568) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14568 : PLift (Slice 14568 14600) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14600 : PLift (Slice 14600 14632) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14632 : PLift (Slice 14632 14664) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14664 : PLift (Slice 14664 14696) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14696 : PLift (Slice 14696 14728) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14728 : PLift (Slice 14728 14760) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14760 : PLift (Slice 14760 14792) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14792 : PLift (Slice 14792 14824) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14824 : PLift (Slice 14824 14856) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14856 : PLift (Slice 14856 14888) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14888 : PLift (Slice 14888 14920) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14920 : PLift (Slice 14920 14952) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14952 : PLift (Slice 14952 14984) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14984 : PLift (Slice 14984 15016) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15016 : PLift (Slice 15016 15048) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15048 : PLift (Slice 15048 15080) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15080 : PLift (Slice 15080 15112) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15112 : PLift (Slice 15112 15144) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15144 : PLift (Slice 15144 15176) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15176 : PLift (Slice 15176 15208) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15208 : PLift (Slice 15208 15240) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15240 : PLift (Slice 15240 15272) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15272 : PLift (Slice 15272 15304) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15304 : PLift (Slice 15304 15336) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15336 : PLift (Slice 15336 15368) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15368 : PLift (Slice 15368 15400) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15400 : PLift (Slice 15400 15432) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15432 : PLift (Slice 15432 15464) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15464 : PLift (Slice 15464 15496) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15496 : PLift (Slice 15496 15528) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15528 : PLift (Slice 15528 15560) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15560 : PLift (Slice 15560 15592) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15592 : PLift (Slice 15592 15624) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15624 : PLift (Slice 15624 15656) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15656 : PLift (Slice 15656 15688) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15688 : PLift (Slice 15688 15720) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15720 : PLift (Slice 15720 15752) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15752 : PLift (Slice 15752 15784) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15784 : PLift (Slice 15784 15816) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15816 : PLift (Slice 15816 15848) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15848 : PLift (Slice 15848 15880) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15880 : PLift (Slice 15880 15912) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15912 : PLift (Slice 15912 15944) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15944 : PLift (Slice 15944 15976) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15976 : PLift (Slice 15976 16008) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16008 : PLift (Slice 16008 16040) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16040 : PLift (Slice 16040 16072) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16072 : PLift (Slice 16072 16104) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16104 : PLift (Slice 16104 16136) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16136 : PLift (Slice 16136 16168) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16168 : PLift (Slice 16168 16200) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16200 : PLift (Slice 16200 16232) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16232 : PLift (Slice 16232 16264) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16264 : PLift (Slice 16264 16296) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16296 : PLift (Slice 16296 16328) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16328 : PLift (Slice 16328 16360) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16360 : PLift (Slice 16360 16392) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16392 : PLift (Slice 16392 16424) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16424 : PLift (Slice 16424 16456) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16456 : PLift (Slice 16456 16488) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16488 : PLift (Slice 16488 16520) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16520 : PLift (Slice 16520 16552) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16552 : PLift (Slice 16552 16584) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16584 : PLift (Slice 16584 16616) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16616 : PLift (Slice 16616 16648) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16648 : PLift (Slice 16648 16680) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16680 : PLift (Slice 16680 16712) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16712 : PLift (Slice 16712 16744) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16744 : PLift (Slice 16744 16776) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16776 : PLift (Slice 16776 16808) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16808 : PLift (Slice 16808 16840) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16840 : PLift (Slice 16840 16872) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16872 : PLift (Slice 16872 16904) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16904 : PLift (Slice 16904 16936) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16936 : PLift (Slice 16936 16968) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice16968 : PLift (Slice 16968 17000) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17000 : PLift (Slice 17000 17032) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17032 : PLift (Slice 17032 17064) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17064 : PLift (Slice 17064 17096) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17096 : PLift (Slice 17096 17128) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17128 : PLift (Slice 17128 17160) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17160 : PLift (Slice 17160 17192) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17192 : PLift (Slice 17192 17224) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17224 : PLift (Slice 17224 17256) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17256 : PLift (Slice 17256 17288) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17288 : PLift (Slice 17288 17320) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17320 : PLift (Slice 17320 17352) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17352 : PLift (Slice 17352 17384) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17384 : PLift (Slice 17384 17416) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17416 : PLift (Slice 17416 17448) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17448 : PLift (Slice 17448 17480) := ⟨sliceOfCheck (n := 32) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice17480 : PLift (Slice 17480 17508) := ⟨sliceOfCheck (n := 28) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 6504 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 17507) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice6504.down slice6536.down) (joinSlices slice6568.down (joinSlices slice6600.down slice6632.down))) (joinSlices (joinSlices slice6664.down slice6696.down) (joinSlices slice6728.down (joinSlices slice6760.down slice6792.down)))) (joinSlices (joinSlices (joinSlices slice6824.down slice6856.down) (joinSlices slice6888.down (joinSlices slice6920.down slice6952.down))) (joinSlices (joinSlices slice6984.down (joinSlices slice7016.down slice7048.down)) (joinSlices slice7080.down (joinSlices slice7112.down slice7144.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice7176.down slice7208.down) (joinSlices slice7240.down (joinSlices slice7272.down slice7304.down))) (joinSlices (joinSlices slice7336.down (joinSlices slice7368.down slice7400.down)) (joinSlices slice7432.down (joinSlices slice7464.down slice7496.down)))) (joinSlices (joinSlices (joinSlices slice7528.down slice7560.down) (joinSlices slice7592.down (joinSlices slice7624.down slice7656.down))) (joinSlices (joinSlices slice7688.down (joinSlices slice7720.down slice7752.down)) (joinSlices slice7784.down (joinSlices slice7816.down slice7848.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice7880.down slice7912.down) (joinSlices slice7944.down (joinSlices slice7976.down slice8008.down))) (joinSlices (joinSlices slice8040.down slice8072.down) (joinSlices slice8104.down (joinSlices slice8136.down slice8168.down)))) (joinSlices (joinSlices (joinSlices slice8200.down slice8232.down) (joinSlices slice8264.down (joinSlices slice8296.down slice8328.down))) (joinSlices (joinSlices slice8360.down (joinSlices slice8392.down slice8424.down)) (joinSlices slice8456.down (joinSlices slice8488.down slice8520.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice8552.down slice8584.down) (joinSlices slice8616.down (joinSlices slice8648.down slice8680.down))) (joinSlices (joinSlices slice8712.down (joinSlices slice8744.down slice8776.down)) (joinSlices slice8808.down (joinSlices slice8840.down slice8872.down)))) (joinSlices (joinSlices (joinSlices slice8904.down slice8936.down) (joinSlices slice8968.down (joinSlices slice9000.down slice9032.down))) (joinSlices (joinSlices slice9064.down (joinSlices slice9096.down slice9128.down)) (joinSlices slice9160.down (joinSlices slice9192.down slice9224.down))))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice9256.down slice9288.down) (joinSlices slice9320.down (joinSlices slice9352.down slice9384.down))) (joinSlices (joinSlices slice9416.down slice9448.down) (joinSlices slice9480.down (joinSlices slice9512.down slice9544.down)))) (joinSlices (joinSlices (joinSlices slice9576.down slice9608.down) (joinSlices slice9640.down (joinSlices slice9672.down slice9704.down))) (joinSlices (joinSlices slice9736.down (joinSlices slice9768.down slice9800.down)) (joinSlices slice9832.down (joinSlices slice9864.down slice9896.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice9928.down slice9960.down) (joinSlices slice9992.down (joinSlices slice10024.down slice10056.down))) (joinSlices (joinSlices slice10088.down (joinSlices slice10120.down slice10152.down)) (joinSlices slice10184.down (joinSlices slice10216.down slice10248.down)))) (joinSlices (joinSlices (joinSlices slice10280.down slice10312.down) (joinSlices slice10344.down (joinSlices slice10376.down slice10408.down))) (joinSlices (joinSlices slice10440.down (joinSlices slice10472.down slice10504.down)) (joinSlices slice10536.down (joinSlices slice10568.down slice10600.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice10632.down slice10664.down) (joinSlices slice10696.down (joinSlices slice10728.down slice10760.down))) (joinSlices (joinSlices slice10792.down slice10824.down) (joinSlices slice10856.down (joinSlices slice10888.down slice10920.down)))) (joinSlices (joinSlices (joinSlices slice10952.down slice10984.down) (joinSlices slice11016.down (joinSlices slice11048.down slice11080.down))) (joinSlices (joinSlices slice11112.down (joinSlices slice11144.down slice11176.down)) (joinSlices slice11208.down (joinSlices slice11240.down slice11272.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice11304.down slice11336.down) (joinSlices slice11368.down (joinSlices slice11400.down slice11432.down))) (joinSlices (joinSlices slice11464.down (joinSlices slice11496.down slice11528.down)) (joinSlices slice11560.down (joinSlices slice11592.down slice11624.down)))) (joinSlices (joinSlices (joinSlices slice11656.down slice11688.down) (joinSlices slice11720.down (joinSlices slice11752.down slice11784.down))) (joinSlices (joinSlices slice11816.down (joinSlices slice11848.down slice11880.down)) (joinSlices slice11912.down (joinSlices slice11944.down slice11976.down)))))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice12008.down slice12040.down) (joinSlices slice12072.down (joinSlices slice12104.down slice12136.down))) (joinSlices (joinSlices slice12168.down slice12200.down) (joinSlices slice12232.down (joinSlices slice12264.down slice12296.down)))) (joinSlices (joinSlices (joinSlices slice12328.down slice12360.down) (joinSlices slice12392.down (joinSlices slice12424.down slice12456.down))) (joinSlices (joinSlices slice12488.down (joinSlices slice12520.down slice12552.down)) (joinSlices slice12584.down (joinSlices slice12616.down slice12648.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice12680.down slice12712.down) (joinSlices slice12744.down (joinSlices slice12776.down slice12808.down))) (joinSlices (joinSlices slice12840.down (joinSlices slice12872.down slice12904.down)) (joinSlices slice12936.down (joinSlices slice12968.down slice13000.down)))) (joinSlices (joinSlices (joinSlices slice13032.down slice13064.down) (joinSlices slice13096.down (joinSlices slice13128.down slice13160.down))) (joinSlices (joinSlices slice13192.down (joinSlices slice13224.down slice13256.down)) (joinSlices slice13288.down (joinSlices slice13320.down slice13352.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice13384.down slice13416.down) (joinSlices slice13448.down (joinSlices slice13480.down slice13512.down))) (joinSlices (joinSlices slice13544.down slice13576.down) (joinSlices slice13608.down (joinSlices slice13640.down slice13672.down)))) (joinSlices (joinSlices (joinSlices slice13704.down slice13736.down) (joinSlices slice13768.down (joinSlices slice13800.down slice13832.down))) (joinSlices (joinSlices slice13864.down (joinSlices slice13896.down slice13928.down)) (joinSlices slice13960.down (joinSlices slice13992.down slice14024.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice14056.down slice14088.down) (joinSlices slice14120.down (joinSlices slice14152.down slice14184.down))) (joinSlices (joinSlices slice14216.down (joinSlices slice14248.down slice14280.down)) (joinSlices slice14312.down (joinSlices slice14344.down slice14376.down)))) (joinSlices (joinSlices (joinSlices slice14408.down slice14440.down) (joinSlices slice14472.down (joinSlices slice14504.down slice14536.down))) (joinSlices (joinSlices slice14568.down (joinSlices slice14600.down slice14632.down)) (joinSlices slice14664.down (joinSlices slice14696.down slice14728.down))))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice14760.down slice14792.down) (joinSlices slice14824.down (joinSlices slice14856.down slice14888.down))) (joinSlices (joinSlices slice14920.down slice14952.down) (joinSlices slice14984.down (joinSlices slice15016.down slice15048.down)))) (joinSlices (joinSlices (joinSlices slice15080.down slice15112.down) (joinSlices slice15144.down (joinSlices slice15176.down slice15208.down))) (joinSlices (joinSlices slice15240.down (joinSlices slice15272.down slice15304.down)) (joinSlices slice15336.down (joinSlices slice15368.down slice15400.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice15432.down slice15464.down) (joinSlices slice15496.down (joinSlices slice15528.down slice15560.down))) (joinSlices (joinSlices slice15592.down (joinSlices slice15624.down slice15656.down)) (joinSlices slice15688.down (joinSlices slice15720.down slice15752.down)))) (joinSlices (joinSlices (joinSlices slice15784.down slice15816.down) (joinSlices slice15848.down (joinSlices slice15880.down slice15912.down))) (joinSlices (joinSlices slice15944.down (joinSlices slice15976.down slice16008.down)) (joinSlices slice16040.down (joinSlices slice16072.down slice16104.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice16136.down slice16168.down) (joinSlices slice16200.down (joinSlices slice16232.down slice16264.down))) (joinSlices (joinSlices slice16296.down slice16328.down) (joinSlices slice16360.down (joinSlices slice16392.down slice16424.down)))) (joinSlices (joinSlices (joinSlices slice16456.down slice16488.down) (joinSlices slice16520.down (joinSlices slice16552.down slice16584.down))) (joinSlices (joinSlices slice16616.down (joinSlices slice16648.down slice16680.down)) (joinSlices slice16712.down (joinSlices slice16744.down slice16776.down))))) (joinSlices (joinSlices (joinSlices (joinSlices slice16808.down slice16840.down) (joinSlices slice16872.down (joinSlices slice16904.down slice16936.down))) (joinSlices (joinSlices slice16968.down (joinSlices slice17000.down slice17032.down)) (joinSlices slice17064.down (joinSlices slice17096.down slice17128.down)))) (joinSlices (joinSlices (joinSlices slice17160.down slice17192.down) (joinSlices slice17224.down (joinSlices slice17256.down slice17288.down))) (joinSlices (joinSlices slice17320.down (joinSlices slice17352.down slice17384.down)) (joinSlices slice17416.down (joinSlices slice17448.down slice17480.down))))))))) i lo (by omega)) 17507 (by decide)
  have he : db 17507 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof


namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,22,23,26,27,28,35,36,37,38,39,42,43,44,52,53,54,55,56,57,58,59,60,69,70,71,86,87,88,89,90,91,92,103,104,107,108,120,121,122,123,124,137,139,171,188,291,292,293,294,295,296,297,298,299,300,301,308,309,310,311,312,313,314,315,316,317,325,326,327,328,329,330,342,343,344,345,346,347,348,349,359,360,361,362,363,364,365,376,377,378,379,380,381,393,395,410,427,429,444,445,461,564,565,566,567,568,569,570,571,572,573,574,581,582,583,584,585,586,587,588,598,599,600,601,602,603,604,605,606,615,616,617,618,619,620,621,622,632,633,634,635,636,637,638,649,650,651,652,666,667,668,683,684,685,686,700,701,702,717,718,734,837,838,839,840,841,842,843,844,845,846,854,855,856,857,858,859,860,861,862,863,871,872,873,874,875,876,877,878,879,888,889,890,891,892,893,894,895,905,906,907,908,909,922,923,924,925,939,940,941,942,943,956,957,958,959,973,974,975,990,991,1007,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1127,1128,1129,1130,1131,1132,1133,1144,1145,1146,1147,1148,1149,1150,1161,1162,1163,1164,1165,1178,1179,1180,1181,1195,1196,1197,1198,1212,1213,1229,1383,1384,1385,1386,1387,1388,1389,1390,1391,1400,1401,1402,1403,1404,1405,1406,1407,1417,1418,1419,1420,1421,1434,1435,1436,1437,1438,1451,1452,1453,1454,1455,1468,1469,1470,1471,1485,1486,1487,1502,1503,1519,1656,1657,1658,1659,1660,1661,1662,1663,1673,1674,1675,1676,1677,1690,1691,1692,1693,1694,1707,1708,1709,1710,1724,1725,1726,1727,1741,1742,1743,1758,1759,1775,1929,1930,1931,1932,1933,1946,1947,1948,1949,1950,1963,1964,1965,1966,1967,1980,1981,1982,1983,1997,1998,1999,2014,2015,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2236,2237,2238,2253,2254,2270,2475,2476,2477,2478,2479,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2767,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4357,4358,4359,4360,4361,4362,4363,4364,4374,4375,4376,4377,4378,4379,4380,4381,4391,4392,4393,4394,4395,4396,4397,4398,4408,4409,4410,4411,4412,4413,4414,4415,4426,4427,4428,4429,4430,4431,4443,4444,4445,4446,4447,4461,4462,4463,4476,4477,4478,4479,4511,4527,4613,4614,4615,4616,4617,4618,4630,4631,4632,4633,4634,4635,4647,4648,4649,4650,4651,4652,4653,4664,4665,4666,4667,4668,4669,4682,4683,4684,4685,4686,4699,4700,4701,4702,4703,4715,4716,4717,4718,4719,4732,4733,4734,4735,4749,4750,4751,4766,4767,4783,4869,4870,4871,4872,4873,4874,4886,4887,4888,4889,4890,4891,4903,4904,4905,4906,4907,4908,4909,4920,4921,4922,4923,4924,4925,4938,4939,4940,4941,4942,4955,4956,4957,4958,4959,4971,4972,4973,4974,4975,4988,4989,4990,4991,5005,5006,5007,5022,5023,5039,5125,5126,5127,5128,5129,5130,5131,5132,5142,5143,5144,5145,5146,5147,5148,5149,5159,5160,5161,5162,5163,5164,5165,5166,5176,5177,5178,5179,5180,5181,5182,5183,5194,5195,5196,5197,5198,5199,5211,5212,5213,5214,5215,5229,5230,5231,5244,5245,5246,5247,5279,5295]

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
  ((6,8,9),true),((3,4,5),false),((10,11,12),true),((7,9,10),false)]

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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source0 : PLift (SourceSlice 0 80) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source80 : PLift (SourceSlice 80 160) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source160 : PLift (SourceSlice 160 240) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source240 : PLift (SourceSlice 240 320) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source320 : PLift (SourceSlice 320 400) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source400 : PLift (SourceSlice 400 480) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source480 : PLift (SourceSlice 480 560) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source560 : PLift (SourceSlice 560 640) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source640 : PLift (SourceSlice 640 720) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source720 : PLift (SourceSlice 720 800) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source800 : PLift (SourceSlice 800 880) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source880 : PLift (SourceSlice 880 960) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source960 : PLift (SourceSlice 960 1040) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1040 : PLift (SourceSlice 1040 1120) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1120 : PLift (SourceSlice 1120 1200) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1200 : PLift (SourceSlice 1200 1280) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1280 : PLift (SourceSlice 1280 1360) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1360 : PLift (SourceSlice 1360 1440) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1440 : PLift (SourceSlice 1440 1520) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1520 : PLift (SourceSlice 1520 1600) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1600 : PLift (SourceSlice 1600 1680) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1680 : PLift (SourceSlice 1680 1760) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1760 : PLift (SourceSlice 1760 1840) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1840 : PLift (SourceSlice 1840 1920) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source1920 : PLift (SourceSlice 1920 2000) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2000 : PLift (SourceSlice 2000 2080) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2080 : PLift (SourceSlice 2080 2160) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2160 : PLift (SourceSlice 2160 2240) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2240 : PLift (SourceSlice 2240 2320) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2320 : PLift (SourceSlice 2320 2400) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2400 : PLift (SourceSlice 2400 2480) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2480 : PLift (SourceSlice 2480 2560) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2560 : PLift (SourceSlice 2560 2640) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2640 : PLift (SourceSlice 2640 2720) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2720 : PLift (SourceSlice 2720 2800) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2800 : PLift (SourceSlice 2800 2880) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2880 : PLift (SourceSlice 2880 2960) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source2960 : PLift (SourceSlice 2960 3040) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3040 : PLift (SourceSlice 3040 3120) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3120 : PLift (SourceSlice 3120 3200) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3200 : PLift (SourceSlice 3200 3280) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3280 : PLift (SourceSlice 3280 3360) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3360 : PLift (SourceSlice 3360 3440) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3440 : PLift (SourceSlice 3440 3520) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3520 : PLift (SourceSlice 3520 3600) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3600 : PLift (SourceSlice 3600 3680) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3680 : PLift (SourceSlice 3680 3760) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3760 : PLift (SourceSlice 3760 3840) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3840 : PLift (SourceSlice 3840 3920) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source3920 : PLift (SourceSlice 3920 4000) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4000 : PLift (SourceSlice 4000 4080) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4080 : PLift (SourceSlice 4080 4160) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4160 : PLift (SourceSlice 4160 4240) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4240 : PLift (SourceSlice 4240 4320) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4320 : PLift (SourceSlice 4320 4400) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4400 : PLift (SourceSlice 4400 4480) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4480 : PLift (SourceSlice 4480 4560) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4560 : PLift (SourceSlice 4560 4640) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4640 : PLift (SourceSlice 4640 4720) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4720 : PLift (SourceSlice 4720 4800) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4800 : PLift (SourceSlice 4800 4880) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4880 : PLift (SourceSlice 4880 4960) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source4960 : PLift (SourceSlice 4960 5040) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5040 : PLift (SourceSlice 5040 5120) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5120 : PLift (SourceSlice 5120 5200) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5200 : PLift (SourceSlice 5200 5280) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5280 : PLift (SourceSlice 5280 5360) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5360 : PLift (SourceSlice 5360 5440) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5440 : PLift (SourceSlice 5440 5520) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5520 : PLift (SourceSlice 5520 5600) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5600 : PLift (SourceSlice 5600 5680) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5680 : PLift (SourceSlice 5680 5760) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5760 : PLift (SourceSlice 5760 5840) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5840 : PLift (SourceSlice 5840 5920) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source5920 : PLift (SourceSlice 5920 6000) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6000 : PLift (SourceSlice 6000 6080) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6080 : PLift (SourceSlice 6080 6160) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6160 : PLift (SourceSlice 6160 6240) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6240 : PLift (SourceSlice 6240 6320) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6320 : PLift (SourceSlice 6320 6400) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6400 : PLift (SourceSlice 6400 6480) := ⟨sourceChecked (n := 80) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def source6480 : PLift (SourceSlice 6480 6504) := ⟨sourceChecked (n := 24) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source80.down) (sourceJoin source160.down (sourceJoin source240.down source320.down))) (sourceJoin (sourceJoin source400.down source480.down) (sourceJoin source560.down (sourceJoin source640.down source720.down)))) (sourceJoin (sourceJoin (sourceJoin source800.down source880.down) (sourceJoin source960.down (sourceJoin source1040.down source1120.down))) (sourceJoin (sourceJoin source1200.down source1280.down) (sourceJoin source1360.down (sourceJoin source1440.down source1520.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source1600.down source1680.down) (sourceJoin source1760.down (sourceJoin source1840.down source1920.down))) (sourceJoin (sourceJoin source2000.down source2080.down) (sourceJoin source2160.down (sourceJoin source2240.down source2320.down)))) (sourceJoin (sourceJoin (sourceJoin source2400.down source2480.down) (sourceJoin source2560.down (sourceJoin source2640.down source2720.down))) (sourceJoin (sourceJoin source2800.down (sourceJoin source2880.down source2960.down)) (sourceJoin source3040.down (sourceJoin source3120.down source3200.down)))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source3280.down source3360.down) (sourceJoin source3440.down (sourceJoin source3520.down source3600.down))) (sourceJoin (sourceJoin source3680.down source3760.down) (sourceJoin source3840.down (sourceJoin source3920.down source4000.down)))) (sourceJoin (sourceJoin (sourceJoin source4080.down source4160.down) (sourceJoin source4240.down (sourceJoin source4320.down source4400.down))) (sourceJoin (sourceJoin source4480.down source4560.down) (sourceJoin source4640.down (sourceJoin source4720.down source4800.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source4880.down source4960.down) (sourceJoin source5040.down (sourceJoin source5120.down source5200.down))) (sourceJoin (sourceJoin source5280.down source5360.down) (sourceJoin source5440.down (sourceJoin source5520.down source5600.down)))) (sourceJoin (sourceJoin (sourceJoin source5680.down source5760.down) (sourceJoin source5840.down (sourceJoin source5920.down source6000.down))) (sourceJoin (sourceJoin source6080.down (sourceJoin source6160.down source6240.down)) (sourceJoin source6320.down (sourceJoin source6400.down source6480.down))))))) i (Nat.zero_le i) hi)
end W93Geom
-- Append after the W40Coloring definitions and the canonical reduction import.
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

theorem semanticToH2
    (solve : ∀ g : Coloring, Packet g →
      g 6 7 8 = true → g 7 8 9 = false → g 6 7 9 = true → g 6 8 9 = true →
      g 3 4 5 = false → g 10 11 12 = true → g 7 9 10 = false → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 := by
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 := by
  apply W93Bridge.semanticToH2
  intro h hp h0 h1 h2 h3 h4 h5 h6
  apply W93Geom.finiteOutcome h hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
