import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1
import Mathlib

/-! Credit: @tharunekam. Finite H1 of @paulogeyer's reduction (upstream PR 168722).
   The abstract 17-point theorem is due to Szekeres and Peters (2006). This is a kernel
   certificate for the specified 16-point step. The geometric clause rules are reused
   from W40. This W140 proof uses the W93 replay and geometric bridge with a new trace. -/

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
def lit0 : Array Nat := #[437644,265612,322082,1049932,322210,339468,1333538,282124,297250,1118540,444066,274060,288418,273164,288674,421666,304908,306060,1351564,142459980,1367592,1105448,1530166,4407652,1384104,1875624,1545910,1892150,35845928,35880872,143444342,462500,1924772,1433400,35995448,1775396,36108068,36257594,199756506,1234714,36370202,1466266,36405146,145736794,36566844,4487610415,4718297143,4357781,147979925,592908693,765599815,19023405127,6312469,5194090,5194066,1989418,7888405,596836629,8013418,597400853,2022314,137873258,461586,1596178]
def lit1 : Array Nat := #[7038546,22872389,150726226,25755973,138266194,150849106,1629074,151830636,5785182,152028766,6580076,1235870,1317790,5261918,8153182,8210270,7368193,613916929,19652448153,140242589,1060380799,636396626059,1067688063,23928137,624368969,624411977,20097049421,628074829,22880517,628302085,20138999557,20164180813,20273438883,20298380113,635393361,635908433,29447457,640111905,555797337,20801702745,649798997,20801749849,651142489,20902368037,23962917,653763877,660319657,5288508656,21145647017,5296897776,165530224,5301092592,165661808,666877357,21363756893,21640577969,21674136497,21992907701,688335285,688861621,691480929,692007265,693070177,698822957]
def lit2 : Array Nat := #[698574121,22362030893,699885869,23947621,702507365,22689173433,22715801927,726859080007,22722731961,22773065657,22940835773,18050278337,24106863369,24123642633,753911049,24140421897,774104048015,24360034727,1102336,1528078,1298944,1577230,5201216,6308686,5201220,6308680,1872256,1544334,1986944,1970318,7953984,7893574,35748224,1889550,37321088,37303566,149287744,2004352,37336078,256411328,35798158,4785211584,2022656,37401230,258509504,37451264,4793601216,37517312,4801990336,150195776,1921412,1904776,1593732,6386756,6386754,1939844,35992840,37681540,1611016,6452808,6452838,36042116,36025352,37713284]
def lit3 : Array Nat := #[37696520,4825061320,150985796,37731464,1954440,1629444,6518596,4833450952,6518602,36140548,37811716,37877764,36254982,37958918,1561986,36287494,38008194,1643526,6577990,6578006,145349698,36322438,152165442,38026374,4869105858,36371714,1318146,38056582,168340162,168340170,36402690,2037250,152358214,260615362,36435970,2054146,262713026,152817218,38270356,153214036,38288550,38337812,38368788,153406822,36682902,38485142,36732176,38534416,36763152,38565392,154193238,36796432,38631440,36992522,2070026,264818890,37058570,2086922,266917066,155700810,156098613,624900405,20047143415,30767373]
def lit4 : Array Nat := #[1152918,1152022,1152024,39236382,1334934,1316906,1957526,1234986,4936042,6047574,1971114,1514774,1971370,1988266,6116438,1547158,2006058,39485334,36255774,1251358,5070431456,4997242,1214296,5064536,1561502,162047704,8081246,379672,1284888,1578654,1284248,1596312,39730206,1612952,6768480,6508410,1645344,2071456,2055226,5139643898,5145921742,1432334,40237838,1465230,40270734,161017885,161077326,36797582,40336526,161737789,162132541,1186714,40631194,40614956,40631834,1498266,40696986,162781786,148366682,40860848,163571056,21037752895,8343888,8339536]
def lit5 : Array Nat := #[33358145,306444,41319692,41301136,41300660,145347148,165401164,165335888,165532748,41368976,41384076,41367312,41384118,1072908,41418508,165598544,5303214032,41484172,165921356,166458437,666062145,21363851073,146788946,167498322,167433076,5723218,167629906,1466130,41942802,167695732,167762002,168028498,168820301,1187638,42270518,42270262,169080917,1499062,42336182,169999957,700554764935,21993003777,172089857,689899777,5527611594,5527617226,1431690,43219082,5858890,173008458,173004874,173271370,173397578,5548590794,5561402023,174712412,174637410,43679260,174716933,5980764,174965340,174971484,175101532,175106652]
def lit6 : Array Nat := #[702482693,22479596293,703027461,22597542591,22588606217,726056755915,709861789,22714450845,727130628811,730620781271,730620781279,22940936097,22974492577,23302251263,23394558723,182843485,23645593509,5939069735,766322926387,24106978081,753887521,754428193,24191509327,758098285,781624173423,37646592,1757318,1151232,4614976,4614978,5022218692,1774848,37663238,1955072,1233414,250149568,4942918,4942932,37714176,150784326,1513728,193526976,252247494,7160640,150915654,157401920,5036900032,157347142,629388557,37779840,1808902,1530240,1989126,6123072,254345670,6123112,151241792,7292230,6177856,8013126,6188864,256443334,24755477,5047387590]
def lit7 : Array Nat := #[5053679296,5066258112,37958148,1249796,159976900,5070458056,159976916,1857794,7358788,1267970,6244676,5075010,6254916,20300069,6254948,7488322,152095300,5078847682,8090180,32360717,1907074,1890820,1284482,1579524,5141314,6321220,5141352,6321254,152421442,7685444,6374466,6387010,25548053,5089324996,5091432130,5089335236,4885901506,206106818,206117058,26382984135,5099811522,5099821762,5104016578,38271240,2038024,260644552,1042578213,5110308836,153143892,6507092,208216532,20466402089,832866061,38336904,1939988,1644936,6583880,6583912,5118698470,153470024,8275016,8209748,264840392,262743508]
def lit8 : Array Nat := #[160155736,883893139,221168531,6911605,7893269,27881749,40205860,6968853,160823409,6968897,5065828,160943204,40237222,4804964,1284117,7033188,161011733,1758116,644031765,1758104,161205860,161337956,161339748,661904974815,620460353,28408129,7109185,7109237,4870502,7164262,1793830,1793816,162653798,650341681,650341749,4936294,7230054,1810342,7241293,5213079270,20843929393,20860708657,5225663192,163435096,163440472,5234029272,5242442456,21036780365,657432909,21053659981,1824386,7291714,7291752,295168,435330,1855744,1840258,1858176,1839618,1858194,1839620,4603968,6373698,165396544]
def lit9 : Array Nat := #[165331266,165404992,304896,328066,1873664,41365890,1872896,41366146,1872902,444288,344834,1890176,41399042,1889536,41401090,1889548,165798464,165730114,1802816,165921344,165922624,5317926080,459034,1904922,1906714,1906706,41597956,1867866,6570344,166576218,7684456,1924264,7696897,1447706,1939226,1940762,1940742,41711514,41693992,166840396,166773854,7820392,1957288,7829117,167040360,5349387240,1966404,7881028,1971588,7886337,1267474,1988370,1988754,1988742,1202066,320260,2004882,41923332,2003858,167692612,2003852,5133380,167826500,671300989]
def lit10 : Array Nat := #[168018514,168417862,168549893,168622593,168622717,1218438,508700,2021254,2023174,2023180,169207366,169139036,4932166,2069852,169329222,42336134,169266012,5426989254,169792606,156090956,169984588,170123340,626491733,684163413,8153613,8151053,2037768,171897433,172085261,43023626,4477965,172217357,688591193,689134937,172291673,8210026,43187720,2053546,172750873,8214149,1266696,2069512,2070664,2070666,2086152,2085768,172935530,2085804,173138504,692533597,692272521,173262664,43301802,173267272,5548619464,5546522602,173789209,173791818,173921305,5565398252,696720665,1217802,43676938,43662096]
def lit11 : Array Nat := #[43679498,174639696,43679532,174639700,174843466,4933450,174966602,43727760,43745162,174902096,43745198,175104842,5601052624,5607344330,22462933853,175621996,43891604,175630188,175630190,156230508,176546670,176547950,22598132847,724719920239,44317856,44316064,177264273,44367152,44366000,177463905,1279072,177588336,177521760,44397488,177726832,44416416,177720944,177655648,44596530,178379378,713517409,178505842,178584209,178584213,2032756,179225716,44842420,717450645,179568225,180024865,23058491169,45511574,5825445078,45530808,182123065,182311254,5844318712,182765922,182766158,182898530,732390709,183107125,183028578,183553870]
def lit12 : Array Nat := #[734217705,753979221187,755320448207,23595376617,23747994859,23788528879,23889001453,753398025,24107100937,753092081,753877257,24115258627,753924361,754447625,24191182095,758117645,24258106125,24274871053,24274885389,777870140703,761264453,24425872381,24425878525,783238849855,1512840,1514376,1514398,320514,369288,1528834,41300616,1529474,1529482,41300880,1136642,435720,41351170,41334280,41351810,165332296,287490,418056,1561346,1544456,1563010,1544584,1563012,1544588,263298,346376,1578114,41400584,1578242,41398280,1578276,461576,165921858,41483266,41465992,41516162,166188098,166319426,21288887743,427030]
def lit13 : Array Nat := #[377502,1594390,1595158,1595146,41597456,501782,1152542,1628182,1611294,6506070,1613470,6506072,1613472,40006422,41677590,166712918,1184918,41695518,166840150,1645982,1646366,6585417,1432350,5349403614,5349413342,493578,1234448,1660432,167496522,1662480,167496536,1662496,40235786,1676042,41890064,1679242,1679236,1053834,477456,41940106,41924880,41942282,167690320,5372484298,671310153,5850186,1252112,1692440,42086688,6773336,6773316,40465560,42136728,5391361490,40484256,1711520,218736608,874946377,1070212,1202444,1725572,6900036,169001292,6900068]
def lit14 : Array Nat := #[169001298,1269132,42286476,169200964,162776132,6964292,42318604,6966852,5416530892,6966892,5422822596,5424920524,5431193284,5431212228,40811922,42450322,7029860,42482450,7032676,7032684,696537572779,171170668,1775278,1775406,1775374,502446,171951726,171899433,43022766,172086854,4669481,43054382,172214080,172148820,172293161,172293197,5726761,43186830,7161178,172739406,1793562,1793578,1808782,1810318,1810310,1053966,475162,1840398,1822746,1842446,7290970,1842432,7290964,173070426,1251482,43318286,173263950,173201754,40369294,43351182,5548646094,173794837,173791814,5567511530]
def lit15 : Array Nat := #[174190613,5571717610,5584290794,5584301546,1070342,1873158,1855526,7489862,7422310,7489856,7422292,162102246,174837062,5592691174,1891334,7556678,7556706,40729734,43777158,5603177670,5607372486,5611567302,175493952,22454660941,40860672,1907712,7622464,7622498,40893568,5624151744,163697728,5628346560,5630428116,5632541376,5630444500,41090210,1924258,246008546,31489091071,7754850,7756642,992847367,5657710306,5655613424,22622453589,724723852799,1957532,1957404,7829529,7886440,1974184,252692007,4212584,1902684,7948136,177522780,1989928,7959585,185175272,40288028,5687053544,44416796,5855080,160010204]
def lit16 : Array Nat := #[728479786519,22756664851,22764594711,22773966355,2005562,2005946,8023657,40468282,44629818,178504314,1563320,2022072,8078200,32312629,5722706424,178835576,4479848,179231592,44806824,44841640,179357032,179425642,179564649,589712233,1645244,2038460,2037820,8151093,180216429,180216377,722949433,23142483765,23176040245,181523001,5808735823,45480854,45511230,182043216,182119537,728436081,8208510,182247025,8216702,8216670,182436222,5846442238,303638,45707798,8278077,182830166,8276541,2069128,5336125,182905917,731583861,1441878,45775894,183226966,5867419350,183493462,1645320,183622992,2087688,2086920]
def lit17 : Array Nat := #[8347765,403336,183746640,45922184,45938832,5521744,183877968,183882576,183817288,5888393424,5890482632,46038288,5890491336,184402284,23638222471,184795486,738949377,46202270,184928094,46265502,23704585081,5936621038,185647982,185913454,18871641743,745213193,186310781,23863928585,21840137,748372349,6010062503,750985601,188338506,753079569,188343370,188276753,188276805,47119370,188405777,47118474,47118488,188600906,6039388362,188867402,47217930,189001749,188994904,756500757,1941872,189518424,47381912,189527685,6068745944,189646680,758586761,1345136,47445144,189780505,24308564869,24325344025,760712585,24342123401,47577248,190305650]
def lit18 : Array Nat := #[190829426,190764130,47709618,763074893,190957426,1187122,47772850,6114920207,191023220,191362129,6127781639,784316655367,24518270805,767238549,786732214043,24585392021,769596825,164808822,192533145,1233284,171821894,41629316,42972804,5500431812,41660420,41693316,43036804,5508821444,166906180,172280132,5513016260,41759620,167168580,5521405892,5002822,41858700,1808012,7228492,28914009,41907974,1824518,7297094,7297088,1463558,1708172,43250950,1839244,173008966,7362892,7362900,6903622,167823692,173135686,173074764,692299101,1741708,1857926,7432774,5542380492,7432782,43350278,5546575308,5550770124,43448090]
def lit19 : Array Nat := #[5561256128,42136858,43480346,5565450970,22270195545,43579674,22303754073,1774848,1757340,1889536,1872028,7564096,7498844,7564098,7498836,169134428,5594813632,22370867037,1792384,1923456,1905564,246027968,7630172,246027982,7630182,42367232,43776256,5603203264,5607384768,5607398080,5611592896,718015489955,175425876,5613690836,42498434,1939842,248127682,248127694,43940098,5624177346,5448001218,5628372162,5632566978,5636761806,5638859748,42760462,1956110,176474726,250228942,1000915753,5653541582,723653322655,5657736398,22647724841,22664504105,725801068447,1009235757,31535405,1009133491,1017625501,31809949,1017915327,749192093,875022125]
def lit20 : Array Nat := #[5849444,44382594,1463844,44380418,1463846,369956,1381122,1955108,44413698,44414594,48362724,1708610,177787458,1972772,44447490,492964,1741634,44496292,177918786,5697567170,7947777,7947845,6767462,4477953,1182781,5919745,8014909,5916673,32051517,1479180,8012884,22366525,1775105,178902529,715345213,4548161,179234369,32314693,8078694,179232261,4609093,6114369,179358785,717429057,32594249,5743708115,1807941,719288645,6835205,6840325,1710100,6441221,720575749,1201574,45086118,738953717731,8214348,170578772,45217164,180802388,45203222,45478286,5986313,23923977]
def lit21 : Array Nat := #[20533513,5130249,883042283,1282586,6973449,27874569,265127915,1758734,45691190,7030094,45692824,1529526,45725366,182896246,1776142,45758262,7099982,45757494,453262,2087566,2088590,45792182,2088632,183361102,183492686,1595032,183620676,45889176,183624004,45889560,183558225,403224,45939204,45938820,45938844,1202820,45972100,183879748,183879800,5888419012,5892613828,5894711784,510618,46103194,184351825,462376,46201500,46186024,46201884,46201912,184935004,185069404,5930367224,4545606,185523270,185648198,185648710,185648712,185790022,743397813,502534,46480134,185989813,186048326]
def lit22 : Array Nat := #[744980917,745214221,46577672,6469901,746018161,745781517,23889199985,186575885,46775048,46776072,5987338307,5991181768,5995376584,187493461,23998285653,46890028,188341598,188276853,188470878,47118494,47118480,47152798,188598366,754132245,188598382,6039413982,6043608798,755980569,188995408,42761872,47382160,47381520,47381550,189652560,189653584,758614397,189787984,189914734,6077167342,190046318,760709501,24342227837,47577248,190306144,761224477,190433376,190381189,24384157573,763306269,190761314,190836765,190836773,763857181,764394781,24493220645,191560797,43138752,5672421627,5678710976,5678714048,43253632,1466240,5858112,7424832]
def lit23 : Array Nat := #[7818048,7824448,173263936,7883840,7890240,254433994,43483058,1695666,6776434,27105577,7621490,5917554,5927794,174181490,178779506,715117877,43679626,258631882,174836554,174967882,8145994,260730058,175108170,5750025930,5754220746,5758415562,701967657,218777086,23050441513,702492969,7753086,720886057,720886069,738688002343,23117558569,33642473751,1051327285,706199861,725074229,5989202,5989970,766716223,5137490,27641185,5141330,27644257,20565445,27644305,6972754,23327231841,6976850,22303823713,182448722,5838103250,1059688289,1059688393,174711668,7037812,225077492,174842996,174974324,7103860,227175668,175108724]
def lit24 : Array Nat := #[183233653,1034509173,32361845,733957493,1314382,183619150,4869992,45907598,1217576,4870201,1085518,279848,4935758,2037032,1233166,2035880,1233172,354062,1220200,1693454,1692302,45954472,6769273,4484712,184009806,736039353,184148046,704594237,8214589,2053652,1481789,184409149,5855801,1463964,737923385,263956,1709844,23689537,1711892,5914689,6847609,1478684,46235540,184942265,206198996,185065812,8274012,1059072347,4590857,185595913,6209801,1193481,185854473,744967433,640253709,5001229,5001409,1095357,6911677,6898877,8339981,6898885,2085046,746309901]
def lit25 : Array Nat := #[23897675533,191564159,5986501,6970049,5075574,187563205,1265718,162007435,6003779062,899688843,899688851,22664551369,501688,7164230,1793670,1774648,1793694,7098437,273030,279096,1514118,47100472,1511686,1511688,47100074,355078,47151878,47149702,47134136,6035163583,188740422,188728390,188669816,754913609,188863302,188866630,44038814,47250078,47248926,47248904,371486,47282974,6052020446,189061701,756762949,756797765,264968,47381256,47382280,47362090,47362092,189657928,189583978,47415176,6443848,189780808,189784392,24309246399,759663945,760697161,24342309327,47575312,47576592,47576578]
def lit26 : Array Nat := #[369296,47608464,47592890,47593146,47593098,190510202,262786,47706754,47691140,47709954,47689732,47709974,47689738,190897988,47742850,6108645316,190971517,6447170,191094850,191095106,191029828,191218774,191226710,191152202,6123326678,765940093,24510081527,47888024,47886360,6129453571,48103296,192406336,192331900,192331902,192536896,6161075392,24661076511,44577554,1901906,182055957,1640018,182109778,182110034,419986,45562002,182248786,1186962,45595794,182370642,1923084,45709324,5850705612,1940364,45742988,183096652,5859095244,44923916,5863290060,258651852,5871679692,180012640,4867680,4868448,4868462]
def lit27 : Array Nat := #[1415328,19748117,2037920,19749141,4937314,180350997,1957024,45956256,27122965,1431726,8214370,5795865,1973422,184414233,1465518,5855342,5855344,5903141358,1678370,181203541,1711138,5927509,23697749,8288624,23714409083,7758993,185722001,23771923345,185853585,4999028,4999540,4999524,5766957711,8349044,883632783,7815540,186564980,5970247668,5727588,5989917,23944477,23944597,5982832102,7881060,748626205,6963556,748675357,6969444,27877665,5991221732,181191014,5063014,5072486,20289825,5802470374,28173601,901556907,752085281,24066730675,908372667,917171161,908372675,774556629,24205781]
def lit28 : Array Nat := #[4354413,4239721,17269680831,63425215,146811579,23444089535,23134546631,590162631,18445677,27470228167,256223939,640341865,598397805,18690413,5387625,24292025197,33645193955,6058413,6059437,6059441,622865131,1588909,6302125,197503723,6301953,1543038,27739351787,1195697,4456817,4731313,4470129,4731137,1117566,875249521,260786945,5860734,47823038,6121343755,4861301,4863349,4863273,883641133,19248425,615951139,206252845,192078377,6146509611,769373489,206258997,6971953,223103811,46396196,182972004,185724516,185720932,1644964,5337444,5955579108,5959773924,6863109,5142789,21854469,5466629,5537029]
def lit29 : Array Nat := #[7503109,1871877,737114377,657160121,748124425,748108041,5668105,7634185,7605513,7605693,26595593,231713655,7126393,47549303,1486013,1018243975,7749053,247966599,256567244,2005516,8022145,41208727,1749068,1060940,263052,1092289,263078,1319244,1155404,288012,4551500,18430401,258669542,8029569,2004609,2004677,1043070849,1778022,1352038,338854,1355461,4748646,607824819,23151045,740830131,379560,1511016,1510990,394280,1545417,1573736,1545929,1573716,386448,190575720,866910153,27741121499,24401151945,451598,443690,295950,279850,297742,281514]
def lit30 : Array Nat := #[297748,281488,8282702,6845802,33130957,876260315,267060942,34183801831,65205972,5862224,2035540,5853264,8142285,191292240,784326880231,1218105,1224205,24544095215,6911062,6901590,19218701,19218897,208339158,768314637,192401262,769343881,6972268,892447771,58921432,5399640,138554431,1057880,1053528,4344209,7819608,1151320,5974464472,145433048,6041576408,18436497,22365657,2012377,32609753,24233422809,31540497,5391633,1350161,43207763,24015298321,18998545,607956059,1051510545,185519187,185519195,778691144795,5526384,6050125,1399984,388272,388400,216736240,6776176,6100298736,7893577]
def lit31 : Array Nat := #[4775245,1126985,1120841,1194098,1120989,27387209,65216754,5863133,784059853955,1225809,1219153,1219157,750490961,785401736343,220932340,19240277,220934900,4814421,154061987,24585754453,787281079459,6156923610,892131297,6169507574,4603993,1507417,1522498,6702681,1574489,1587801,6199785,396984,1549894,762254681,762311005,1167746,339456,295298,282112,296066,1115968,296120,1115974,189646146,4740928,8275266,8276034,218844608,8355138,6112890816,1069460743,2033016,2037880,187388358,8151389,749553429,6123377400,24510268253,24510288733,4889069,4857325,1214330,758640921,766976281]
def lit32 : Array Nat := #[785939655951,656780567,139447571,656780575,139447579,18080230687,265106329,218968985,185838891,6827417,46648619,6827421,665668505,28549180731,674053021,674059165,47403774,47404286,900552493,17275055455,213921123,24544292191,21033545063,556150123,24593739111,564178287,564178295,6856961,5933952379,218993409,184954235,5779873,665684737,20788481,665234831,21570350471,673230215,17933729,673230223,573877643,5911857,5899569,901033363,188788127,28157237,139161062,46362086,1445478,223047654,223048678,572632499,572632507,189649721,28118281,4476760,1485416,1475688,311424,327808,393344,483456,1872000,37400704,37433472]
def lit33 : Array Nat := #[37466240,1432576,1891328,37731328,37764096,37796864,37829632,1906560,1922944,38025088,38057856,38090624,38123392,38156160,5788224,153408064,153539136,153801280,7754560,154194752,154325824,154587968,4963464896,155243584,155374656,155505728,155636800,4988631744,404612,1154180,1170564,1465476,1956996,1973380,1187076,494852,1989892,1481988,2006276,2022660,4812612,8154948,5992260,262702788,264799940,193497284,64000714,6116682,8344906,166909258,6182218,6248010,167564874,167695946,167827018,5395486922,5403875530,5437430986,6320210,172159058,172290130,155756242,5538096850,6386002]
def lit34 : Array Nat := #[174780754,174911826,5613595858,260230065,209900465,22957710257,756658888747,27185733683,402182,1168134,1970950,1184774,492550,2020358,1202182,1497094,40122374,2055558,2071942,6058566,5223541958,64026830,6117198,166909774,6182734,6255438,167834446,5395513038,5412290766,5433262798,5462623438,6321244,172291164,4879708,173077852,5567484124,204018396,5638788828,65085162,1644650,6445162,178968682,208217322,5793982186,26335669,729536949,23494706101,64051912,1529992,2087048,41728136,1546376,6243912,167691848,167822920,168347464,168609608,169138504,169400648,169801544,6309972,172148820,1220116,43236884]
def lit35 : Array Nat := #[43269652,173996372,6380116,174905940,175438420,65111276,1640812,6441324,6519916,181066604,5814980844,23763258297,849777593,748384697,1580694,43073174,43138710,155834582,5567535830,204070102,5613674198,5659813078,260549445,6583621,26082629,726366533,841982195,751837339891,6863216907,841294115,6585365,182385685,23495070485,23696403221,23713180437,212509422,46774574,46807342,46840110,187884142,188015214,24367964507,24384807283,17810284923,402178,1151746,1168130,1463042,1954562,1970946,39498498,1184770,492546,1987586,1479682,2003970,2020354,1202178,2037762,1497090,2055554,40254850,2071938,6058562]
def lit36 : Array Nat := #[5189986558,8090494,162591614,162722686,5223542014,60881088,1933632,6111552,4473152,167035200,8208704,1137536,1153920,1547136,2071424,1563520,42056576,8344640,4674624,168744000,4740160,169006400,6313280,169268544,169399616,6386752,169931840,170062912,6452544,170718528,170849600,6505032,172147272,6570568,172409416,172540488,4806216,6641224,6706760,173332040,216600776,5575872712,1972040,6838088,6903624,175036232,6977096,175568456,175699528,5638788808,5647177928,53550796,2005068,178706508,4872268,178968652,224993996,157885132,159982796,5768815820,5785593548,5789787852,5076824,7108440]
def lit37 : Array Nat := #[182515544,5852704472,164180184,229191896,231289560,5903037144,23763151617,260371201,29221121,748937473,749461761,20833605,753657157,754181445,24249701189,21552783851,780822471147,60906182,485382,1529862,1120262,1135878,1152262,1545478,2069766,1561862,2087942,1170438,1186822,42252422,1579142,42317958,42350726,6374214,170050374,6445382,170711366,5471037638,1628042,43038602,1644426,1201546,1660298,1676682,43333002,6773322,174250570,493834,1710346,1726730,6970186,53576922,502938,1219738,4938842,5012058,5785619674,5789813978,5798203098,162108648,227120360,164206824,229218536,231316200]
def lit38 : Array Nat := #[5924036328,8335286819,29877297699,20835781,754183621,942064581,21556453939,1629456,1645840,43138320,153737424,214554832,216652496,1981520,6847568,6913104,222944976,53603022,503182,44678542,1219982,157937358,5743701710,5004622,180798542,180929614,5798229198,181599566,5064042,7095658,5129834,7161450,7233130,185130858,65145580,7292780,187221868,5999562476,187877484,188008556,942678635,674275955,784587842171,24569258619,648323739,23512392347,8341316259,166658731,6029247147,1268124,1776028,45627804,164271324,229283036,231380700,5911517404,5924100828,260737865,7305801,187234889,751511881,20819401,754167241,29437385]
def lit39 : Array Nat := #[673587939,665555789,24115909453,942381901,24250131277,673653515,781373235979,776005575459,6096388907,789428396859,60906178,485378,1529858,1120258,2054146,1135874,1152258,1545474,2069762,1561858,2087938,1170434,1186818,42252418,1579138,42317954,6374210,169919298,170050370,6445378,170711362,5471037634,1628036,43038596,1644420,43104132,43136900,1201540,1660292,1676676,43300228,43332996,6773316,174250564,493828,1710340,1726724,43792644,6970180,175561540,175692612,5638814404,5647203524,5659786948,53576914,502930,44678290,1219730,44743826,7035986,4938834,179493970,5012050,180288082]
def lit40 : Array Nat := #[29751661,723777901,724302189,23192812397,5472082,5537618,182648658,178886354,139040978,141138130,143235282,55679698,180985042,5940814574,56730862,183084782,145336046,248096494,185182446,147435248,149532400,187281136,151630064,153727728,189379824,623307753,631698409,640089065,42972672,43038208,43070976,43136512,1709056,1299456,1725440,1741824,43332608,1758848,43529856,43562624,43595392,1316608,1775360,1791744,43759360,1808896,43891200,43923968,43956736,176218176,176349248,176480576,176611648,5659813056,136964804,5328452,7294532,5399108,179364420,179495492,1842564,45038980,45071748,1859076]
def lit41 : Array Nat := #[45235716,45268484,181199684,181330756,181593156,181724228,1367686,1384070,1398662,1873798,45758342,45791110,45823878,1089286,1105670,1122054,1746246,7562566,5662278,7628358,246023366,185657172,185919316,56756948,1433492,1138580,1941396,185208532,250220756,6016340180,4604018,4669554,5849202,151655666,153753330,189405426,623410033,1009286001,631800689,640191345,1017684973,24568703981,24602260461,788346201115,5466190,5531726,4345678,4411214,4476750,1747278,7563598,5663310,7629390,246043854,227111733,22916405,18197813,740918069,1000966965,4608096,4673632,5853280,4746336,189197408]
def lit42 : Array Nat := #[4812128,189590880,19511669,31570293,631888757,640279413,32568730715,5456204,5521740,182501708,182632780,139105484,141202636,143299788,55744204,241866444,181049548,243964108,246061772,56795874,5722466,4542818,7754082,185247458,7827298,188018530,4608628,4674164,5853812,151695604,153793268,189445364,19513721,31572345,631960441,640351097,32571024539,24586527899,4609380,4674916,4747876,189198948,153807076,6066727140,189459172,19466737,19729905,19993073,1017900021,191949557,192080629,4877437,7892093,632058749,640449405,24601863419,42972674,43038210,43070978,43103746,43136514,1709058,1299458,1725442]
def lit43 : Array Nat := #[1741826,43332610,1758850,43529858,43562626,43595394,1316610,1775362,1791746,43759362,1808898,43891202,43923970,176218178,176349250,176480578,176611650,5659813058,136964808,5328456,7294536,178966088,5399112,1842568,45038984,45071752,1859080,45235720,45268488,181199688,181330760,181593160,181724232,1367690,45563530,1384074,45629066,1398666,1873802,45791114,1089290,1105674,1122058,1746250,7562570,5662282,7628362,246023370,185657174,185919318,56756950,1433494,1138582,1941398,185208534,6003756758,250220758,4604006,4669542,5849190,151655654,153753318,6066673382,189405414]
def lit44 : Array Nat := #[218659625,606632745,193495849,615023401,222858025,24484809513,197698545,227060721,833137649,6460827043,33103046051,29882607043,1842568,1580424,1858952,347656,372232,519688,7628872,7694408,204100296,248140488,250238152,539587425,21850465,25782625,707363681,715754337,1072802,1089186,1416866,4417890,4483426,4545378,4610914,149581538,218747893,6072821,222946293,6329165291,7268754923,6463579635,1840000,45560704,1577856,1856384,45659008,346496,371072,518528,1890688,7625792,7691328,184605760,6384448,7760704,7826496,185265216,134914768,1367824,1613584,46841616,5525072,7884368]
def lit45 : Array Nat := #[187747920,5594448,188013904,6020573904,4280174,4345710,5656430,4418926,4484462,4550254,4615790,6832485,18956645,6060389,19233125,223017829,197858193,7110033,26049937,1026237329,6465939003,733455939,4280662,4346198,5656918,4420182,4485718,4543062,4608598,189715030,149613270,1709101,4740141,7951405,1514029,4807213,1752621,6333228651,202417779,24653801075,137039600,139136752,143331568,145429232,147526384,149624048,6083516144,6816049,18940209,31785265,193753905,615281457,223116081,197956501,7097749,26037653,32082325,6312441,32330233,770433529,732604075,226600643,732145363,50562803]
def lit46 : Array Nat := #[50579219,258721555,183338779,41041092,65158852,195706564,168444612,197804740,5768889028,5781472452,199902404,5789861060,5798250180,5802444484,5806638788,233457860,5815027908,1842566,45563270,1580422,1858950,347654,372230,519686,1891846,7628870,7694406,204100294,250238150,134896882,5462642,6445682,187357810,176840946,252338418,178938610,1072778,1089162,1416842,47201930,4417866,4483402,4545354,4610890,189717322,149581514,6083473610,218747701,606720821,6072629,19245365,764127541,222946101,197786521,227148697,833225625,1026165657,201987069,1034556413,24652684285,23442319251,1840002,45560706,1577858]
def lit47 : Array Nat := #[1856386,45659010,346498,371074,518530,1890690,7625794,7691330,6384450,7760706,7826498,185265218,134914770,1367826,1613586,46841618,5525074,7884370,187747922,5594450,188013906,6020573906,4280164,4345700,5656420,4418916,4484452,4550244,4615780,149599460,1708148,4739188,7950452,1515124,4808308,55754484,6125437172,197858205,7110045,26049949,1026237341,6465939411,733456347,716187627,4280652,4346188,5656908,4420172,4485708,4543052,4608588,189715020,149613260,6079310540,6083505356,427288,1185048,1987864,378520,1201816,47756952,438168,47824792,191427416]
def lit48 : Array Nat := #[4722013,5247325,8261981,632027997,4620765,164369373,4991510547,1153450,346538,2035818,189190250,1810794,5336682,189984362,6083516138,1577477,4739589,6509061,1255429,1484805,5641477,1193057,1324641,2078305,19774817,1161373,1456285,5161373,156313667,1250529,1479905,4726245,1326309,1158889,5162473,1150189,1284845,38979723,1149089,1444001,5122465,38930603,43239675,6322533,1256549,5401701,5668197,4722161,5247473,147859787,1577481,4739593,1255433,5641481,19207433,699171593,1193205,1324789,1161465,1456377,156313995,6297917,1250365,1479741]
def lit49 : Array Nat := #[1423933,4815421,37079475,155756987,36800987,38980067,1149181,5122557,38930947,43178204,1907804,1940572,7298140,187358300,1977436,7367772,187755612,206233308,6016392924,6020587740,1580642,4742754,6512226,314146,371490,1350434,1417058,4808546,174782178,4722025,5247337,8261993,632028009,4620709,5800357,164369317,4991511147,394398,1184926,1627294,313886,371230,1350174,1410398,4801886,174792926,1193069,1324653,2078317,19774829,1161385,1456297,5161385,156314275,40012475,37079755,155757267,36801267,41110259,38980347,1149101,1444013,5122477,38931227]
def lit50 : Array Nat := #[1574500,4736612,6506084,312612,369956,1348900,356004,1203876,174800612,4726133,1326197,2079861,632101749,1158837,1453749,5162421,155757483,287532,361260,321196,1218173,1148941,1443853,5122317,1216529,1574502,312614,369958,1348902,356006,1203878,174800614,4726081,1326145,2079809,1158789,1453701,5162373,4867513,37967570,329746,518162,4933714,287528,361256,321192,1218069,287284,361012,1280628,304182,287508,321172,304570,1148957,1443869,5122333,304188,303496,2512322688,2520711296,2522808448,2527002752,2529099904]
def lit51 : Array Nat := #[2531197056,2533294208,2541691008,2543788160,2545885312,2547982464,2550079616,2552176768,2554273920,10242265216,10250653824,329608982656,331219628160,10401042560,10417819776,10426208384,10434596992,10442985600,10459877504,10468266112,10476654720,10485043328,335783129216,10518859904,10527248512,10535637120,10544271488,10552660096,337930711168,10593767680,10602156288,10618933504,10627322112,10635710720,10644099328,10652832000,10669609216,10677997824,10686386432,10728837376,10737225984,10779185408,10787574016,10820489472,10837266688,10845655296,10854043904,10862432512,10879340800,10887729408,10896118016,10904506624,349205262592,10946695424,10955084032,10963472640,10972139776,10980528384,351621280000,1416149060672,1423665384512,44726373440,44793482304,44827036736]
def lit52 : Array Nat := #[12386104322,14802023426,11231646722,269833218,391468034,395662338,466965506,15070524418,10238718978,12788855810,15204774914,362358961154,362627396610,15339058178,12923172738,365311850370,11474933634,11491710850,11500099458,11508488066,11516876674,369070012290,369338447746,370143786882,15473538306,487970050,492164354,11726607618,408278274,496358658,412767490,11768845570,11777234178,11785622786,377391740162,379002385666,379270853890,113939842,324703618,328897922,416978306,13460632962,387592549762,8763045250,10642093442,13594883458,13729133954,389203228034,13863384450,13997636610,8897395714,10776443906,16010935298,16145185794,391887715330,10910727170,14786361666,44180044098,36127111490,1173251194818,32645760,77996672,93725312,2659066496]
def lit53 : Array Nat := #[2661163648,341422076544,12118913664,344911803008,383439488,454742656,10846130816,10862908032,348133094016,348938400384,349206868608,350280643200,350817514112,3495752448,33178368,79053568,114705152,96879360,115753728,67609344,98018048,99066624,116892416,15072162560,319951616,399643392,475140864,362360599296,362629034752,15340696320,12924845184,365313522816,367192603776,368534781056,369071684736,369608555648,371219233920,61900969024,1951945792,1968723008,1633178688,52774425664,28485120,81176064,82224640,104244736,13462435328,273831424,332551680,424826368,13730936320,389205030400,13865186816,55997875520,35596911936,43113104704,64051070272,1567558190400,43650237760,14794095168,44187777600,36134844992,1173502857664,3497423748]
def lit54 : Array Nat := #[33276804,79152004,114803588,96977796,115852164,269652868,391287684,395481988,466785156,15073833860,320230276,399922052,475419524,15342367620,1654593721796,47000866821572,15476915460,488021252,492215556,408329476,496409860,13195279620,378468891908,113694340,324458116,328652420,416732804,13464073860,274404996,333125252,425399940,13732574852,389206668932,13866825348,35603479364,43119672132,43656805188,14800780356,44194462788,36141530180,1173716771780,1654765692360,15478226312,122064264,123112840,2931723656,102141320,124161416,378470202760,48890883123656,28567560,81258504,82307080,104327176,13465483272,273864712,332584968,424859656,429611016,433526792,14002519560,277880328,336600584,500178440]
def lit55 : Array Nat := #[504847880,12246801928,341286408,462191944,1380744520,1130331464,1173892936136,0xc4a95c59e027,0xd0af1c61e02f,56022910556,278595164,337315420,500893276,2018330204,1364084316,461471324,1380023900,1129283164,36721711068,0xb71dace3674d,1846148429,5520358733,4517395789,147037845325,1175620411471,130582342,311985990,374900550,10636265286,10644653894,1379647211334,3495752838,33178758,79053958,114705542,96879750,115754118,67609734,99067014,116892806,15072162950,319952006,399643782,475141254,15340696710,1654379832774,52261611462,63535900614,1688781514694,48649974901190,48924857002438,28486022,81176966,82225542,104245638,13462436230,273832326,332552582,424827270,13865187718,1396807626182,473410630086,1156314624454,57301784125535]
def lit56 : Array Nat := #[19990532,25757700,81070084,100993028,2805794820,26404868,102164484,2816403460,360751593476,286300164,412129284,11315222532,11332900868,362899175428,15154609092,1216049732,50096763460,1509580468804,327373892,528700484,396317764,1367102532,48653685828,60299138116,11939677124,3779136960,1490257953088,303497536,387383616,416743744,454492480,458686784,1566196032,1851408704,1513880797504,48650360787392,20500224,33083136,76861184,116707072,337043200,24784640,72756992,3036557056,341008128,12162653952,471342848,370038080,90772800,120132928,345576768,447370560,1398887744,1105152513984,352613184,1178891072,488796992,11096628160,38889881493,49627299733,5520524349333,1620710821781,0xb1dd6ce4b799,0xb27d6de4b799]
def lit57 : Array Nat := #[1518151714713,46416578457,370101110,90409846,119769974,345213814,112167798,12247337846,1397312374,88585334,295154806,486896758,11042113526,138229919645,11320768413,15674455965,11094278045,353540694167,96867974,19990150,25757318,81069702,100992646,2805794438,26404486,102164102,2816403078,360751593094,286299782,412128902,11315222150,450778758,362899175046,47138305826246,1216050502,1669035334,1514949309766,48650188841414,327382598,43118884422,1163884102,11939702214,11673363910,3779162562,303500354,387386434,416746562,454495298,458689602,1566198850,1851411522,20499202,33082114,76860162,116706050,337042178,420928258,24783618,72755970,3036556034,341007106,12162652930,471341826,370038338]
def lit58 : Array Nat := #[90773058,120133186,345577026,447370818,1398888002,352614210,1178892098,488798018,11096653762,48580858273975,370104184,90412920,119773048,345216888,112170872,1397315448,34570088952,88586360,295155832,486897784,11042141688,138230034337,11320883105,15674570657,11094392737,1408831316183,353544560863,303503432,387389512,416749640,454498376,458692680,20497416,33080328,76858376,116704264,337040392,24781832,72754184,3036554248,471340040,92511112,22694792,30034824,86395784,111844232,349723528,352600648,1178878536,488784456,346782024,38891495663,49628913903,1833498042615,370099066,90407802,119767930,345211770,112165754,1397310330,34570114554,88579962,295149434,486891386]
def lit59 : Array Nat := #[345078906,4319737253,353827237,489879973,11094495141,353547903255,75958794,96930314,104270346,113707530,114756106,12526647818,14808349194,376860670474,377397574154,378471348746,378739784202,1528918441802,1532139798346,1534287281994,10514061642,39370873162,59771967818,43129100618,12661807434,37223651658,379424752586,362282633162,0xb25d6de92fc5,47442258373,1450535365,92525350,22602534,29942566,86303526,28042022,3061834534,349328166,49087011686,1080318822,22145190,73787558,121723046,345066854,49087527197,49121081629,4319688989,196754356509,88450077,295019549,122463261,346728733,11047936319,49087528233,49121082665,4319690025,88444457,295013929,122457641,86687273,44026700175,2762195351,2762129839,345349611959]
def lit60 : Array Nat := #[27304448,31498752,83141120,2658968064,2661065216,336810496,10677867008,24863232,10779300352,10787688960,340824576,433099264,10845458944,10853847552,10862236160,437817856,10887926272,10896314880,10904703488,349206868480,10947088896,10955477504,10963866112,351085982208,351354417664,351622885888,3629970304,14132540288,128160640,282301312,345215872,445879168,11223143296,286839680,349754240,450417536,11265430400,360749921152,354390912,455054208,11316204416,14669575040,362629034880,362897503104,3563156992,365313521152,463017472,358159872,11508717056,11517105664,369071683072,369340118528,370145457664,371219232256,371756103168,372561508480,362371200,366565504,370759808,374954112,291494016,471849088,11777595520,377393444992]
def lit61 : Array Nat := #[1527828051264,48480384320,1536418248000,115971712,383358592,387552896,12087563904,12522911360,9435936384,12657161856,388668126848,15207331456,389205030528,389473498752,9570286592,9704537088,9838754816,15341681664,12791577600,391889550336,12925828096,16673142336,1577222665792,61904647744,542142690240,3631641602,14134211586,32113666,70648834,86377474,111543298,2805859330,71730178,87458818,112624642,2816377858,360751592450,88572930,113738754,2829026306,458478594,11332211714,362899174402,14259309122,1461260765762,1850755650,1431325250,1476293413442,362250306,366444610,370638914,374833218,467107906,37211848770,1520318412610,1527834736450,48487069506,115628290,383015170,387209474,12524550402,295295234,395958530,12146301186]
def lit62 : Array Nat := #[15208970498,389475137794,38287690562,1214794562,1231571778,1919437634,51709856578,50333887301058,533754087362,1981162260418,542356605378,456469843396,372564489348,90621060,91669636,92718212,93766788,116835460,9304274052,15075636356,376859522180,377396425860,378470200452,378738635908,379007071364,379275539588,379812443268,47511599172,1528913852484,48492443716,29075204,95921924,96970500,3021973252,12525958916,294704900,395368196,12145710852,475305732,12162733828,12171515652,9573334148,303111300,307305604,479272068,399826052,12246637700,404413572,521435460,49288608068,1936488772,17006402500,90614156,91662732,92711308,93759884,116828556,9305422220,15076784524,377397574028,377666009484,1551904612812,464407628,1550732364]
def lit63 : Array Nat := #[50108419148,1179995212,1582648396,38297926220,39371799116,51720092236,1527848223062,1528921964886,1529995706710,48500556118,1537512161622,1539659776342,38301458774,1212506454,1229283670,1601200470,534194501078,542797019094,9576545556,75951380,76999956,119991572,399957268,12246768916,404167956,1570811495380,50334478713812,520518484,49287691092,1935571796,17014802388,0xb71dace52fd1,66641541073,67908222929,545203610103,3631641222,14134211206,32113286,70648454,86377094,111542918,2805858950,71729798,87458438,112624262,2816377478,360751592070,88572550,113738374,2829025926,458478214,11332211334,362899174022,14259309894,1431326022,46000000326,372563180934,90566022,91614598,92663174,93711750,116780422,1520318413894,462504518]
def lit64 : Array Nat := #[5521366333,5588475197,193392631101,236900015421,5197618493,181066489149,1241663252285,3105976768,30518144,108473216,109521792,130493312,110570368,131541888,109173632,445766528,14404582272,320691072,14538865536,58692727104,1366716736,2138468672,50640056640,20540928,86339072,87387648,3021827584,462986752,67612160,81243648,3036655104,354278912,389476548096,345724992,93263936,274667584,358553664,498620480,59768559680,439432608704,9737698752,46379138496,1345683291584,319194496960,108383244,109431820,130403340,110480396,131451916,109517836,11777022988,450780172,11802663948,320412684,530127884,1878313764812,43743021004,50185471948,10547202508,41597635020,353654901708,459080798,11894850654,341804126]
def lit65 : Array Nat := #[392135774,534742110,1532143322206,1583760478,48048260190,1539659777118,353768151518,2973866462,9689472478,10025017310,345987434,92510570,273914218,357800298,496130410,1867733354,439843664362,9664312298,46305752042,42038047722,9974691306,1761018241591,310862864951,321466130999,318379516479,30517378,108472450,109521026,130492546,110569602,131541122,109172866,445765762,14404581506,320690306,530405506,14538864770,1366716994,1568043586,50640056898,20538626,86336770,87385346,3021825282,462984450,67609858,81241346,3036652802,354276610,389476545794,345721410,93260354,274664002,358550082,498616898,59768556098,9737724866,46379164610,1345683317698,319194523074,1734109473,1750886689,1767663905,1752262945]
def lit66 : Array Nat := #[7212460321,5126580513,42188914465,1414619711265,459081040,11894850896,11920016720,341804368,392136016,534742352,1532143322448,1583760720,1539659777360,11055259984,92938576,274342224,358228304,497705296,9689498576,42140828624,56291938984551,345982572,92505708,273909356,357795436,496125548,1867728492,439843689964,302019436,1447064428,1313698668,9974716908,1570788376513,55031922625,9714567105,10045919169,318382858887,108382468,109431044,130402564,110479620,131451140,109517060,446109956,11777022212,450779396,320411908,530127108,14540011780,1366979652,1568306244,1532139795524,1533213537348,329599812,1399147332,48350186308,59235224388,1081822020,1299925828,48586509124,45276842820,353654948804,1122458289092,310743025604]
def lit67 : Array Nat := #[114771590,2973714054,2975811206,2980005510,85452422,98035334,133686918,2990532230,383035831942,395941510,12012066438,384914945670,11055253318,92931910,274335558,358221638,497698630,439692710342,302806342,10025063878,56291941671591,1245090734759,86496672,23127456,68478368,89449888,124032416,466933152,49088979552,13745119840,1575100080736,75505312,361766560,328425120,311719776,49087147301,49120701733,1719758117,196754894117,75906085,362167333,1312914469,313975077,9950044863,49087151425,49120705857,1719762241,75894337,362155585,1312902721,313936193,320405168975,9948898135,10012861287,2487419759,480382217,177969106185,362024201,513019145,2001997065,44859395337,44892949769,2083065097,8072531209]
def lit68 : Array Nat := #[2814331904,2816429056,360751594496,454319104,11307080704,11315469312,362362272768,362630708224,362899176448,82280768,1432764736,1836597568,45969064256,46002618688,46036173120,1476293411136,1480588509504,115828736,366598144,370792448,374986752,379181056,383375360,111204352,290510848,533780480,12390004736,295589888,39359989824,1521392142400,50634410048,60298086464,39897122880,60835088448,1539646277696,107545152,400097856,316211776,12087525952,40971387456,1198015040,1919435328,51709067840,14531158848,515531584,1299866432,1635410752,61910410048,473624570304,542356630464,2627826116,14807135748,91653636,92702212,93750788,94799364,95847940,111842820,291149316,12391314948,295622148,392091140,379275539972,1869313860]
def lit69 : Array Nat := #[50639796036,39902508868,1536430307140,107026564,399579268,315693188,12087007364,10244257924,299145348,479500420,12145956996,404691076,12163422340,389476546692,14536789828,512970564,1297305412,1632849732,16684535620,61916041028,14856846788,62504140228,1689280675268,542532796356,91547270,92595846,93644422,94692998,95741574,28018310,72844934,133662342,387929734,11802728070,294983302,391452294,39370459078,59771553734,39993313222,430793798,1265460294,40981619782,38297396294,51719300166,465324051398,6330881281,7538840833,191249356033,159642522881,6150048683265,1861749204737,16463062785,66616452865,5390533387175,14549635158,128553046,324636758,408522838,522145878,1934315606,1570775871958,1346081763798,14779266006,62426559446]
def lit70 : Array Nat := #[52853060566,16979178966,5384494837717,14886041557,211101874133,17037721557,544267953095,14807135362,91653250,92701826,93750402,94798978,95847554,11752084610,111842434,291148930,12391314562,295621762,392090754,379275539586,307944578,467328130,11911486594,11919875202,12659948674,15075867778,9975626882,384107576450,384912915586,107026178,399578882,315692802,12087006978,10244257538,387328964354,299144962,479500034,12145956610,404690690,12163421954,389476546306,3634199810,128244994,324328706,408214786,4171136258,391892598018,15479012610,50265344041410,50299703779778,464277826,1953255746,52790022466,542532822466,91547530,92596106,93644682,94693258,95741834,28018570,72845194,133662602,387929994,294983562]
def lit71 : Array Nat := #[391452554,1230333514,1249797706,1904109130,1539656246858,465324077514,534051942858,1345817539530,307993996,467377548,395681164,471178636,11953085836,9977658764,15212150156,384378043788,14544913228,128615244,324698956,408585036,520438604,1345930789324,461797708,1950775628,1650293068,0xb41c9504e3ff,3637410064,32139536,81160464,102131984,130537744,12246833424,483580176,1570775897552,1346081789392,461858896,1950836816,1651664976,16979204560,1570842902489,5384494940121,465234393,17037823961,544271295519,91546888,92595464,93644040,94692616,95741192,28017928,72844552,133661960,387929352,294982920,391451912,379276686600,1230334280,1867868488,50644379976,60308056392,1904109896,13785252296,40494580168,1311411683784]
def lit72 : Array Nat := #[6534019417,194338175321,1358260569,1157196121,56019085657,4489967378265,399512088,31588888,86376984,122028568,2990408216,349442584,353636888,492818968,84712344,17976216,26889112,78007192,14273084312,11056048984,311515992,446585688,9502873048,21210398,17917214,26830110,77948190,109188382,12246455582,446305566,1265190750,346048350,49188718430,1575100073822,78578270,274661982,446775902,297168222,1263549745,1431321905,1378172209,310644017,1094978865,447089969,296283441,9417729127,35157615759,2311324855,44193817783,2485421255,315898385,357841425,344554001,1575101397521,77665809,273749521,111777297,296231185,9434047759,2354545943,9433294127,2354087223,67404672,11701670784]
def lit73 : Array Nat := #[11718448000,11726836608,11735225216,11743613824,26403712,107406208,11794043776,11802432384,341234560,395760512,15478387584,400235648,433790080,11911502976,11919891584,126786688,345939072,11183586432,11317804160,384107576448,15747021952,384912915584,22629632,75844864,109399296,3021819136,441572608,130063616,407936256,12145696000,496721152,12163177728,389476547840,336549696,285431616,428037952,1245927232,440096576,57084204864,40441476928,45810186048,11047925568,313423936,1097758784,14269544512,302014653888,2925522316,2929716620,2931813772,2933910924,2936008076,105323916,429333900,11777023372,377397575052,341564812,396090764,51181115468,55476082764,506484812,1383094348,1399937100,1416714316,11669204940]
def lit74 : Array Nat := #[1554705412044,10865996236,13820883404,1598047834,1732265562,126355034,345507418,488113754,1397769818,1414547034,1971275354,338846554,71902042,107553626,312025946,438723418,9968419802,14290650074,9502852570,1279380546951,1414202320263,84842864,71670128,107321712,311794032,436754800,1785223536,11073623536,78592368,274676080,446790000,9509149168,45802356617,44101566345,9941059465,14307329929,9479688073,301337208231,2925521666,2929715970,2931813122,2933910274,2936007426,105323266,429333250,11777022722,377397574402,341564162,396090114,15479536386,506487874,1383097410,1399940162,1416717378,1539656246338,364662338,1752976962,56550870594,522014274,1633504834,339565122,289299010,14004771394,399512092]
def lit75 : Array Nat := #[433066524,11919168028,31588892,86376988,122028572,349442588,492818972,84712348,17976220,26889116,78007196,109681564,11056048988,311515996,446585692,9246156247,21210402,17917218,26830114,77948194,109188386,12246455586,446305570,1265190754,1432962914,346048354,78578274,274661986,446775906,297168226,1263549749,1431321909,1378172213,310644021,1094978869,447089973,296283445,301876700655,9417729527,1824109291063,301342320191,2311325271,44102657639,2485421671,9416779383,315898389,357841429,344554005,1575101397525,77665813,273749525,111777301,296231189,9434048199,2354546383,9433294575,2354087671,399512078,433066510,11919168014,31588878,86376974,122028558,349442574]
def lit76 : Array Nat := #[315757336,12011574040,83958936,19041432,26381464,81169560,86138008,9165230552,294281304,503996504,12667183192,276509119960,51896042710895,21087636,18933140,26273172,81061268,86300052,14408480148,445403220,1179406420,286543956,58171314260,74424660,126853460,12671902036,8678698964,445679877,1179683077,287475973,294161669,503876869,396659973,8628332293,275167373191,275301721999,324678873,1145672153,9199331271,302347997,346584797,1151704541,1179652413,287445309,232690487613,73541693,269624637,8598923271,8602855439,27854650,73729850,17966906,14543157050,18383802,31491002,24789946,67408762,8598988887,2151139423,2149861503,2150697095,82073218,349460098,12078831234]
def lit77 : Array Nat := #[12087219842,320820866,354375298,12113106562,133142146,12138288770,12146677378,14272886402,389210109570,389478577794,83959042,19041538,26381570,81169666,86138114,12246473986,14407302402,14277141570,37765243970,286417986,294287426,504002626,12667189314,276509137858,10520361340,1283422588,57094306172,302348924,419789436,346585724,9213486588,9419007996,84345696,75727712,105087840,324240224,345195360,57633915744,14252945888,9169449440,74431328,126860128,12671908704,8678716896,445682953,1179686153,287479049,294187273,503902473,396685577,8628403977,406568757527,275169667351,275304081695,1547179124300,1283417676,48452560460,75586956,104947084,324099468,86646156,14407990668,14279894860,287926092]
def lit78 : Array Nat := #[294340684,504055884,12669929548,276597235660,10796706103,71861362,18385458,24791602,67406194,8598923591,268839297,8602888583,27854614,73729814,17966870,14543157014,18383766,31490966,24789910,67408726,268718401,67223173,67183241,67209357,67406196,73534989,9526071193,73532790,67414134,268739997,268840225,67183121,24814620,16795804,16802318,99840323,106786299,111969,111985,111993,111997,26455688021,26455706457,25566531421,26455804773,25566635885,799004021,59204956784,59206398832,7412764957,237206996841,99905867,106851843,96526443,96526619,226610005,164131824,226628441,656545565,226644925,656562013,226661217,226726757,656643945]
def lit79 : Array Nat := #[226749377,656666477,226767729,226849733,656766837,226870137,226974589,1751153767024,1751155209072,7004646527261,99971411,106917387,96592163,230806357,53507568,230824793,214048541,230841277,214064989,230857569,6850994215,230923109,214146921,230945729,214169453,230964081,6854533231,231046085,214269813,231066489,6857875631,231170941,53674215,215687407,1752227639920,1752229081968,7008942018845,100036955,155310933,134772720,155329369,539109149,155345853,539125597,155362145,4971978787,155427685,539207529,155450305,539230061,155468657,4975517803,155550661,539330421,155571065,4978860203,17259815087,155675517,17262567655,4982202603,4984889627,4985282851,4987576643,100102499]
def lit80 : Array Nat := #[106982931,2269243,2269307,2269379,2269435,2269483,193061741,6178562059,6179086355,6179610651,1385844,6181707859,6182428763,1378902,6183018595,1379172,193301361,1376594,6186295459,1376862,1380470,177873087,6189637859,347162,5561625,176759031,346296,5659222351,71948294,71474822,288185670,71491334,9146719814,292719982534,71327626,285368138,286285898,9153536330,288645706,72091472,286417744,9249003984,286483564,2299573236,285294668,285369932,286279756,9153530188,9236441548,72100182,286419542,9249030102,286485592,293324001752,71872356,72102226,288836690,286412114,9249055186,286487390,71864182,286478682,293324053466,9198612249]
def lit81 : Array Nat := #[71875950,100168043,107048475,835651,835715,835787,835843,835891,835931,835971,151120749,40926150,4836450315,40930762,4836974611,40934864,4837498907,4837892131,40942068,4838678587,4839596115,1288268,4840317019,1289046,4840906851,1289816,4841431147,1290340,4842348667,151360369,1290834,4844183715,1281630,4844773547,40995830,4845953219,1278810,4848115947,5169433,4850802971,4852048171,1279096,67770374,67821190,271473990,67903238,8609979974,275544307654,275552696774,67936138,269377354,8615878730,8616796490,8617583178,8701643722,268650320,8707937744,272196432,275976329680,8714230736,269771884,8636639724,8638737388,270099828]
def lit82 : Array Nat := #[271728716,269379148,8616790348,275762440652,271935308,268659030,272198230,272321110,269773912,8636666328,269970776,268726116,270093156,35380272750711,268661074,272125010,272190802,272318802,269775710,8636691934,269959774,268717942,270094454,269767002,8636718042,67492890,1080417561,268729710,276295204846,35380282122535,2159638712,107114019,96788875,96788899,438863265542,56175298756590,100233587,107179563,852043,852115,852187,852243,852283,852371,852395,26556363629,26556605297,821371527543,821371789695,2218555398,2218917510,8876842310,2219474694,8878677574,284151019974,2220523402,8883396426,8885494090,8886280778,284381711306,280381264,8892179280,8984763344,278226028]
def lit83 : Array Nat := #[8909269996,280978804,8882077772,8883398220,8884570188,8885487948,8886937420,8887593036,280389974,280775254,8894147414,278228056,278424920,280915544,284809566168,280972132,8904372324,36484079411319,36506091708543,280392018,280772946,278229854,278413918,280907358,1140816781511,278221146,69606426,280904538,8902016366,8991162862,36508248957231,2226813112,8907900024,100299131,107245107,96920211,200656992,6421019642,850345222595,200658046,850348499467,850351841867,54925213792,100364675,107310651,2957779,2957851,2957915,2957979,7657972147,1739104,7658693051,1747578,7659282883,1748860,7661904387,1740158,7662559755,6962561,7665902155,6964509,7129653847,54958833760,54958966880]
def lit84 : Array Nat := #[100430219,107376195,97051299,172204821,397188,1576518,43061490,1576788,172262237,1582938,172274529,172327781,1577046,172348189,1583714,172366841,1584220,172381033,172452641,50453476,5519073875,1584990,172485489,172555129,172567421,5524447947,13748150020,100495763,107441739,87321,87405,87333,87425,218344213,218366957,1320006,54596338,218401629,1321050,42020844,168095729,218467173,1321302,218487581,42043868,1322356,168202237,218592033,1315172,1315422,1315702,5294453,42091000,1322537,1311098,69885700,8882998084,8884183364,279792708,2221473668,277963334,278029126,278089030,280120902]
def lit85 : Array Nat := #[280388948,8897941332,69969498,276916058,284994121196,8894634966,8896732630,8898830294,280121430,8972235746,8897948258,69970780,276917340,8972261860,2238835678,276918110,69973368,100561307,107507283,28917,918067,918131,918195,918283,918339,163820309,39906756,163843053,39912390,40965362,39917012,163877725,39921114,163890017,39924204,159709169,163906329,163943269,39937494,163963677,39942626,163982329,39947228,163996521,39950836,159815677,164019053,164068129,1257060,5250769491,1257566,164100977,1257846,5033333,164121381,161096303,164170617,164182909,164209537,5256143563,4981033,1245818,5256995547,159490823]
def lit86 : Array Nat := #[5125956391,2153348868,8614693700,8615878980,8616791108,2154397572,275783412676,271475270,271606598,271666502,271797830,271868998,272065876,272125780,8710067156,268461658,268592986,8635017306,8632479212,8596828140,8687016918,8691211734,8693309398,271798358,271870294,8705897442,272132706,8710092770,268462940,268594268,8632505844,268660084,8705923556,8708021220,272191844,8590584798,268595038,8635011678,8632531958,268653430,268465528,8594800632,1104966705823,268660265,8641298810,100626851,107572827,97248075,97248099,46204358,37820146,46208980,46213082,151309153,46216172,4842283483,151325465,151333877,151382813,46234594,46239196,151415657,46242804,4845691427]
def lit87 : Array Nat := #[151438189,4846346803,151487265,46265310,151520113,46268918,4849033827,185087861,151540517,151589753,151602045,4851720867,151628673,4852441779,5826857,46310906,4854407899,4858864451,3562667780,14251969348,14254066756,3563716484,14260751686,448424796,448427384,100692395,107638371,836083,836155,836227,836283,836331,836435,836459,572769045,143202546,572855065,23163232743,573070117,18338570867,181053434,23178699567,23178961719,2488958724,9957133124,9958318404,9959230532,2490007428,318741474244,318779224004,9963823686,9965003590,9965915462,9966702150,9967232070,318972167110,318988944838,9971164500,9972076372,319131554772,319152526804,319169304532,9975752282,9977456730]
def lit88 : Array Nat := #[276349658614,276366436342,67788704,8682811360,8687006176,8607314912,34437658585,34781593561,34454439901,34798374877,277438915055,275892493260,275930242508,275959603148,8624526924,276001547212,276022519244,276039296972,8628983630,8629895246,276181907406,276202879438,276219657166,1083508193,271145306,271342170,8687032794,8607341530,34437765093,34781700069,34454552381,34798487357,277442585143,276127406570,276181933546,8631343978,1083509225,34541105641,271146324,271336276,271474260,8607367636,1076198721,34781804353,1076724205,34798589933,277445862007,1083540805,1105214373701,1105315039045,271147628,271475820,8607388140,1076171249,34781888497,1076696393,34798677833,277448680119,67836216,8607406072,8609743575,1102554063583,277450973927,277452743439]
def lit89 : Array Nat := #[277455102791,107703915,852475,852547,852619,852675,852827,852851,852859,8890211381,8892313141,1138382604085,1138466492213,8897556537,1139003377465,1139104042809,1139187930937,279336310,284922815478,284943787510,69902240,8953343968,8957538784,35519789017,35863726045,284595676108,284616648140,284646009292,8897550158,8898461774,284776036302,284797008334,284822175182,1117324769,35612221921,279599450,279796314,8957565402,8959663578,35519895525,35863838525,284776062442,8899910506,284822201322,1117325801,279600468,279790420,279928404,285073867220,8959689684,1110015297,1140647802689,1120764397,1117357381,279601772,285073887724,8959710188,1109987825,1120736585,1140949890889,69949752,279922296,279995768,8880276183]
def lit90 : Array Nat := #[36514161288007,107769459,97444595,0xcd9daae6df3d,100757939,26690833229,201572694,26690937681,201572952,100823483,1906256,197514061,1900642,1906774,6321496987,197618513,60939228,6324380651,60943832,6324839411,6327067699,60964860,6327460923,6329754747,100889027,107835003,97510315,97510403,97510475,31485682563,983948109,31486927763,43092438,1350266,172396533,984052561,1350744,1344366,172500985,1352560,1352789,5414397,1345406,9991445968,9939017680,9966310992,312694626,9971679330,78184790,312957014,310860154,10006157788,319093857244,78185048,10014551512,310861166,78193020,310862448,100954571,107900547,2499507,2499595,2499667,2499779]
def lit91 : Array Nat := #[2499843,4843529091,36791760,151380813,36796898,4844774291,36801494,4845233051,36805114,147232757,4845953963,151485265,1153884,4848116715,36827608,4848575475,1154670,4619769,4849230851,147858439,4850803763,36848636,4851196987,1156208,146940999,4852048971,146973775,4853490811,4594005,1159933,4854342795,1157246,4856112315,4857488619,9184041936,293101723088,9190334416,287266384,9194529744,287594338,285491298,9137911778,285622614,72128598,293500193238,287857018,288053882,36920791029,9202948572,9135840220,9137937884,285622872,2308042200,9171885144,287858030,288047982,36920895481,285630844,2308063228,287859312,288056176,288056405,1153801725,288442238]
def lit92 : Array Nat := #[101020115,107966091,79301,79317,2532619,2532651,147168177,39938000,147188537,39943126,39947736,147221309,39951326,147233717,39954418,147243841,39956990,147254085,147293001,1253458,147311437,1253722,147325777,1253980,147338069,1254250,147346265,1254516,147356509,159940353,147395425,39994836,147407717,1246304,147422057,147434349,147444593,147479413,314786,314924,147506145,147516393,160100217,147549165,4990221,147561457,147571701,160155517,147614713,147645437,10536704976,10538802640,10540900304,10542997968,10545095632,10477990870,10549294550,2645657048,2646706136,10478016978,10549320658,2645683162,2646732250,10488511452]
def lit93 : Array Nat := #[336567336412,2645704148,2646753236,10488531936,336567374818,101085659,108031635,26305,26317,26333,836771,836819,836883,836915,142975921,34695632,142996281,4576469907,143029053,34708958,143041461,34712050,143051585,143061829,138868665,138876861,143100745,34726866,143119181,34731482,143133521,34735068,143145813,34738154,143154009,34740212,143164253,138970881,138979273,143203169,34752468,143215461,1090912,143229801,4365573,143242093,4366601,143252337,4367833,143287157,1082722,4585645187,1082988,143313889,143324137,4332921,138683551,143356909,4335885,143369201,143379445,1096317,35095759,139830511]
def lit94 : Array Nat := #[143422457,34981111,34997503,143453181,34899247,275892493264,275930242512,275959603152,275984769488,276001547216,276022519248,276039296976,8668148694,8672343510,8674441174,276202879446,8676539350,8601044440,8603142104,276328712664,8605240280,8607337944,8611534302,8678643678,2177997278,2179046366,2171708914,2172758002,8613638142,8615735806,8665886649,8668174802,8672369618,8674467282,276202905554,271147090,8601070554,8603168218,8605266394,268984666,8611560412,8678669788,2178023388,68100700,8680770026,2171735018,67904362,8613663732,269247604,8665988865,8601091540,8603189204,276328759764,8605287380,8607385044,8611580896,2178043872,68093024,8687023877,271620357,34454742793,34463133449,8666077137,8678708194]
def lit95 : Array Nat := #[2178061794,17026466,8680808940,2171773932,16977452,34454814693,34463205349,8666148729,8687150861,271590669,8666204029,277320885511,101151203,108097179,852939,853027,853099,853211,853275,853307,853331,151386937,38895574,38900184,151419709,38903774,38906866,151442241,38909438,151452485,4846740411,155656125,151464897,151491401,38921682,151509837,38926298,151524177,38929884,151536469,38932970,151544665,38935028,151554909,155750145,151563205,155758537,151569357,151593825,38947284,151606117,38950368,151620457,155815685,151632749,155827977,151642993,155838417,151651285,155846617,151655389,151677813,38968290,38971884]
def lit96 : Array Nat := #[4854539403,4854867091,5134729,4855129243,163587231,4855325859,4855915699,1278564,4856308923,4856636611,5115193,4856898763,164406479,4857095379,5260371183,4858012915,41256183,4858275067,163718399,4858995971,1279604,4859258123,4859454739,4859913515,163816751,2155445660,2155738268,2155969052,8624656220,276005741532,276026713564,276043491292,271739437,34520144173,34806816557,34815207213,269777025,34546790273,34362242945,67149486,8712198126,268658798,8645090798,8682641285,34395824005,34404214661,1101203497903,271739212,276160961484,8701730252,8703827916,8632003148,276232266700,269773662,8634618462,269904990,8590586846,276383266270,268594518,8712224214,268660310,8643019222,8645116886,277847860223]
def lit97 : Array Nat := #[1100938208255,8603177968,276647516144,34429503281,8632548824,276307787736,269905752,8590607832,276383287256,268595290,268653402,270102874,8645137370,8683889735,1100940895303,8603199968,8644850784,276647538144,8605300210,8607397874,68067106,67166114,8645155298,271340853,1074913589,34404474677,34421272457,34429663113,67830116,8599034852,8601132516,1075703097,34429718329,1101752362231,8605350388,108162723,836563,836651,836723,836899,836931,836955,836963,278423662,1141200380847,1141737710519,284780256716,284801228748,8900569676,284826395596,284834784716,8904633438,284977395166,278425174,8984855510,8986953174,8915653616,285241645040,285250034160,35671015217,35679405873,35964620593,8904634200,284977416152]
def lit98 : Array Nat := #[284985805272,285040332250,278418266,8984875994,280851034,8915675616,8913417312,285241667040,8914072928,8917775858,8919873522,280983154,36519523902559,1136375424095,2226880290,69607330,8984893922,280843362,35645808949,1141208769679,35511084191,8910913892,285178781156,8912093796,1114762553,35511903439,35511215359,8917826036,8919923700,280970868,36519530325263,1136381846799,101216747,202494546,26808494997,101282291,108228267,3059601,3059613,26825159565,50659128,810540357,202626938,400501586,1601655378,1599565160,1599565930,101347835,108293811,3089811,3089891,3090019,3090107,168262541,5384988019,1387602,5385446779,1388136,176697149,168315793,5387675075,5553473,168377237,1381226]
def lit99 : Array Nat := #[5557657,168403869,5390362131,348088,5526853,5391214115,1376634,5392983643,311650678,10039712758,78621522,311775826,319270023122,310472040,10052304360,40251172669,10062722881,39907295041,310472810,10052324842,78536504,1257889093,314464122,101413379,108359355,2434459,2434539,2434611,2434755,2434795,143098765,1157750,4579747187,36828114,4580205947,36831720,4580599171,147339069,143152017,4715111823,4581189011,4715439511,4582434243,147396417,143213461,1159530,4583286227,147423129,143240093,148514271,4584007139,4585121299,36870136,4645189,4585973283,4586300971,4720551471,4587349587,36887546,4588070499,4648353,4589446803,4590429883,55498074486]
def lit100 : Array Nat := #[380066892,377905230,378036558,378167890,388195027416,377906000,378037328,378168660,12128349014,101478923,108424899,27889,886259,886331,886387,27753,886515,155683809,1187660,4982465907,37877198,155716581,37880786,4983317891,37883864,155737065,37885918,155747309,151553809,151562065,155786229,37898192,155798521,1189460,155812861,1189984,4986398171,1190242,4986725859,1190516,151650133,4987840019,1181526,4988298779,1191268,4988692003,4989019691,1182072,152577591,4990068307,1182556,4990461531,155962201,298810,4732253,4991837835,4992165523,1189473,151004831,156035941,151594695,1189997,8938707404,279469132]
def lit101 : Array Nat := #[8944999884,279600460,8900304460,277307470,279798094,8877896142,8959685582,277570130,8968076754,2246180818,8886288850,2234649560,8859028952,8892584926,8896779742,8942812945,277308240,279798864,8877917136,8959706576,277570900,8968097236,2246201300,8886309332,2234670560,276850528,8892606946,8896801762,2235725300,280259414,2246219222,277694038,285120045540,2234688484,276842596,8892624886,8896819702,2235743224,285120059356,2234702300,276843100,2235757050,8943101717,101544467,108490443,902571,902651,902779,902867,902907,902955,143102945,36824524,36829134,143135717,36832722,36835800,143156201,36837854,143166445,147361553,4581582235,147369809,143180785]
def lit102 : Array Nat := #[143205365,36850128,143217657,36853204,143231997,36856800,4583810523,36859874,4584138211,36862452,4584400363,147457877,4584531443,4585252371,1158230,1158756,4586104355,36877814,4586432043,1159032,4586694195,148416055,4586890811,148448831,4587480659,1160028,4587873883,143381337,1150074,4588463723,4602205,4588660339,4723500687,4589577875,1162849,146843295,4590036643,147302055,143455077,4605205,4590823107,148580039,143469417,4591478507,4589933,4591675123,276131600844,8630033484,276186127820,8631475532,8632000076,8632262476,271343694,271475022,8689152462,8693347278,8695444942,271802962,276446182866,8615755730,8619950546,8701739986,276534266328,2180123608]
def lit103 : Array Nat := #[8592690648,8622051288,8626246622,8703841758,8705939422,8678573841,271344464,271475792,8689173456,8693368272,8695465936,271803732,8615776212,8619971028,271935060,2180144608,268527456,269445216,8626268642,8703863778,272066914,8594814452,67807860,8638950230,8615794134,269370966,271927126,2180162532,268519524,8626286582,8705979382,8594832376,67799416,2180176348,268520028,269437788,8594846202,16953146,67806817,34379458325,271204629,101610011,108555987,918963,919043,919259,919299,919347,919363,239646545,7669015983,239734613,7671768575,564910937,239861597,18077738619,564984677,564999017,239955821,18081343275,44736175436,44736699980,44736962380,1431591052748]
def lit104 : Array Nat := #[276358432119,35377594951031,269646461,34538524541,34546915197,1080635665,34588876561,34874091281,1099865056663,1100133557655,1105247928085,1105432481557,1105549926165,1105583482645,1078569241,1088239897,34538606361,34546997017,270167124,8644972372,270232916,8718544852,272584818,268529266,8594815474,1107115894255,277314856431,2159770278,269643622,272068710,8634669542,8636767206,1106154923551,1106580596263,1106849162791,277317150263,277854217791,276538513396,2160623412,8643408756,8643671156,272585064,67133352,268596584,1081167233,270850433,271339909,8667276959,277857363623,272595294,268532318,268589406,1081147677,270855453,271380873,270295693,270858637,8683093905,101675555,108621531,755131,755211,755331,755427]
def lit105 : Array Nat := #[755467,755515,755531,755539,833183147679,861638584019,284784772463,35652055313,8913022036,8913538900,8913939796,285254250452,285258445268,8914849906,8915250802,286576207359,2226911910,36520063067703,2227765044,8914850152,2228813736,8915636840,35665730945,35666743685,35667268997,8955569791,8914860382,8915253854,8915507550,8915638878,35664101661,1141302435613,35666784649,35667275145,8956847831,8916034189,1141336014737,35667248529,8954914559,2239006495,2239072047,101741099,108687075,3073833,3073837,26942716705,26942743333,203550546,6513402842,50888480,396299600,12662176402,50651459930,1620846499808,101806643,108752619,98428803,98429051,235488033,1412688,1420120,235514661,235524905,1421394]
def lit106 : Array Nat := #[45262298,235596701,45267960,1421920,5795735543,235652001,1413498,181159845,235725613,55699459408,445581490834,101872187,108818163,3057547,3057675,3057755,3057795,5253588827,164186913,5254440811,38953432,164213541,164223785,4987021191,5256275883,38967762,38971354,5257127867,155897753,164295581,38977016,4989315023,5258504171,1225568,5258897395,164350881,307130,155822087,155996069,5260601387,155953199,155985975,164424493,155199575,39078015,296963408,74426960,294866512,9444154840,295201624,293621622,295846293,2361031314,74428242,294875218,9446879578,9444172762,9446270426,38070304665,37583767449,2366815224,73785120,295203424,73961850]
def lit107 : Array Nat := #[295888177,101937731,108883707,2205587,2205659,2205795,2205835,2205891,4582565723,143217441,37901776,4583417707,37905368,143244069,143254313,4584400771,4584531851,4585252779,37919698,37923290,4586104763,143326109,37928952,4855162831,4586891219,4855359447,4587481067,1193056,4587874291,143381409,1193338,4588464131,152774663,4588660747,151660559,151803813,4589578283,4858046511,4589840435,152840247,4590037051,143455021,4744497,4590823507,152938583,4591020123,4591478907,153036927,4591675523,4592068771,322194768,327985810896,322267728,322326096,10243167184,328094866904,322464600,328124228056,320433270,322654070,322727286,1291403669,41028663701,2562390674]
def lit108 : Array Nat := #[310594908,311709276,310660956,9983869558,311913590,310726774,10041864184,10050253816,311913830,310734438,310792536,310858328,39790848047,310800986,310866778,102003275,108949251,2402203,2402411,2402451,2402507,2402523,4717242211,4718094195,147450877,4718815115,4718946195,4720388027,4720715715,151725965,4721174483,4721305563,4722157555,4722485243,1184600,4722747395,4856997895,4722944011,4740393,4723075091,151726103,4723861547,151824173,4724320315,4769169,4858701895,4724844619,4725106771,4725303387,1186170,4725434467,152873063,4725762171,1186684,4725958787,1181822,4726089867,1190549,4726352035,1187481,4726679747,1191069,269707620,8640253028]
def lit109 : Array Nat := #[8634651620,8636749284,1106237814665,34773501833,8701766102,8644979542,8643046870,8710156246,8647243252,8607397876,2169666036,1107384330119,276912203655,8639070556,269700444,269832028,8636767196,8701784056,8643064824,277719541703,8653578125,8642489702,8693407206,276597235686,270225752,268980824,67797848,8653514759,271323433,1081434413,270406957,8683042705,270234202,268989274,67810394,270366312,67614568,67844218,270359164,67602044,67831678,102068819,109014795,919459,919667,919707,919763,919779,919787,35805668,143237001,35812310,201978877,35814900,35823580,35827190,35830264,4586596295,6465873867,143339405,4587186143,35840998,144156663,6467381243]
def lit110 : Array Nat := #[4589414439,143437613,143443857,4590331975,6469740619,35865050,35867112,6470199387,35868666,4591380591,1121406,4516245,6471248035,144550055,6471379115,4518297,4487581,143632591,6471706843,36030687,8957611492,8908819556,285216500182,8913546070,285245861334,285254250454,285258445270,8917776372,279920988,8910389878,8914850136,278680152,280642392,8915637080,1115230505,1115510057,8955570199,8914858586,278688602,280654938,8915645786,280721000,280786792,285325608936,278820986,278878586,8956717159,280713852,280774268,278808446,278874238,69970581,69967513,69971101,102134363,109080339,98757075,8277584,8278098,33143041,27043546017,27043619753,1787694661968,1787697414738]
def lit111 : Array Nat := #[102199907,109145883,4106571,4106675,4106715,1871696,59942866,7673669911,26129361195,239826689,816565153,239857457,26131458419,239872383,816638889,11323162960,353520976,11324345936,11325915730,355494994,353914962,1457694238983,1450178373903,1421980929,1415690497,1416185253,102265451,109211427,3156307,3156411,3156451,3156499,40016848,40020434,5123336463,5123598615,5258570027,160136961,164352929,4984229,5259553091,5001521,5259749707,159525199,5260667251,160147831,159558015,5261126019,164426665,5261912491,5037485,5262109107,5262567891,159590871,5262764507,5263157755,13202342224,411258192,412372560,411324240,13205094994,412576850,411390034,422613526482]
def lit112 : Array Nat := #[347563086,344477774,347825742,21720222,344543838,347237204,11113520084,11115617748,86879322,344550746,1411258444151,86881884,102330995,109276971,2894275,2894315,2894363,2894379,35823082,35826668,35832286,35834350,4499821,35840468,4722485563,1125978,4722747715,4504849,4722944331,4505877,4723075411,4506993,4723861875,4724124027,4463913,4724320643,144353671,4724451723,1127541,4724844963,1128540,4725107115,1129072,4725303731,4518189,4725434811,144615871,4725762515,282146,4725959131,1129009,4726090211,1123449,4726352379,4726483459,1120381,4726680083,1122433,285040350186,8955532778,8957630442,8959728106,8961825770,8910261612]
def lit113 : Array Nat := #[277302892,280322668,70067052,280519758,280645710,280782414,8986998222,17534110,70160990,2233647070,278227054,69600878,278941033,8910924628,8873761748,8970231252,2242043860,70134874,70167898,2233660890,35612520209,8909485841,8926269205,8935516535,278449449,8927193479,70137436,2245213148,69810012,278231408,69601392,278981933,278232674,17403298,278930737,102396539,109342515,2140515,2140619,2140659,2140707,2140723,2140731,38980590,155932525,4856047915,38986708,4856768827,155983637,155987825,4858145139,156020521,156030837,4993051031,4859128227,4859586995,4859783619,4860045779,1217634,4860242395,4860373475,156082041,4860439019,4860635643]
def lit114 : Array Nat := #[4860766723,1227901,4860832267,39307791,4860963347,4850049,4861028891,4861094443,38980143,8643535468,8644584526,8645103694,8645502542,276664333774,276668528590,272585310,276710474206,269903982,68093550,1073827177,34555510633,269920621,8642620244,276601429972,269773914,272592218,8647208538,8716547857,272547089,34362625813,1079886101,269927793,272506153,67482741,269776476,8722791388,8647079772,8647211100,269908336,68094064,68139632,1073868077,1079898413,8638081471,269909602,17026466,17034786,1073816881,269974065,67478649,67475581,67477633,102462083,109408059,3096389,27127434117,26238293817,27127507773,204996210,7172539565877,102527627,109473603,3098533,6869609039]
def lit115 : Array Nat := #[564908933,6869936727,18077543011,214718261,215558799,6737209,6738313,564982589,564997013,421298,565017413,565029789,7176423491381,102593171,109539147,99216131,5124418115,160160645,5125401179,5125597795,5125728875,5126515339,6823225,5126974107,1717389,160234301,160248725,5128088275,429618,160269125,1718857,5128743675,54823679,160281501,1710105,160291749,1712205,56100397377,102658715,109604691,2927227,2927331,2927371,2927427,5392919107,5395016331,168624957,168639381,5396589267,5396654811,4346994,168659781,5397310211,168672157,17389985,4357145,139447079,168682405,17367373,5397900091,5397965643,4347561,14033466509,14033459225]
def lit116 : Array Nat := #[449059015479,102724259,109670235,3104573,26305402681,849870085,0xd13da1ec47f1,102789803,109735779,3106625,3106677,3106681,967596017,967606017,30257465,30245233,984412933,984427325,31502134211,30229797,7695093,31502724075,0xd15da2ec47f1,1798405125889,102855347,109801323,99478451,99478491,99478547,181166065,181176065,181184313,181190513,5700009,260897541,8348986267,260911933,260916033,8349641667,5671205,8175093,181241641,8175989,181971927,8350231531,5800127471,65113075,45566967,8178041,1410733,1725250172673,54101049089,1725350844217,423276857,419856753,1725350895397,423249189,104958505,102920891,109866867,99543995,99544035,99544091,99544107]
def lit117 : Array Nat := #[185372417,185380665,185391017,5932575623,189596421,6067350427,189610813,189614913,6067743667,6068005827,185431845,1483509,5770537,189635445,6068399067,5934214111,6068595691,5934410735,6068726771,185707511,6068792315,185150463,189653881,5804461,6068988947,185183255,189410339,46140455,35461560065,1141184954113,1141201733377,35587401529,1116832113,35595796337,276887977,1141252120357,1116554533,1112115493,279202345,35595847465,8859986903,2215070711,69207725,102986435,872375348283,872375610435,872375807051,851950973,206043825,206030465,103051979,109932411,99609699,99609739,7275047995,7275506763,7275637843,7275703387,7275965547,1778301,7276293243,7276358787,7276555411,7276686491]
def lit118 : Array Nat := #[30510513,975776935,7276883123,30511489,7276948667,975809727,7618809,14075050673,14075037313,103117523,109997955,99675443,825198981,852999677,6601788695,27296083243,56337515909,103183067,110063499,99740931,99740987,99741003,99741011,573405061,5595901,22912658675,573415353,22912724219,18349354239,22912920843,18349550863,573680919,573123871,22913248555,573713711,22913314099,573156663,715795779,143134023,4766204518277,4656547205,4652108165,1164200457,148875609865,1161872825,4764019911951,9295056151,9294630191,103248611,110129043,779746,826248517,826231177,6832224490,27328900029,14100216389,3525050762,10823,11099,10827,10079,11375,11695,10883]
def lit119 : Array Nat := #[10483,10499,10547,10603,11107,11611,10205350051,84381128000923,589257860808,0x890419d75e52,0x44a07dd00e3d77a5d6abd59,0x11281f25d00e3d77a5d566a,0x502fd91428af31,0x4458bfaac8e3d752,0x26205fb2285831,129225307473,0x789822969c3f2a54ccf6dac374d64e70c994d9668af,0x112608d4cd1005c8bf747ead3872394da643fa16d2d,588459466450,0x1e264ce56d5a23f35751,0xcc44d5e63eca677,0x2228117fc8a12a6ae054a49fb46,4807685469032842,0xe492f094a1975f0,0x2e6cacb2e3c529f,0x4450c908e50918a,0x33047a6636518e01057217,0x7e417d34b94e09dbaa8b,0x5cf9596770c529f,0xb9c4df04f40da7130c646a80,0x2248883331aec09d3192,0xcc9fae2026be657,0x181869524e66375,0xb9c4df05b3cd300d50e9c3250387b930c0,0xbd9348e8cf326f,0x5ce26f82d9e6980746a8e2618c940c0,0xb91211e4f29da1c52f74392d2fb5aba70,0xe9d2b4ff961dceb22c0,0x440df8eec70e7eb,0x111408d4c40164c88a12d1b46c00395b69fb4b4a,0x22290af9e79abc621711425a06cedc6c00,0x88a42be79e6af1885c4509681a6f31b0,0x337c6a0a31c03cf0c77ca,0x3c4df511c2357817269807434638640,0x22290af9e79abc621711425a069bcc6,0x44999e79e4cc401722284b49db815a5a626bf,0x505f4027b80fc3be5382a8b,0x88a05b10dd4409530d00a2d31c1863be13b34ac23,0x780a01d7d0306127b84ecd2b51d943bf3c7b5ed,0x88a052bb10988109681a0229caad31,0x8935d4254f4c92d386670e6bf,0x330401d731e7c5,0x1e26f8221417d00b4eb9a55965ddb5e1,0x88a42be5762178c4084b40d,0x1704990b67b269807621aac18764a40,0x2e08a1edc3a35463830eca8c85e3cf3bfed,0x5c1140a5764178c42e2275288631,0x5ce3e3d92a39654642f38fa9dde1,0x17045255eb9a601d1aa386488e45759659a8c85e71e1b3,0xb822814aec81378c42e22752886,0x4421ca84ddc4030979f6704a,0x5c10221a07e53b425104e4b4bf0,0x4498221a1377101725aca70c915d67769706d4a,0x5c1140a5762178c4084a2]
def lit120 : Array Nat := #[0x5600260a11c39041192,0x13d7ec4b46f83223e6d6a92c,0x1002a37a100c3b911f26f3aa4,59743673173,0x80151bc473c508061d20ec6417f9,0x158009828470e41046,0x40bd49ed3dbbd5b3ecd7d12,0x27a41d8c463ce953,0x3b30ecc48aa4fff019dbced03,0xecc3b313d4d20463bf542c9fe8fa6,0x10361fbc07a9aba40887be3bf542c9fe8,0x1a500260a11d5c39041,0x4009841b487a7d59af03fd12,0x11377a7d587752c8b52c,0x8aa6cef0adee4c8e1744d1471d,1190243033103,0x454853677856f720ee541c2e6,0x1002284388536e9de1216f7da57f9076aca8,0x4008a11c3906dfd206,0x81b30da43d2c27fdf581fb01db964071cb6c,0x1a500260a11d5c390,0xad424ad2ecd446724768531cd29755,0x158009a11e83243534630ea7fd768,0x2b00134f517c61d31543873879bba94e6,0x273cbb319d22d5c088f387e1e6e,0x1a16a58ea1cb2b2cde659f41fa9,0x2b0013451cf74a4c090ca0e981b3,0x5600269ea2f8c3a6449b8ce6d66,0x139e5d98ce916ae05d7b5e1e6e,0x5600268a11c39ee941486,0x15800982847570e79052,0x200a94238f34dd04864188af2d146,0x8013c3f78083b1905cae67a9ac2fa2e,0xb27c96051641b38cae69ab1b,0x5600260a11d5c39e41,0x94e0faf4e264e46,0x203ccd74b85d9cffcf6e,0x817bc073d4534603f1cbcb3e8,489927860014285,0x2012b52c74a64f71659f3f731764cecb3a9,0x40bd60a11c39e6dd12,0x4008a71e6d206,0x4c2fb54da42428a5ec4438ece32d321d138749,0x8011d5369090a297b67196990e8,0x69400982847570e,0x1a115d9f101aec9a541e1b140bee86208cb3ee611,0x2005b3e2035d934a83d64e1b118c0bee8640cfb,0x802bb3734c0bee9217fe25276caa8b,0x200aecf880d764d2b270d8a05f7441195111,0x1a14191703a0ecddc98666391,0x1002d9f101aec9a541eb270d88c605f74320,0x80130239e20302a83d2,0x80151bca11c40622260,0x402bfaddd146de4272babe,34408122470,0x694009828473c406,0xf85a7a6222648bf0,0x1002f0b4f53584f77eb67d85feacd7d3860,0x201689dd16a5bb848dbfe,0x694009828475710,281623227778950,9062057559937874,7406320535805276,0x801317232091ca02c003f26bf3799c2e4]
def lit121 : Array Nat := #[0x400981064123940580068,0x158009a28419048e52c603046a,0x2b00135130d8809823244c77ce4d6d66,0x401530259517e,0x200ab582540f5014c2ebb3dcd6d78096545,0x40b9c98414bcf1dfb380e3b2d680fdbc6a9ff9,0x626149b00fecb530ac1769,0x40684c12501524640648ef9cd9cbc071c0ff5b3470ef80ffe,0x158009a28419048e52eb19d80c11,68808956260,0x92c4c29202aa457b2b7959717e85,0x804ad5cc5930a80a9202aa4579bb9cd95bcbc628e9fe,0x4009a2ae5261a07a89202ab3773935ad665ce1ed78,0x5600268ab94987c681ea24c79c6405559ef3773935,0x5600260a13a19048e520,0x1580098284e86412394,0x222fc22007f0e297335,0x8010c8517e54cabe,0x1c3c641cfc6aa2eab18169e3ad,0x8981ce2fb27f,0x5ab9c3c641cfc6b8aa2ea331c35ec,0x8013420c8447003e4e2563665c4c,0x3dab27eb20390d098335,0x5ac3b684f20e7c66368e5aac,0x5600260a13a19048e,0x445f844d303a268d2a772c9f8,0x1a1e8368ffa193bf52619b24,0xd092f430698f81f7aa8ffa193bf5268066c,0x560020d8bc4d9f53c993bfb19a08f3b7ce4,0x2b00115d0c1b118f947f696e9bebccefd4,0x1580098284e86412,0x8153a22a8d2f30e6c,0x2004310a00b4bcc39,0x2004310a00b4bcc,0x10114afffb1279df8ddc86c,0x206c22fdd877222a80a532672e5a53e8,0x8011420cbf7214b8078,0x400841885016c406638c,0x2449db9250cd7eb7f19,0x9ebc0160b94c3ab,0x100210621405b10198c,0x2004509d0cbf7214,0x206c26042ce08494acae54c3ac35,0x40d84c17ee42ce08494acae54c3ac,0x40d84c1021670424a56572a6212ce,0x8abcb0ec4ba9592933c35,0x103620246af562c49ec,0x206c26058f2c3a046eace08494acae54c,7720675184221,0x76a37a047cb13,0x18e38abd8962b70929fbc01fd35,0x5600260a13a190,0x40086aa25d9d33e,0x200ae0f2573c975f8,0x5600268419e4ae31e64,0x158009a28419e494ba74c,0x5600268a13a19e494,0x158009a284e86792,0x4008a13a18805,0x81b3c404972cc,0x57dea2525cba0e89,0x121906a28a12534379f172,0x57dfb0abcb0e428b61d9c612534379ce,378234552733318]
def lit122 : Array Nat := #[0x5c5850e73f7f982e9df,0x402568b525d3c1c29facc439d87179fbc91fe,0x2012b05a92e9e0d6ff0a7eb310e73e735,0x40256042d4905d3c1adfe4df0b27f30e,69066979,69493023,69558559,69558567,69853507,69886279,70082887,70607271,72016459,72540747,72540755,72573591,72704663,568054,72704679,73065163,73097935,73425615,73687767,73687775,73491199,24717,102797,3285995,2374545,2390929,2390985,2378641,2394929,2378697,2407369,2407217,76112967,2419505,76604539,3777659,3777667,76637311,77030527,77030543,76637319,77423751,77423759,2409421,2421709,78013743,689515,3810667,3810675,2477009,2495441,2495245,2481105,624882,2480909,2513677,628466,79390167,631538,79947283]
def lit123 : Array Nat := #[80406035,80406043,79980055,80438807,80438823,79980063,80832031,80832039,80832095,80504407,80897639,80995987,81651355,81684207,81946359,82044691,649954,649954,2601881,2685849,2685917,2603989,2605937,2689905,86075335,2140039,837511,26201,83519375,755607,674042,646370,654562,2618325,2585497,2630613,3909547,83748779,83748787,83322799,83781551,83781567,2630621,84174783,84174839,83847151,84240367,84338731,84928563,84961407,85223551,85223559,3942563,592123,592123,86501643,88795403,88795451,676326,694246,88860995,86632731,88926491,2779109]
def lit124 : Array Nat := #[19566,108845,19802,20342,27766,110905,24416,111993,2809729,2811713,75117,17517,559423,78117,67877,67885,79217,81269,68981,68921,3123539,118137,2730331,85377,119105,19524,122157,79145,2599299,87353,123201,679876,16452,65833,2743041,23553,756191,688604,24924,3189251,17037,17037,28817,16529,16541,106901,20117,641695,107929,18073,576167,108937,67977,2173627,109893,117061,2206307,2206411,3582571,3779283,2730715,3812067,27504,7856]
def lit125 : Array Nat := #[1002179,87457,26434,16706,16752,112901,18437,592631,706504,28744,115133,3910547,29248,7808,31429,2796451,92990379,93055923,3943355,21568,30286,17486,70101,718278,17734,2272211,120145,19025,19161,720330,92400627,1002555,20497,20497,88341,21013,21221,691335,691367,2305199,31056,31312,125273,94203111,937199,738802,31602,4042003,31826,31826,2862467,2999133,25181,806343,953791,953807,31989,32505,91645,819291,835691,704667,721067,852155]
def lit126 : Array Nat := #[24093,23069,24605,622827,885003,16481,18017,541003,688499,819643,836043,2367963,705027,721427,852515,6076,5820,6204,623187,868963,885371,557731,4158,4542,7742,541395,21605,705411,721811,852899,6052,7076,5796,6180,623595,869371,885779,558147,754779,4134,4518,7718,21094,541827,591003,607435,21025,21537,6038,7062,5782,7574,6166,623987,869763,886171,558547,755179,4120,5016,4504,7704,21080,542235]
def lit127 : Array Nat := #[591411,607851,5288,5416,18024,657051,25193,29801,7198,26974,703214,28270,704238,4634,28506,706778,707830,708342,709344,709856,558955,755587,4108,5004,4492,7692,21068,542643,591819,608259,5290,5418,18026,657459,936019,6316,7468,4254,19057,5252,5380,20521,6300,5120,22080,731328,731840,732366,732878,733390,733894,734406,734968,19013,5250,5378,17986,5168,6280,7432,29381,6282,7434,937027]
def lit128 : Array Nat := #[95972707,96038243,96103787,3550355,96234643,3550475,96234763,3011505,1509222,6440806,4225565,153221661,20793629,18218198319,1117548,1543540,5524852,4345200,648165361,1064053,5141825,2071908,4280,347672,347656,347658,347664,347660,347666,1564192,4320051983,135258202,1125730,1551720,1056342,1285742,24729041,30066,362290,380040,380042,380048,380044,468124,1878665,1881696,4222536,4222538,29182233,7304925,136312922,5468224,29447657,102661,1114440,1114442,1114448,1114444,1069330,4286048,137229981,137488474,1050696,1050698]
def lit129 : Array Nat := #[1050704,1050700,1184896,4743333,1290568,1290570,138402553,4614,4742,5126,4870,5254,147574573,147576621,157862879,4722649695,184796781,147593069,188466737,188728881,147654449,4725009095,189515353,189646425,4592125,4450076991,4453984730,7493984,7494752,5855949,5927373,1116514,4809365,1542504,5523816,4804976,616440759,1052246,4412985,1281646,6966894,20534737,30054,362908,379272,379274,379280,379276,418972,1682057,1685088,1056392,1056394,1056400,1056396,1056402,255992983,20781385,20798793,20799817,5207773,142203617,5462592,21850381]
def lit130 : Array Nat := #[5138829,5929316,25708,363268,281352,281354,281360,281356,279724,1746284,1779296,385588,385716,386100,385844,386228,1383092,7606765,1088176,4343152,4343408,4347760,4348016,4355741,143383201,364288,265992,265994,266000,265996,509056,2039973,1280065,1280577,1281089,21041653,518442,2065764,2073773,2073625,2073693,2073697,66191350,144431865,749380215,4610,4738,5122,4866,5250,139185965,139188013,157830111,5896837058,139202413,139204461,4454673007,188465713,188727857,139265841,6047838658,189514329,189645401,139280217]
def lit131 : Array Nat := #[6077041367,4489026,346776,1377624,44242392,1387352,1377880,1382232,1382488,44484927,4655368615,6248800,6249568,5857370,6314609,4866125,19467597,5147945,27888937,4875493,22407465,25698,362628,279074,279202,279586,279330,279714,4547938,1615456,385576,385704,386088,385832,386216,1383080,5522792,6876433,5326448,5330800,5331056,7773509,149674657,361856,263560,263562,263568,263564,353408,1103274,4412949,141216863,5680397,1417381,320046,320174,320558,320302,320686,1743786,7271697,1595690,6559109,6382617]
def lit132 : Array Nat := #[1234102,4936225,6769524,151115334,218809359,4866,6914,8066,20034,23106,1085258,1088330,1084077,6047298,1088872,1092712,4371809,1250562,4997186,1069220,1544356,4806978,1563266,47446658,5719874,263440,327708,265616,1310753,41946255,1727760,152290869,59950167,38108318,1087292,45139207,36947207,368648,369164,369196,296638,1476665,1481288,1475924,5898517,188918879,5946645,1487513,459566,461614,462766,1838702,1841774,1807700,7230721,231196445,1119380,4477441,1119388,1119414,4477473,4482932,157537862,218875287]
def lit133 : Array Nat := #[4868,6916,8068,20036,23108,1118026,1121098,1116845,6047300,1121640,1125480,4502881,1069348,1544484,4806980,1317508,1563268,5719876,264340,1057281,1057469,264348,401462,1605665,1726644,158844469,39746710,60016103,4349009,36882111,36947647,344072,1052680,1822728,376840,483336,1183752,1911112,165529141,1421977,1553049,1344092,1332406,1693620,1414534,1415046,16716,736716,24140,737740,75177,2955177,2957225,20588,24428,741356,28798,742398,2971449,7434,4344381,7424573,7490109,5327469]
def lit134 : Array Nat := #[191351405,4902317,6051353,6053401,23604348697,6315368,192538741,7628977,30782817,4997460,19998137,641215575,4516,4276836,4288868,4289124,170606052,6189924,4806245,24577382245,6312042,168524266,6255722,943368919,5723677,5719902,33767892,4203961,135077817,1049180,1061212,1061468,1331254,4246817,4492,1150294,1150302,25248001,6308444,7688566,1152721,103407843,103539011,3129229,100131151,4646766560,155716064,1325152,252445767,174595040,51390944,212347872,1194336,4553056,58735584,24649,136176252,4884809,135340327,6513228,7819880,7819882,6518636,103801419]
def lit135 : Array Nat := #[103932619,30330,121129,3875543,1325646,152173134,5471054,6585166,2036668,1609461,158715637,6639353,159895289,37786574,1838845,5590781,5050,8143740,572460369,144163666,1102522,145212224,4866892,141198039,215205498,6849160495,4592551663,215229047,502184,502186,36403634,1218988,214147815,53904143,36993414,257122145,156030974,104326267,24912,99661,99729,24956,51577743,5078836184,212534167,5116724119,184786769,37812696,145291736,58917871,178979823,1444690,5634,263696,788988,149420113,1968978,491658,265744,331276,1367564,1646100,492860,104522995]
def lit136 : Array Nat := #[863992289,32588688287,101115183,222541809,216876047,7004581,223006689,222582689,7957610,153218922,153479849,222799031,223356103,7140599047,32320383599,1018400637,27681105079,19460757429,1018402741,26414867639,3166001,3166189,3165977,7959995767,20777788791,216519778,40096671,3168025,5919842,1026370135,1251934,197891945,640391017,1034698601,742353177,104916627,867138025,20509485983,3172337,866166167,32048549,6205701,548677095,20033797,32357637,640657669,29164825,17120537,548415079,17542473407,27782883951,640925565,741588761,20042165,744477165,975986457,30509337,767021553,640401365,984387353,30787057,795106,160683805,7960456087]
def lit137 : Array Nat := #[20778249279,6618278975,7960521631,105376027,3184541,5990516,7778669,20299117,667381161,6450493,671051137,24512163047,105441571,105441443,598994813,248770429,20778445911,217834081,248772533,217965193,27899702711,27915960093,7960783807,20778576999,872390085,3192697,109112223,1051985849,3194789,83377,21835147863,737101177,32881989,24191216327,688892229,5327933,682180481,102296175,3254779,76157,19956165207,737618297,739191205,1051012183,623127231,19958786759,624437967,4869217,102361719,31925,8343186399,260833145,260839333,8346987119,263162975,168790719,8349018823,6069127887,8349346519,2034825,218852860,22106139327,24241580743,22106598095]
def lit138 : Array Nat := #[22101552463,22106794719,172592271,21602757,3202985,24191971257,3204989,102558807,106031891,28033488825,24191979449,102820951,3213153,106294251,28100597689,878126397,102886495,3215241,841844541,841848673,841856897,231189903,231579489,231812519,7259521,106556787,24108105669,0x2f32883c09e5445d6,0x80110aa3287247835bfc6b2c9fc4,0x1799441e0476cbc45d6,0x200442aac8ca1c7cb,0x745a7eebab255e7a52db261c7439fd1df65,0x100220650458e2e948fd025,0xac82eaf6599697365,0x325d460a05d78dc9,0x13fbc9a60a77c7ee007,0x80110328709048fd750,0x401119c44824ce38b,72095004560167200,0x13fb88c8f7ccc7248302dbdecbb5d65,0x192e7178aa105977e8d,0x103210a496e3e0d2d,0x400a6112ee007,0x40cae717be4e10a4a84165de0b7e,0x4008871787537e663ab44292a1059778,0x27f7ca4634296605b62c7ee007c1,0x400887178758d0ead10a4a84165d,0x40090663a9b308525267c169c7adfc378,0x400887178758d0ead10a4a8416,0x20044289b3682149499d06f99c7e378,0x64137cc5209873dc1,0x100221460ead10a490,0x88885443575be,0x2008903085015e21aba30d6,0x400881943ab44292,0x8010ea6cc2141ab518101f8,0x8015cf0eb1368214af30d59746c4ba10,0x4008819438e44,0x594ef7ccd012a13e87568187bd0,0x4008819439720,0x100221e6124e70a416,0x4008851839c290,0x88d1bca88956,4505941817189646]
def lit139 : Array Nat := #[0x2005aab2329d087cb,0x409144d28441225,0x7a395d9e4a1cd016b1f,0x20044289b37421ca09499d478,0xb59e4bbf5be6834de86c1975d636633,0x80111faa31d08728247eb,0x40088fd518e8439412,0x2005731369d0984886e4f07eb,0x400ae7989b4e844037278,0x100223f5463a10e50,0x40088d559194e84,0x81960d8f4154d86ecd0507,0x40c9829cc1b1e8322a9b0d1fbeca60e8,0x819338d076659f1d7,0x40cae1989b4e9c4306c7b16d06455361b927eb,0xe4e20901e2aa8,0x400ae19e626d3a710,0x100446280af109dc968,70405340893588,0x4093885951084b60,0x3948977850fbc4423e72a6,0x64850fbb09ab211f394ca507,0x81925df88595118893567638d212d,0x400920c1106049e423930db960e0,0x4008818c384418,0x812312f8859510b60,4665270828026326,0x3b048c658708d6e8a9522f425ac7fe,0x801240c658708d6e8a94a2633,0x1c8c01103eed0a94ce3695c49d6,0x4008818c3846b051,0x4008c0111a2d896,0x3b04a14c632c013846b7454a917ac7fe,0x46b04685645f9ad2b4d,0x4008818c3846b0,0x22af8538d761aeadf3,281621109465370,0x89bc695100af1ff25,4400329835396,0x8093aa78d756ff30fcd1c986dd0,0x20643312ec0f7ca972d23bbc4ea24f3b1b65e24e9e34458dde0,4400329835416,0x76099063532c017126a08ef8a963fe21,0xec1320c6a658021ef7126a08ef8aa8963fe,0x4008631c49a83051,0x7609910a631a99600b89350477c57e21,0x40090a6318bf77126a0c3e,0xcc80b89359a9a3,0x316799b005c49a157521,281621109467184,4400329835424,0x9884d1be64cb004e71a02994e17,0x40112265876c53b095268aab35d4c8e7732d,563242771178254,68754656900,9016649738098456,0x1099932c012905c6b754c6e17,0x200890330ed8a760094e54d16e6991d2,563242771178288,0x14878011105f5559,0x55d60044417d54e,6040167413473109,0x200440ca1c22dfe0,0x8011073f19459384]
def lit140 : Array Nat := #[4400769688470,4506386612454000,0x400a250651128,0x400a2011974254442f3975fc0d,4506388160205892,70412290819593,0x801443449e4d69ed9f66bb33e870,0x8014472a1f1c6,8801539459923,17603072705584,1636385197652,0x101c6c80e4c91b93a7d2134229d359ef3a785498,0x207060d533a7c8a01,0x374af2d09145e7b95e7b64c7ce93eb931dfb5,0x1002b1c184a114e9645353745c3,0xbc00564060c2508a758a9ab7a,0x2f0015901c9837484894229d6,0x17800ac80e4c1ba4270128,0x5e6b78ed90193322203e5f164df5496659edd8,0x5e002b20306f16,0x5e002b203094609f2f524c4447df0acf71e3af9d2,0x5e002b20393094609c04f18,0x455c20abdf9816c5a4c0b4d,0x8ad8e48ae8c82af526e7e604cc6a8b6c5af9d2,0x1038b0e4c1b013c20a01,0xbc0050185374aa58c27c20458173bf3d,0xbc005640614dd2a9630913c20a11e92,0x5526e4cdc13e111a5e7119bad1352973a785a9,0x178009c18244f0828466eb44d,0x455cba75a56d973d,0xbc00564060c9630913c2847a,0xbc005640726128c96309c04,281646978360728,0x40e0c2518e58a01,0xb29c54d5cb8e4b26a4,0x400a030946396,0x400a280c18270398,0x1b1c91a1e93882af526e7e52,0x40e22306c0e20a01,0x40e22a082ab52,0x80e5c708e5a2dfe77e1bf,0x81c1971c41423956a29f4bd,0x7870699c964ef33b7f9,0x17800a280e4c18270,0x5e002b203060951118,0x8015861e0c65110a01,0x2f001590183258c25444,0x476030259fe71bad8,0x2071618310cff38a01,0x5e0028a03930609,0x5e002b20306dd126616,0xb29c7456c81c9929b92a6d4eccc6490b774a4,0x5e47fb88e8ad8e5d318e691e130d24d,0x17800a281c9929b94d69536a76660c736148f12,0x17800a280c1b744c18,0xbc00564060cd08a0798a5ba,68028977,0x4008cbb2130228,0x4f5f774eea41bf,0xb29c55cb92a6d4ecc4302d264,0xbc2a5109302cb8ed8bbd4d,0x5e038b1cbba775a1262a348f12,0x2fa00510dbb8681bf,0x5f400a2806130]
def lit141 : Array Nat := #[0xbc00564060dba228ad3d8,0x17800ac32ec84512a368,0x5e0387061144af26,26182163235204,0x200511923729ace230998,0x2005139734710a072a352,26182163235248,409096300550,0x40aa04362846a661196959094efe4,0x2055021b14208fda998465a5641b3d2,0x10054844785b2ecf7,0x806ae12d2d4b1ec844055541c175d9496,0x102a40455488690d,0x40a9c254045fb829edd550705d52,0x8154501886c39313005,17601598129238,0x8154086c50823f6a6611921a52,281649462968624,4400772858884,0x31c73588c65a5d856e39339601,0x8154086c52c9c964bf76168664,0x102a8a0310d8a59396,459247092242,0xc71ea35ed70b1e4a81cba320155505d7070,0x205511886c39338801,0x102a65288682276ec233e2ebb29a7,0x102a2540a3889dbe8c38a33e35aab20f75,0x400bb6030950388616b1754670,0xafbea35254ffa050e4ced5c8659fed3775,6392129696,0x80144f2a1cec14346,6392129684,387420952,0x802b4b52c7b2111116,0x2070f2e0c2349539a4,0x80dbb1432270b4913,73051101679692070,0xb27c55b6a484451,0x40e1b5c28611a,0x81c3cb0888d5c8c01624fe33bf,0x20708336d70a184,0x100265a5d885c2873770c9c6bf696,0x100289e5c28638d7ed4edf0,0x200513cacb850c71afda,0xb2acb87771138156,2077520986642,17603086369414,0x400a958f7b10a02342333091c3226de352,17602607907098,0x100225d8c4045fb829edf056,0x815163c958f7b3490988098029edf07ce101,0x40e1e50130052245e22d2b89386fd2,275048223492,0x81536b2ac90a0d2c9a78d75,0x102a6d65d96485c29039a59364,0x40a9b596976592170a40e696,0x1002ed25d8c29039b1ed30ea8c91a1bcf170,0x1002ed6d2531039a,0x201ac4cb4bb2c8adcc2ba38156,99877026,0x8cc0da86fea49e7b9c9f18efd0d4f,0x100210a548990b604f6d6c5859996ea343,0x801085b63a34b45758868,0x400942db50de54935996c77]
def lit142 : Array Nat := #[0x8010852a44c85b02b7f3db5b163456,0x2004539485a7b6a1a4261d2,0x200420ca1ed8b0479a4d1e157af9271fa9,0x2327a1aba3d17aed2b,0x200420ca44cd62c11e68ea343,0x23b3253621acf7f3421a9,0x8e89bca4b4f43484c3e8c77,0x200420d92913318ced58,0x1515481438dfeb52,68754106004,413418588317206,0x2f0010c61288cedea4988fbe08549da4c0bf17ce957,0x5e002f8419a612,0x2f00108334c6906f,0xbc005734e4eb0639a44722bc10a4695b232ce6,0x2f00108334c68b1b,0x178008669c9d60c6085234ad9a4,413419560789656,413418588316310,281616818144420,413418588316306,0x5e00210668a9a4,0x1780084bb230a8d228,413418588316326,6459680637338,0x10021069185949a8,0x400841a4616526,0x40084198cac43624b7068,281616820831636,17298380300,0x2004214c8c105a1b3261d2,281616820831526,0x8017c20cc2842c6d2,0x10021065d2035468,0x400841a45d0d58da8f8cb3a9,17604941021528,73043881824559912,0x5e00210605296,0x1011442143f7aaadfd2,0x808a20d210a1fbd5675a66,0x808a210a1fbd55a52,72361341174391316,0x171e11454499b817a21c4a6,0x400be10690a212c101,0x400be10605212,0x8a89337274fa3343d01,0x17800841814ad26,100932509958,0x801088308533d5d,0x27afa8443a5077f810832b22f69c,68754146842,70404246355293,0x3422b71ab87dd4225645e7ae279d2,0x10074874785b2ecf7,68754146854,1074283544,0x402b2a1bc65c36c9cc1c49e763693bb963d4,1074283542,0x202288357288695064f52,0x4045118f642510d2a607635d,1074283540,4400265374106,4401235297446,0x8157c221b10d262522f01]
def lit143 : Array Nat := #[68769301522,0x89b4d033cc664,4400265513370,0x806a26c43c2d26365e48e9df01,68754148646,1577070468,0xb29ca642d5a85bba69d09e1ef0d,0x40e11474d4e194496,0x4008e29517604b52218,68756727058,275026908173,1074323860,68756727192,1074323862,0x2ca7711d15353ae708316b37152,0x8011dddca1a08d5c94a5e89a7,0x2f23fc7454e915d9d842498eae2c87d226343,0x8ed0a498994d99ecf3ad,100932510104,0x9ce5094924a54d426793f9,0x4071e0d7e3ae3082a352,0x40e0e18c20ad2401,0x593e2a6b739411a489a7,0x40e0d4e18c20ad24,0x17801d15f8e5d9d84159171c82e92343,0x207075c610569908eaa4b3ce6ae8af,1577070470,0x101c516a390536565d,0x102a390e83de0282b383e7d13f7c77e4,4400433153432,4401237918998,0x101c514e4197648d270f1b75d,0x40abe390e8050489c3814e871655c91a,0x3f1dd50a20909db6a3ce1ff655c90172,0x8150eb38d0a1b1fa2b13,0x102af8e43a510489c3814e8717f655cca4,0x40a8e43a01412270fa23bf029b9944819f0,0x101c516af8e41441d9218,0x4045a8e414d920a5d,68769342484,0x18e39a9ccbb0adcc4b24d01,0x102a390d965c296611991a,0x403997ad965c2964d1105,72800386811269910,0x8151c83858f20155505d72,0x8151c86c26730801,68756767514,1560578,0x2248a9634147ff5569b9,0x16b7c85a960b77b077c63bfac0bc7d6c06f2a6feb32fa,0x100a4b8724096acb77b077cf58178fad8,441282168643513,0x18b3885b9b425dfa,0x4019772263d0977310d85,0x40106532263d0977310d,563513291470056,0x102e890e9e6b1dfa,0x100641598ee517310d,8804894949843,0x119814a80de55e7c77ff5b2694bb9f1c9b5,281756638547608,0x8132f106516a3a,568223168284072,0x80520324096acb771df3d605fcb6332d8]
def lit144 : Array Nat := #[17722152403618,276908631306,0x81332e8a41d3,17722152403346,0x4090344a1c981bce5e7eec87,0x8120688e8f8f688830284cd0c6af2f25b8ed5789,0x5787c0890368f6888284cc6e4b71daae4b745,0x8040dda2211adc76ab81cc0c697309,0x400a693a206110,276908631302,0x594e9a3364045ad2c6c405f39816dc395,0x2005340434936b4b431b46f137c4c59017ce,0x8cc01a4342a87cc5e687b32fb92dc3,0x4bbf02ece9725b8e94bdd,0x2005332c01a224342a87cd2c5979a1ecaccaf3df68,0x400a665803444868550f9a58b245f343d95d1,0x2005332c01a224342a8002d27e474f4b1648be687a4b3,0x1002999600d1121a154001693f23a7a5898b24509,0x2004cb00890931390e8fde80fbc49ce,0x1002999600d1121a154001693f23a7a5898b245,0x4644481541967f6926f,0x2c9f198124e2240aa0b77b9fa574,0x2005310b2c09270d1121a4aa898b2,0x8013cca4342a931b12b13,0x2005310b2c09270d1121a4aa89,0x903f72d0fbc49ce,0x2005310b2c09270d1121a4aa,5860543964803695,0x4220b5f4ea10b6347,0x2126a8434c169ffee62857d3a8,0x10935421a60b4fff731005ce,0xa69113ea6cd81726f,0xb27c24db148086983ffdcc50afba203e8,276908631314,0x400a6e995b601120440e45dd,0x21369d4141da565a00f91,0x2005374da4091a7519ae87,0x400a6e995b601121a1103a8,0x10240d20439817f362cfd6d2f,0x10d118967362c7455316a2f,0x2005206889025a9cc0bf9b167eb,0x10029a4e8868440e,0x4008660684434a3c,0x5b634f4a0e00fcd9d,0x400867a6d8045a110d28,4299743164,0x400a693a21a110,0x2108c4f3f6639ed8f,0x4020460b473cf42fc49ce,0x446278fb31cf3d9d,4326697364,0x1002e1c535e30a4980575bd1ba,0x42e135e30a49819660,0x10025d59cc5132fb76c4f7545aa6d6eecb70efa5cdc,0x20509d3ac2af8addd96f2173d,0x400b8714d78a4a4815d6f46,0x81c3c9d330a63e4efb1fe05509,0x81c38a6bc9d330a49805756ba,30788356301458,0x400b878c3b21004c4776435474e34e9e0,0x10975620aaa6d6efc251f,0x70002e1c5e30a110406e311ddba43546,0xf0f18d2f1207e45,0x3835bf84d29101aeae84a6978955cd1ede0beccb15]
def lit145 : Array Nat := #[0xe0005c38a68cbc9d329284aba,0x5756764d2fb96667860,0x4009e30a1106ad9646,0x3800170e29a32f274ca4a12a,0x2f18231823499e39e6bb,0x213c60902c608d0b267,0x28ff09e3244eca74441816306b46,481068067210,0x8014c630bcbf1419e4b71c252e69ebd5,0x8014c630bcbf1ed419e4b71e29db84a5ce2af3c7,0x8014c61093032c4e2,0x400a6308498051a0,0x700a84860659545d4dd067,0x68be42a6c82e4b3e5,0x7000298a4848146,0xa6996b42431104869d74caf3d516d8bd5,0x20049af18430d015e2090d113ae,0x100298c21aea055093ab68,0x100298c2186ba8824e,0x80118c4ba2fb0d40121a23a351ee,0x2c9f08c616a05511d28,0x400a630861aea209,0x80e2f18c245cb5044aa3a633a73a8,0x407178c6122e5a822551d1f798ce9ce,0x2ca778c61218bd6a0895482f769927b62fadc3,0x1002e1e227984317b72d4112a905cc6ed28,0x203c63090c5edcb5d4112a905eed3eb145,0xb29de3184882255475966953b111dd,0x400a6308498056ba,0x2005318430d017c4640e6f7553a8,0x2005318430d04c40579039bdce,0x100298a4849a5909,0x816a43171aed517f1d207,0xe0010c2caafcd8b39816d2f,0x700187559995e7fcd8b3b757a73b7,0x1c00b5a12187559b8d7732bcff8e,0x40625b0b377da4efe0,0xe0005318c34b2417fb466792eebe92cc3bf3b7,481068067218,0x400a8be40832a6ea7545599edc3,0x345f2153752653e5,0x1c0009ea1a2f902208d0bf31a9d5,0x1c0009e29204411aa,0x749985fe0d6cf1e79f0c74c1a81e0,0x700021978a481106046,0x81c3c63091037189c8408a733a7,0x1002e065e3081205ab8c4ee90828,0x400b8711978c204816ae313ba420,0x10043854a06bcff8f57a71e7,0x38016b4221c43715281af3fe25,0x1c000b8711978c204416aa313ba,0x4009efd2046ae3966b68,0x2004f7eda9023551cbf759ad,0x70002e1c465e2920441a8e,0xb29de318481005abaa744288156c4552a6dc3,0x8017032f1840802d5c63523ba21440653,0x400b81978c204016ae31a91dd10a20,0x1002e065e308110405ab8c6a4774428,0x2ca7e065e318481206ed10f956c6015dd,0x40e065e318481106ed10fac6015,0x40e065e318481106ed10fac60,0xe08ffb5a2f88d683a732990dc574671f217,0x1c000b81978c20441016ae31a91dd10,0x1002798446aed1668]
def lit146 : Array Nat := #[0x1002e1e308ab459fa0,0x1c000b8711978a48110406a,0x109e3081205a6306b4ea2e,0x81fa40871b3cb607eb7f,0x10a4443a82535ff8ccf,0x100278c91204816983a8,276957513278,0x2004f177cc20469875d2e,0x64443d8e79affc9d,7516688550,0x54b61140178b65c5d01e1,4506179420183809,4400565798046,0x100258a4924b971df1d1a4,0x400962855263bf400b2dc90e1cf8925,0x2004b14954300f0a00d537623eb,0x8012c510a550c77b01,0x10127e71edd2496d8ef8cc3a26277c95c,72098870035383845,281636211075718,4400565798058,0x91fc2c92696014643144de24b,0x400b251a581ac73364449e347,0x1002c9449a58051a440971435c,0x4008a512696014b46902502501,0x1002c9449a58051a44095c,0x247f08a49a58056d30f8d2205e33d39,0x40292606908a67afdf,0x20640b2178fb7c44b624fc5,0x1c0008a512696014b469025025,0x1c000962944814b4690250,0x80744ba4a02fa9bb35,0x80728c44348bb9a4a020177110e98785,0x2004b1510cbac5301227805dcd9,0x2004b14a3110d22e815f34940402f1dfd9c,0x4009629448146900af9a4a0224b,0x2004b14a240a34812057ad2501,0x1002294498051a89175d734948a6fdf,0x2004b14a240a5cb1a4097525,0xe0004b14a240a5a5cb1a409,0xe0004b14a240a5a5cb1a4,0x380012c52890296972c6,0x80528c187fe7274f1e58b5d25,30788356187410,0x42110f36765135c5,0x210880d406f9b2e6c029b351,0x40096284a901985e,0x2ca71247074062,0xaa4c22ba1066d493991c535e1f5,5360689082802711,0x2a9308ae8419b5c4939f591c551,0x10022ba1069175c491d39f5,0x2004b09216b83a217,0x400962ba10690b5a5c49,0x10021069175c019f7a61e2,0x9c8382a9bbbd51,0x1002453844069175cd837c018d,0x2004b1c220348bae6cc538e786977fc01,0x100258e1101a4697366299c86977fc,0x13ba11b6f644d4a3ed47,0x1657848a57424963878f1dc5bd9151,0x400962ba1101a46973625,0x8151a5c80658b85,0x2004a0950d458bae6cc7f4dfa19fc]
def lit147 : Array Nat := #[0xb2bc2452ba10692c7361d8551cd,0x100258a504a8691c,0x4029412a1a8693d85ed09,0x9c3487ad472818ea85f6,0x4009629412a1a4,0x261711c35227b53f0527562,0x8012d9108950c6386a77bb089ed4f39c195,0x405063b5b9b1dec377cb38f41fa01f8,0x80a0831dadcd8d4ef60530dd913e84ed4f4179ce09fff962,0x80710996351ce4bc651f,0x4009629412a19cd946c,0x80a0ce6dca1bb41fa01c81f38f,0x8011ca08350e42ec6a77325,550308093948,0x10025b221110d8d4ef6773c5,0x40094110a1a5e642ec6a77363fa6fe2,0x100258a504a867217651,0x2004b2822031e0f6e941986ec25f427a0ba0bcd62,77631124913,0x10025b250440630f07b74d882f35,0x2004b64a0880c61e0dcdba6c,0x100258a504a8672176,0x100258a504a867256c51,0x985f23dba486ed79673d277bd1,19873441573365,0x100258a504a867256c,0x4009629412a19c95,0xc65c21061dd9,0x4009629412a19c,0x26170962942111018c3ddac,0x100258a50440630f76,0x130b84b1ca109edc430f7b74776c,281636211018374,0x100a13e694dbd9387,0x5ade50884ea6dec20f919e2,0x201427d3aba5a78f20fc73fc,0x20048a5088172fe14db4cea6de4,0x4058a504fa74c2d,4400565797162,481068065428,0x123f98902d9ea57b95,0x2014b9620bce7c443735f6d,0x403b22948672cf105f73e9cf8f295ec436d47,0x8012c727ff22948672c21d90,0x27f749f9c310eecf247eeaa26a3f7,0x10023b23121a2213951352d09fd,0x801229d91890d15842a26a1257b0d,0x400914ec8c4868ac21ad3951352d09,0x80124fd14ec8c48621db9610f923f753951,0x8012cdb3306e909,0x100259b6660d67923f75e9,0x100258e6d9e4624339610f923f75,0x100258a294814672c21,0x400963914e5290ce177cc50,0x10023b23121a2b0c7c513539,0x405887767ef8c7f,0x8012c736cf231219cb0c7c,0x100258a294814672c,0x54b6114339e269c03e8477d00e597e1,0x200dcb5a8072cbb60d6ef3bf,0x801145290d4387732139,0x2004514d07cff136f4a7eb,0x108e30ee7c2c7f2d,0x8012c514a433877321]
def lit148 : Array Nat := #[0x1b1a494393b992fa995e4,0xd86347ab3c8e4c439,0x1e9678b668e4b2491f6,0x1b0c4bbf4950f2f081c76a3dd347e224fde657923c9dd42eda3e3,0x1e8b668fc4924741,0x185e92a1e4b782bd8f8d18e9e7,0xd86347ab3c885aaf3e2489,0xd86347ab3c885aaf3e24,0x3618d1eacf2216abcf8,0xb5d3c5b3471f5aa2c24976,0x1b1ae9259e21d969c34d1da7d64,0x1487d86347ab3c8e4c4,0x6c30f68793b5a6df8,0x1b1a3d59eb1e9a19366d,0x36347ab3d63d27342832015f6,0xd8d1ef4d09dce45d6d,0xd8d1ef49cd09dce45d,0xd8d1eacf58f49cd09dce4,0x521f64cbcc3d79,0x1ea800564e24ee9e7f9,0xd8635d36ce80041539938,0x3618d74db3a001054e64,0x3618d740081b1483d4a6bd7b5,0x1b0c6ba2949600439e0362,20512136645,0x6813f7353cf3bf,0x2220fea79c8af38f,0x3619d50008c7341610d7bf5b73528e9e7,0x6c31ae92a0010e5058435e5dd9fd6d05,0x6c31ae92a0010e5058435e5dd9fd6d,0x6c31aea8018e67283c3ca8b,4693436554669,0x1b0c6ba2949600439638,0xd8635d14a4b0021c9dce2,0x13002438872f195f6,0x3618d74db32949600439,0x1b3a580152d1a42bdf098ff9,0x6c6ba4960054b5c381469a390ee4,0x1e8010b460dda41e1c7,0x3674dc3294963b1802285ad4738146c1a4876203e0362,0x1b3a58010b6e198257bf530e7fff9,0x1e960042db866095efdb130e7ff,0xd8635d370ca5258010b78,0xd9d370ca525801142d6a39c360d243b101897e2,0x6c31ae9b66dc329496004,0x6c68f5603a4e6864,600860342775266,0x361ed0050a6dd05e1d592a51f8,0x3601d2d29b7794,90294788541501,0x5a0aa811df9aaa6f949671df,9075107199967261,326282659252134,0x128c09a004a244b8,0x4a302680116912,0x84947004506a241f9904bf85838,326282659251620,0x8400973d52c2403c32a3eb,0x4a30268011e4b8,0x2e1cb251a225db,0x98134008f2cc2477311,0x817170def89601d,326282659252114,0x210025c8a33c82442caafcc81f237]
def lit149 : Array Nat := #[0x103c6e7aa4c48d1ad,0x2504d0025ca0cf50c110b01edf8,5098166550814,9018750561435165,0x528e078b82a74494840be18601e436c05db,0xa2c5b2500fa07adde657e7027,0x94604d002252164f8,0x4a3026801264a4,326282224182436,0x212990c96ea080f095ad106213,0x4c08011ad92dd419a81e0244133c2bf311,0x4a3020046929b8,0x9803474d47a8edad6986e011,0xb88ac4c9a430a6ad76644b,0x128c00473068e626a3d481d6d61,0x128c08011a626a3d481de5,0x128c00473068e626a3d481d61,0x2518100234c4d47a90f2f,0x4a302004692988,326282224182438,0x42014cb6dd2207d4039ffe42e25f,0x1282004532a866b6eddd1018caaeaa1ec835,0x4a3046b6191d61,326282224182408,5098159752850,0x1080532a866b6312346019d5357d51,0x94101e2e299540a335122a4cebcc48d159816,0x3822cd1202fdf8d,0x425324143d881f74ad7207,0x8402994522418be09846540587d43d881f77e,0x4c08011a8a4488261199955f980b01afa57bd5,0x84029954d45db22418be09846540587d43d95afe,0x4a30200468d580d7d,89716629772633171,0x4a30200468d58,0x10046f3910b2102c99e407,0x4562317ccda403,20392639011381,5098159752856,0x4070562317c130ec15e46d,79658746138,0x42014c868750c81091a9d10ca4eec1207cdd9,0x20450199c457be257,0x42014c86875028c81091aca9c8b1608caac1207,0x40c069939d7401,0x7041239d62094965,0x4c08011021648d5d62,0x42004b927aa787cc5,0x42004b86412993915ee1,0x10801304115ea9489a3ee52ede77d,0x80e028cf244fe,0x4a30200421661235,0x128c0801085921d88ee1,0x98008e02d03b1608caa9d29721,0x4a08011cc06408a121d882524ed20,0x128c080108590521d8ab4e,0x128c0801085984a2,0x42004b9c1905921d78ee1,0x40b9c1875e83e,0x4a02e70b464085984875e3b960,0x40b9c1901d7be,0x128c08010859848e,0x4a302004216612,0x3db6ae28ff22fb04e72edb7]
def lit150 : Array Nat := #[0x1080532a814620c7460882634653527b4d737e,0x425324240f9abefc569,0x42014a883182209199d7999d4a622bef2e1874f24ecf0b701,0x84a2c9d9c4be517,0x2504029954320418acc0722c41233aa933afcd52988afbf6,0x201063008874d7ee257,0x4018831822c133388aeda893c3a6bf7,0x2100a54310c18acc08b16084a94c457de8035d01,0x128203c54caa05190218101abacc56603a2c1098d19ed35,0x2504078dce2995432042cc2bacc56603a2,0x4061ea93eb9a7e66576,0x42004b8622841854578f6e6a40f01,0x250400970c820c0eaf0e6e6727449,0x9410025ca0c8114304ef8581e1cd9edcfae69f35,0x1080114277babd53a483f6,326282224108952,4534408544060542,4505000902996604,0x103c5c051902169121e1cb38cce7ff01,0x4a302004216b9,0x2038c73051905a448e31,4301852241,0x4a03c5c639828c810b163e448e,5098159751702,0x108011419021891893ebc00341defc6935,0x2100238a6032044cc1d23127d780068,0x84008e2980c811330748c49f5e001,0x212990d13a25fc14e20f197dcd,0x84a6897f107818c44e4a00f,0x2128827d12fe32fa207,0x10805321909a24d1e82775d0ef7e25fc14e20f99,814500469646411,0x1080114c86426d91624d1e82775d0368,0x128251674329881cece1d319,83528249371922105,0x2108e28ac3c1099839231,0x84a6490e5d5d621791,0x1006f0260442e583c5,0x10801302266121e9b01f0fe6f3819c38e4530d,0x407062266115355e66eb5d9fc44b,0x210026032044cc789b004fc2170d21,0x12820047301902266124e4872f41bae00109,0x401a8f2030d881cc2ebdfc5,0x4a08011cc064089984939255a2001,0x4a08011cc064089984939255a20,0x101c9a047fe3a8fb,0x2004c0885d76e59bc5,0x94100e6081133070e5d5e6de309,0x4a3020042183a8,326282224109070,0x202133093b531aedca7409,5098159751704,0x420045321909847c753bd883c14e97f347c0df4,0x42004714c81464089a43bc81d68,0x20082b80c44d215ee148647e,0x802a84de4bbde,0x84008a0ae031134871d9e162692191,0x8020a912102e0d9e0396de74be,0x108011415c0622690e8364ecfc072e26921,0x20082a349e3ae8de7c5,0x9410022aedc532150519022690ef20,0x940380a811348708b78e8,326282224108476,0x1282507e793a175f6]
def lit151 : Array Nat := #[5098159751694,79658746120,0x205ce34dc643401f9e,0x42004b9c53019029d163bc01,0x1282004caa190f196009907c85c976,0x4a08012e714caa19029457a5a2c77824f822,0x80e0c92d1a73c5db,0x210025ce54321cab1d8d96f523ef64828fe,0x1282004512d18bd7aa473648709c1,0x3724c269c223ab,0x1282004b9c532a8640a79515fa2ddd84d5a34ef20,0x94100832b54dbc61320f0d69,0x128202e714c1029d163bc656a9b78e2,0x4a08012e714a86439746135638ec676b6578737920a309bd,0x9410025ce2950c872e8b776135638ec676b6578737920a309,0x4a3020046163bc,326282224174478,0x42b9429d16531aedc062,0x1080b9463994e8c4f9d6331a98d76ede301,0x94ac93b531aedd962,5098159752726,0x420047069a047ff7a8fb,25360045433931,0x2100238a60321a2ddd898ead01,0x10801064115fe40984c2584f1df35,0x8053b06b0c102122171d,0x1282004ab019029457cdb56b28ffc3587cbd83e,0x250402980c86931cab5acbe50a53,83528249388547261,326282224174012,5098159752718,79658746136,0x101c051904a45a34e,0x128200471415051904b4916,0x10807140543490e1101,0x108011c1505c064129261165f2f7e,0x108011c4129262c98fccf6e763,0x210020ac85933873f20f,0x4a08011c50541701904b490ebd,0x94100238a0a82e0320968b7790e,1244667908,0x4a08058ef96584065087025c53634955d7518cee8f6c5724ed6391bae0,0x4a080a558e5961019421c51aae62b926c72,0x2518100b1cc20328438a355cc420fb1,0x4a08058ef96584065087025c53634955d7518cee8f6c5724ed91bae0,0x40a51a3af20781d9b0eaa795,0x941014ab1cb2c2042328438a355cc0c5724986f2,0x4a302016398408465087146ab9c22,0x1080f9422b5c7e6a319dd17aa576e,0x128c08058e6102119421c51aae70,0x4a302016398408465087146ab9,0x210072032843892d494433207db041556772b11a19bae0,0x840529c8108ca50916baa257710d25a928867655c2772b1,0x90e352433b33a63335,0x840529c8108ca50916baa257710d25a928867655c2772,0x13020294e40846508b5d5077895dc43496a4a219d95709d,0x4c080a53902119421443496a4a219db0,0x4c080a5a0e40846508510d25a9288676,0x1302029563902119421443496a4a2,0x80d375149e31,0x1080a3e4084650873e6a49e5d37baaec9bbee,0x1302028f902119421cb512bb8a6fcd45a93cba6f7559d,0x40f902119cf949e37bb61ee,0x4a302016398408465087146a]
def lit152 : Array Nat := #[17751057494417,0xa8004c86147301c5039c3cc7e62eb13,0x540060d90c2929f0503d5d675938798ffed4ac5fe,0x1150940061262289264c68a,0x8c84490cf721d5cbe,0x54002796656311d9973fa527851ff2378d95,0x4250009184988a24993087556,0x4542500184988a249931a,0x1150940061262289264c,0x150009c53a70f31f80a3949f48feb13,0x1500091848920364c53a70f31f575d4a53e02be,0xa80048c244901b2629cccb9c3cc7d5d75294f7209588a,0x4542500184988a2499,0x563d9a49cc4955baaa3,0x2021c11260644955e24b23377,0x80870449818b1ecd24e62614aa2591e9dd,0x80221c1126062c544fa9544b2203377,0x4200443822893031628e62614aa2591,0x1080110e08a24c0c5b228e62614a56a25,0x42002442289303162a08be614aa,0x420024422893031a58a822f9852,0x2622a8fcaeb7aa,0x10800918422893031a58a83e,0x10044089306963d9a49cb863a1bdec,0x108013822890c696c926031fd7aa,0x420024612622893031a58a,0x10801901191a21812,3377030218667,0x1080190892045a21d3e,0x108009184988a24c0c696,8622686778831543,0xe061d1249aba5,0x108011093030e592a089f52,0x108018440364c0c68e59294608be,0x101065c0e3d9a4b863a17dec,0x1080091849880d93031a3964a,0x103038b9e63a31a6ef95,0x17500c38c47775344e33f1e7,0x10940024612622893031a,0x42184292283185b2adb3e,0x4200610a48a324c61c5b2ad2ac,0x100c61550441efbe2ca6fe0,0x1080184296d20364318590684a7be,0x1080184296d2289324c6385c5907248a,0x4200610a5b48a24c9318e15171641c92,0x42334786516c7e,0x84010631e46988ece0,0x84011218c70e80a3786647d634a,0x21089824fd1ef0aee25395,0x8400c3b308c86310224fd24487e,0x42006110e076620464318734,0x21003087a52dac532289324c638545c496,0x103a71b16dd871c8ff2bf,0x17503a408318717284eb0ab17d,0x5d401ba4080dc9318717284ef5b0a,0x5d401ba408a324c61c545ca13bd6c,1104698595242,0x4250009184988a24c0c,0x546923c3a249f6a537b892915d55e5cb,0x2128075b70d244987875953a3044914fac23,0x425001ba436e1a48a24c314e6ac812,0x1094006e90db86985988a24c314e496ac,290278192818066,0x15003d436e2248930f0e69e82a]
def lit153 : Array Nat := #[0x212821cf171ca95,0x1094004c0e7a047d971ca,0x109400610f50db898811930f0e69ed20,0x425001843d436e1a6166228930c53925a,0x2a0031ea1b3486c987873102e4ace9eb6a,0x109400610f50d9a48a24c3c39872c,70700019079082,0x84a5c9cf083eb7654dfda557,0x109400610a6e5b480d93cc139ea12be,0x4250018429b96d20364c9f304e717175e4a84a,0x109400610a6e5b48a24c9f304e6145c5d792,74662399233704638,0x108020e6224ab988ece0,0x8401ce3dd20a3537914f2,0x109400422439871e19d22051a55ca,0x42500204704e60ee6f691308c87e,0x4542500184988a24,0xa800cbc3e83734b5632ca9498a6681eaeb28e52,0x2109416b4b195292e4edf4,0x10940061106f3c2d19a5ad04bd632c4972299,0x402225990bb09dc487e5cb,0x8087042d53044524f2b3e3217699859e83ec27,0x8032f0fa4382282d0abac839196031e08b0292,0x42004a0b5a58ca94972574,0x84a0030886dc379e166228cd2d6825e1575907232c,0x1094006110db86f3cc4505ad04bd631e99,18160879635093,0x10801381d2282d696c8c7a02aa,0x42004e21476248a0b5a5b231e80a,4644441363548242,0x42006110988a0b5a5b27b021,0x109400610f50db86f3c2b14ee988a334b5a097855d6,0xbaf4760644558b6ed2,0x5d40e90652d68ec364cf5b125c88a,0x5d401ba436e19662044b5a3b0d933d6c,0x2101ca26dc4c466b474effe4c78a,0x8400c221b70cb310239a5ad1d86cceffe4c,0x2a003747bc34901a5a76138ff2c822292,0xa800dd1ea1c34b2901a5a761b338ff126c72088a,0xa800dd1ea1b70d2cb3101a225ad1d86cce3f1526c,0x212800c206b476135fc57a052da3eca,0x109400610f50db86f3b4c2b14ee988a33426e15f2d027825da,0x4200610a596622861c5d5b232c,0xa80269b3d2ad99,0x10801844d203585904c7bc914ab7e,0x42006113480d4bfb0b2098f792337f292,0x8400c226901a97f617564131e375c8cdfca,0x10801844d20352fe22c2c8263de48cdfc852,0x10801a61112798f786eb21d3e,0x21003087a52cac53ba6228043e684dd871756,142546665775,0x5d401ba408a18715170e33d726c,0x42006e904d2286145c5d3be4c,0x42006110b50d116145c5d3b6466c,0x587600c9a40684dd54e9c7e0a81de4a86b7e,0x10801844d9880d1109bb0a276cce3d31f8232a07792,0x84a0021022c1dccec1197b48be,77978739133276712,0x100442e050132a60892612844e64abc,0x80bc3eb820056cb460892612a479,0x4200e6447dcafdb0ee87,0x1080110e2e201405a5b2b3460892612844e64,0x202f0fae08015b2334608926128b6a,0x8400c221c42aa3ee201405a5b2b20892]
def lit154 : Array Nat := #[0x108009184ba6201405a5ac,0x210025c0a02d2d93c4a43fd0a,0x42004ba241405e21fea98a3fd29f2b7,0x42004b880501696c9ed0a25,0x108012e201405a5b27b480a,0x210025d1240280bd06a98a53d1ff2b7,0x115080184b9b8805696792,0x11508018442e892015a59ed087e,0x1150800918498805696,0x2100221702aca4230452b7,0x17553a013922a08be4c,0xf47245458a917c283ec27,0x109403adb86920e48a822f1f7029bb08ec,0x42500184436e0a5a6e988050168e48a,0x1094006110db82969ba6201405a392,0x80802e8e0897dec,0x21280080a740508bc5c7,0x17500e311ddd46c78f3c67cc,0x425001843d436e216e988050168ed204a,0x2072a1c42b2dc0a027685cf72c,0x4200642e8921a3b4217be,0x1750397ad880568e818355e311dde8a3fcc11,0x5d40e88013a078d9e63a2646c67ea,0x1080e5eb6547dc40280b4740c1aaf7c98e8a3fcc,77978739133276698,0x42118495b2b1860,0x42004b81405871228e58438f2b7,0x1080184b88050161c5b248a39b3e,0x4200612e2014058716c9228e6c,0x4200610a5b6e21859052ad29ef3e,0x108018429856db88050161c5d5907248a,0x4200610a615b6e20140587175641c92,0x21003087a870530a3ac53ba62014058716,1113645856,0x207402e2714658871c8b647f,0x42006e90bdb880161c3be684ab0c,0x540560eb3c0d61,0x4250018442f6eb52014058517174ea12ac,0x212800c214dcb6dd310c289c95694f0c99dfe,0x109400611029b921c5c5d392a129ef304364,0x109400611029b965bdba620140587174e48a,0x4250018440a6e596f6e988050161c5d392,0x4250010861c3b489e4ab914ca,0x4542500184988,0x8012219040a2c5bafb1d74bc7c926ef2b7,0xa1b19028b125e18be6ee4a9d7,0x15000910c8205153feab1201df63ae978f850369bc93321725,0x10024432081454ffaac48077d8eba5e3e140da6f22933217,0x2a0012254b19040a2a4d2c5bafb1d74bc587c,0x406d8115e53aedb7,0x84a01b36d464083bd16964ef1201d2795990bc84a9b3,0x1032594f392945ca0719f,0x8086d914b29e72528b814cc5e503,0x84a0086cd559190154b2778900e93cacc85e425,0x2036c08b277f9e564dde1c7,0x42500091846aaa1631c2a964efbb1d7b12,0x84a00123086ad5542c63856ec75ec,0x5b6a314515ed3e,0x2100220d559190123d44aa589e,0x4250009184356aaa1631c2b86cdd,0x40110da36a320295620149f7c,0x40184e90da35aaa85b23202a9554052,0x425000918498d635aaa858c70a,4644444599240786]
def lit155 : Array Nat := #[0x40426a8c70b2e7c7d2c7c,0x4268799e3cf3db0e3b3,0x84004f2a06b550b3859721d1e6c,0xa831aaaed63e3e8f23abf902d9edfe,0x8081aac9abe936392a55cc53af0c7,0x4089a967979b069573191,0x425000919098d5aaa85b231c21dd,0x1150024610d6a1131c21d3c,0x1150940061266a859c,2712981543,0x42006110dae3571aa9456c817f5c4a,0x40190aa021892,77978739133277846,0xa80048cda8ff4a7d501c51c88d2c4926ac34c,0xa9b1d028b4b2775567bc49172ece9,0x4043680e5928e59ef124fbe279f2,0x540910e81452bfd2c493ea75d8464b387,0xa80445e3f13ae4ae319f,0x54002443a0514aff4b1245e37df1846a6f25,0x84a00123086b54071422cf78920d,0x8a84a003086b540714cf7892,0x10106570e3d9a4e85f7c2c,0x84a007a86cca6ae550289c533df42fb9c5cc,0xa8020cae1c5255d562d2c,77978739133277834,0x1150103572a3a2d1e6c,0x115039506259ab951daa9abd0c,0x100641c21d04556c,0x454250018499a,0x2822aaede7b676efef,0x1080110616c8a495773af3da497b3e6159,0x8080ec0a2c9fd255dceb6cde7b6c48fedeb,0x420061107185b229255dcebcf6cc1d66c,0x10801844075c616c8c2a4ff1ff4aa,0x10801841db985904a48660,0x840097b738c2c51ca53b05f0161,0x4200612f6e71858a39486676c,0x10876d4a199b7814cc5efef,0x210020edd6aaab1490cabae75e6195,0x45420061101d4dbad5556292199d7be,0x45420061101d4dbdbad5c61641c8a39e193fc7fd2,0x2100c19e58988ecff60,0x4201051621931fd9d25,0x115080184436854dbdba63561641c8a,275310315626,0x11508018465ba671858852,0x11508640d4c3df8ce8f2c8f1fe,0x22a100331cd04d98d585904c2119d1e37b97de0,0x1150864224d554c3df8ce8f489edd67e,0x1022555048646762f53125,0x22a1003087a86d0a9acb7ac53ba635616,0x81d30e2715511fec72,0x2ea3a576caac6da26fef,0x2ea0747a3b1a91761c4e2aaed23f925e54c,0x5d54006e8f50d9a476e8d48bb8c38aa9c5553a795,0x2eaa003747a86cd23a9b746a45dc61c554e2976a,0x840743b1ac1c50ca00cc,0x10940061101dbad635c60e29457466c,0x840743b1ac1c515fd7464c,0x11d552aa68663f357e9,0x425001841d60e2865ec10d4a0,0x21003b6aaa50ca53a62fe9,0x421db52865e4a74c5ea2725,0x2126a28cbc97c463]
def lit156 : Array Nat := #[0x130feeb35403ba25112e77e62f313a79fc,0x260400c427f725facc4d500ee8b45d06e5112d4,5348635458579135,0x9810031e909fdc97eb24b5411c71dd168ba0dca,0x13020096a19907678aa6f7d,0x4c3fb9faf0474146fef,0x4c08018f57a6027ffcd25fb8c24bd28e91725aa0,0x130019c63d496a40a,0x1302718497929dcea4387d,21492150669144,9056102468270240,0x138c01618f4548112f5,0x2016808a908240e765,0x4b48623bbfeac873e2481609f,0x138c01618f4548112,0x4e3005863d15204,0x9810031e9ffc548aa0,72255524728738405,0x9c02c300b12dc15a903bbeca492ff5,0x12d21a903bbfeaca51c8f714f8968b902e2,0x845b51ddff64de09f,0x4e08058601605b12dc1522a43652,21492150669128,83568853342368,0x40180494e62412,0x4e30018f405c90d49444074b2e6bb,0x4e006154e9a01ca,0x4c00549504e9afcf879,0x138c0063d151f992c4869eba2e17,0x26003189c7660e84f55,0x130015253b9f11c7,0x9c60031e80b82a3f3352510e50f5,0x271800c7a02e486a4a2203a6bb,0x260030a92c480e873d34a,0x9800a803c9623df8e873f879,0xae6cb49626243423dc53f47f535ee17,0x138c01618f454944,0x9800a92b4ae0,0x25b51f1d22e09f57fa81e2,0x2100300ec2a4a9ffa9a5710f412,0x4e30018547e64b5443d0d22,0x260400c2a4b50eb45d34a,0x13020061525a87439eaa779,0x4c08b575600f25a901d23dc53cd9ffae17,335814854205,0x80310900b60ca65ef13812f2b4,0x29585297eb7b5ba72bf,0x40812b0a51add9ed75a3f87dc8aed6f,0x40684812013928194a28b5be6cf6cd47f6d,0x8480334c10240900c4e385ca,0x21200cd3040902403138e17,0x80310900b60ca65ef1393072b4,0x20344090240311c94a28b5be6cf6cd47f6d,0x424019a6081204806270a,0x404804b865310c8eaf4,0x1090066982048120189c,0x4e0908019a60812048062,0x9c1002609629488945cbed3119,0x40c5e94df994c42fe2def817d,0x4e080188120480714a44515e5172fa54,35253145006756,0x270400cd1024090088a2bca,0x84034abb4807490756acff5,0x13824200669820481201]
def lit157 : Array Nat := #[0x202db15d34beccbb7,0x202c36d91f0e22ba19,93212869964601318,8667474871,0x8480b0cb246c9647c389c29e,0x42401929188e4a2919,0x464a47289c82b986d4,2218874612759,2207823604319,74311637518602501,270816745,0x10908058641592204a4723e1c4e1caeaca,0x8483006c4babb9e14,0x80b6d92bde2e20647b4,0x80c4197121aa8a42e57f42deb,0x8404121aa8a75e87e,0x10808175453af4243b55,0x42016416200d8ae788191e,177789422324,0x1010601990a775b9ec247f,0x2020b1065c0cc853baa2aef61,0x2b9b007ef256b73d5dfdb6bd242deb,0x4092b7a5bdea1f,0x4242016190582048120d89c,0x202db34aede629e,0x42016188db2956535db482aedd4,0x4e090805864160812048362,0x23252ecdbd7bb2bf,0x9f0f498b874ad73,0x4203650658415a4c2fba5cb,0x8402d02832c20b03d3494e30a617dd,0x809449894d57398cf915e8,0x42012893161058129c5aaeba7319f,0x56815efd42814fc21317bfde8,0x2100b4092bde24c5841607a29c615aaf41f5d2139,0x8402c24092bde24c5841607a2a95c615aaf41f5d21,0x2100b0902591f0f49552631a97984a,0x42c25417af0baecab,0x405a057be8a78f06179d8555,0x4e0805848120dd046e5498c6a5e,0x8401026d94abd498c6a4a4a61,0x9c100409825908cabee5498c6a4a4a,0x2100409825908cabee5498c4ea929,0x9c100b0c4090241ba08a2bee54,72446309421172618,0x2b9308059812091cb4959017a3e5f06a5c3,0xb194a9acc82f55,0x206022f50cc1f143b6cab,0x9cb9308060483220388c8f029ad0cc82f,0x420209174d686c51f6d5755,0x8402d06523c0aba6b4282b,0x272e4c20161982048247258b901f411b991e,0x2100b0c409064232af90a4a,0x840495bd2a17,0x138c080198204812,0x4e302006608120,0x132c3b1c9c6cf9a3f33cf613b33d2,88031849150022657,689980862261,0x2d20a0c95168db844c81f368,74313896073850949,0xb482832545668db85113207,0x4e01a110e949864a72cd14c6db85093f,0x4e08059a110e94ba648a72cd08415b70]
def lit158 : Array Nat := #[0x270402c5ad08874a5c57f99229cb342105,0x4e01a110e94ba648a72cd08523f8298db68,0xaccc5c37261f0c74e9e0253,0x4e01a6164443a52e99229cb3421863a47f0,0x4b5abac49b158d8e7fc65daaad3e8,0x270402c5ad30b22201af29715fe648a72c,0xb5d4cdaec9be4ddd3b6b4f75,0x2d09d2974d32528daa6a45fca26ef19f,0x5a13a52e9a6522946d703e38fbd35636053f28,290289059458309,0x212008f5d31ca6b8f88a1e7,0x13824201619a6044035e51229c,0x56a51121a3c4d,0x108058b5a20443a2cf95f5288b2b70cf96ca7b0876c153f44888bfc,0x108058b5a20443a52e2cf953a711656e1828e7d94f6368c1c876,0x420162d2048d53c68be57d2bcbc2627cb65390a4bad8aef8767a26ee22fc1,0x260402c5ad102201af2974c59f2a74e23cacadc305d51cf8fbec,0x4e08058443a99767029154b2bc20a630ad2e3b60a9fa3c75,0x270402c221d4cbb38148aa5110531a9531c2e4e3b60a9fa3c,0x4200a7d9d11a9531b4ec1c7,0x9c100b2c8887574d02cb348a9d110531a9d5cb6,0x2100b1690246a9e345f2be3f5caf2f0989f2d94e92eb6242bbe51377c1,0x2100b1690246a9778d17d22be3f5caf2f098aab29d5d692eb622675df28,0x138c08019820479448a,397246666339176,0x203482977167d3a771876,0x9c100b34220a5c57f4b8b34f9c,0x270402cd08806c6a9715fd2e2c,0xb422934c975cbcf6aa3425fc7deaa7bd55,0x1115973785d7b5a12fff2a9cd9f06f,0x80d30220f2934ca5c5aec72a3425ff0,0x5e4852e4997649,0x1090047ae9bc2f3e5aa8fb39514555,0x4240110794ba6f324d3945c1,0x4240698110794ba64b8cb576c1c,0x4e0908059a608110794ba64b8cb576,0x4e30200660811e512,0x2700b34221d2932ecc66674b084aa308558ba98db5c,0x4e30200660811e50ada8,0x2600310220acb9874a45730,0x4e30019a20441eba61df8ad915c,0x138c0801982047942b6,0x56eef224ce8a93496c1f941f2dc,0x138c0801982047942a8,0x98008f0ecea4f88ab1bc1,0x13006847ae1dd277e2e1aa4d25b06ba653f115c,0x4e30200660811e50a,173996124,0x271802cd091aa5de345f1d21a5fa87c2f7975f268,0x26003308283ba42dfee1c8b0,0x9c600334c08846a83ba42dfee1c,0x138c080198204794,0x80b0c420f485db,0x130069840364e0d5c892a2edac,0x8402c87520e4cd4e68c9444173a3ef,0x260402cd30806f527039335722394a8bb6,0x101a7993835a2c6c667aeb7bfe,0x13020166981100d7a4e07266ae244efa2e,0xb4f3424bad89d34d,0x138069e44ea4197284975639a5fecd3e,0x9c034c081af4832e25424baceecde73bba5fec,0x4e0162d6982040d7a419712a12485d6776,0x138c08019820479c4a8,8666388321]
def lit159 : Array Nat := #[0x4e30200660811e712,0x4e30069890d5c887616e4220bbbe,0x13006981108d707747d655da211e3ab,0x138c0066981108dea419707747d203c2dc868,0x2c08832c43e13f36f,0x138c08019820479c,0x2100b34f21a6a2347cb4d2c05f86c,0x10961981103511105d13aabf34b9409f0,0x138201619a6044035e906447e,0x4201a79957416825f9d8ec,0x10807a4650525f91fc9663ab3b19f3ec657ebb7,0x4e30200660811e,0x270402cd3040880694a9715fe8,0x9800c40884ce1510f1d4d,0x271800cd102205374ce35bf4f0a,0x138c08019820452c,0xa08974d925b14bd3f17f70efc9,0x4240190564440a6e98e62c92d5d8a,0x8081b3d178c3ebd61,0x4e302006608114,0x80b0cd10814c8e45a13bf34a,0x2b34f2414b9169c24fd252,0x272e4c05866982044034a6472c,281896161520778,0x4e30200660811c,0x4201618840a6495791fca,0x138201619a6081100d299046c,46269563,343874410742276,0x4c01a22ab94b7621a3ea69aee2,0x213552855880ce03f7cd05,0x130200669822a51e29cb30,0x262d74cfc92d8f,0x130201619a608a9478a72c,0x424201619648aa67834a7324a0,0x1aba6dde09b0c775,0x2020d5936ed7e691721bc67e8,0x21202c320d573c564333380fbd362,0x1090805864162a51e29cc866670,0x4c08058669822a51e29c,0x4200b5aa9efa63f458fac0b665aa4f0,0x4200b5a62ab9e284795b86cbf4c7e855259cefdc6c,143164441655,0x8405531f1ffb4c8c18afa8fb,0x2100b54a4dd06940b0a3ff716991da019,0x8402c454a4cf06940b0a3ff716991da0,0x8402c454a5d33c1a508f2828ffdc5a6470,0x138c08019821478a,0x130019822a538710d3ec22,0x4e09694e2cf937368,0x260157c628a721e7,0x98055c21f60628a6cfbd39,0x138c08019821479cb30,0x4e30200660851e72c,9382247169399968,0x5054c9bd5f999be8,0x212055f18c48a1e7,0x42420106a538c9430faf4c62,0x42420064162a52378c92c9430,0x138c08019821479c,0x4e30200660851e,156048311771,0x2600d1155d314b4acab22,0xb40533f598bf0404ffeff7]
def lit160 : Array Nat := #[0x2101009207918633e5e3,0x8402851d0277de48454bc81e481317a8aa9d0,0x847145d44144be557,0x120202250a3b081e4b851,0x120202250a3b081e4b8,0x2100740f0e8aaa5e4,0x4200ed9c599d6e4d93e5,0x4620202228ec20792,0x1b502228e720497ac1142a,0x4228e82c10b971ff,0x210072cceb58fea17,0x4808088a39c81eb10,0x118808088a3b081e,0x120062230a3b0bb80510a6a,0x90100761b5df2aa5174999666751,0x4620202230ac12,308415168037552,277603806143,0x4201888a3a899e,0x108038cbe7633e1d8d2faabafb47866e3,0x2100c1d42e8d054b6ab7197d0,0x4620202230a99251,0x11805194a3a8b9212a,0xa861caa916d09cd607ea97,0x2304000a861d44d764cea45a42533e7a13b32fa,0x460800150c3a89ae927522d2129,0x4609430eba448b485e7a,0x4620202230a992,0x21007500b1a2589a8f0e04e3ef,0x42019a34852870272d29605b64f8,0x2100c009d44c65f8df521b1edbda0ba50e04e9772d29,0x10806005d4c3a89a405b3d44,0x10187530ea1072416cf5ab851,308415168037542,69057808306,0x62384673e7fbe1552,0x118089430a3a88125e,0x10943b45e98823ba6bf,0x2100a1851d048f2a39688ff10878,0x8c72724d05d457a68ff1d,0x4608050c28ea20b9251cb4e04,0x231c8402861475105c3bb490,0x8c72100a1475173ccfbcec60b9a8ff10872,0x84000b29475105c91688aaa97,0x118e420005430a3a882e48144,308415168037522,0x403a849b9e682f61f0f744,821142787601869,0x36a03ab29d048d3342aa535,0x36a03ab29d441234cd0a95de8ff,0x120201d594ea20ba4b10,0x4608030ea12725e682f3efb044c674b44,4818987000586,0x90100a400efc976e7a,0x118801481c5b5741325d492935,0x90a41b38b6a8892caea4bef06cb,0x80122575db97ddd,0xb8b6a88b2ba52cf3e3e57466bb,0x1621b8db57032dcb,0x240012e2c808da2ab357094f1f2ba319,0x1200254efa023d52eabadf40a733207,0x9001284b8b2023c2ab357094bef1f2ba3,0x1200097164046d1559ab878ad19,0x90012a77d011ea9755d652fb33207]
def lit161 : Array Nat := #[0x46200509427671643411e4aa4929,0x462020142509c3671643411e4aa,0x2100a419483ca7a,0x8c1281386cb08f242b0b217ad11,0x118808050270d9c584afaba08f25942cabe42f20f29,0x2310100a1284e1b3859f590d04792,0x58c10bd419814dfee393,0x207ce2d64cc85cc4f9a613,0x2100c7d838b2164cb5be60f217907dea0cca7a,0x8c4040284a1386ce167d643411e,1425736750,0x100256d57847f5252fbe97dda66843,0x408112bae3de4d55dccb6ccc4f9297cc5f4bef9aa1f,0x13901430260c3671641352,0x8c40402861284e1b3859f590,308415168039958,0x2100a04e0e1cb3313211,0x462020140970e4295b72215d19,0x118871274215d2935,0x120202225487a77f039079a2ebb32837,0x118808088cc10132,0x46202022330404,0x80129ff390a84527dcdc5,0x1b501430253ffb38720f2688ccfecc1d2,0x404ff9cf552177dc5,308415168039952,4818987000624,0x21001225297dee11,0x4620201409a10d045b2,0x4054782aef606ec77,0x1080622328416b17bf2af1dc97930b82ade,0x46202022310116,0x120201409a10d043b2,308415168037892,0x272029421a26b6985d2,0x108075a104d79c9055abbfa5e,0x809a0ab577dc5f3,0xae6c201d4260a10d135b5e72415762aefddb9,4818987000592,0x118ee6216874c76724f1d8a710fe16,308415168037170,0x46080502689d11e59211,0x240105023cb2caeaa4f578,0x2310100a04d13b9223c84b2d592,0x46202022304796,308415168037150,0x2028cb050248b2916a74f889,0x2300602828fc56887cebc96709f,0x4600c3b982c80a31d9f8901d6aa21e6eb,0x2300a18773a0144901466bf48767e24075aa4e9f110f,0x4639014302603b9d00a248b20a348767e24075aa,0x9c8413466c8932af,0x4639014302603b9d00a248b20a348767e2407e16,4818987000580,75296671884,0x420188a854784bd7476517ca784,316797199404816,74316140978127518,4420600504946,0x1080015281247133bd43e329,0x4200054f04ba85271aa6bd,0x108053ca14a77e7a,0x108060054f2812e9127133bd46bb899d8de26,70377076761184]
def lit162 : Array Nat := #[0x230403002a794028855c919dc46a,0x460800153ca149c4766,0x118200054f28059121d,0x4620202210a592,70377067006762,0x80c783eba9ba1663d65,0x2100032353b1d9e4dec77bd,0x2100c00f92353d216f68139d9d52726fcd,0x8403002b77f07d625391a9ba86c957ac7e17a66,308415168004758,0x46015042ae39c6a,0x2101129e509c938aa5f566,0x20780a548738c0a1365,0x118e42014a01442ae3885e67de8ff04d9d8f2,0x103c4be5187633a0db,0x4639080894f01442ae392,290335745240421,0x8403003e48d4897509c6a7b26,4818987000074,308415168006034,4818987000094,4818987000114,75296671876,0x40894f0153445e,0x8002a780a5212f2,0x100064537643f9d9dbdf277bd,0x10007c914dba8556e66,73625166464578535,0x408aa6e7dd4365cb4ccf1e4034d5826c96657b,0xda811780a9b71484b55b9,0x2000baf9229b7587332e6,0x36a000f80b55c558758c0a1371,7688045856006245,0x1b5080894f0153444a,1176510498,0x80c3424086e996c8cd5377,0x120061a784290d32d919e2a,0x1202417a674dba507,0x84030d21a65b23274d377,0x120201869e290d32d9192141b9caa7926,0x10a950713a480d76557,0x120201869e10a434cb64648506e72a9e4,0x1202018690d32d9193b766,0x1188080784290d12d9,0x4e4068a810dd125056071,0x23310c068428374485565160daa6d31,0x84034564b30103fa,0x8cc4301a78428374485565160d926a,0x108069e0dc8560107ee9fec864,0x11be5075a9e32c2067,0x23001bf282a6534581b7847746b5bded4f19,0x4601a30a0dcbe50ca68bb4b7d2485b56,0x2304034506e89642a8b01fed248794e31,0x4620200c10a412,0x101e0d154e3b4883e4,9473030189827425,0x2030d1884c7abb7,0x4808061a790b0cc69dfe905766b1f9161d1561,0x101a310e13d1958776c5,0x8c100c60220aa2332c7d61de9109b800b,0x162955ef45fa0fb8d87,0x16151e7a213712965cb,0x42030a543a3d9282e3a21369,0x118201868c1105511331cdd1eac7e45877a487f2a213]
def lit163 : Array Nat := #[0x2404030d25dfafdd18561700161e7,0x90100c34977e8c7461766145714d600b,0x90100c354a225dec3e1f52505cc56d185d9865515c,0x101811057bc4f0988eed2b1ad200b,0x118808030442c9a4315b6,0x2404030d18859d20aecd63f22c3ad220f15,0x80870ab4c40f2b247,0x2c2bdea656347fe22735,0x4620200c110b2690c56,0x4201a3d193bb5b2640fc5,0x108068c110b13d19313bb4d5a76,0x2100d182589e8c9dda78bc5,0x118808030442c9a431,0x230403180882a88ccb0ee8f4b859f,0x42612eeabd490ac20631d3a2883dcc1,5905355937589,0x8c100c60220aa2284b9ba9161dd161951d3f4c6a2883dc,0x4620200c110b26916,0x118808030442c9a4,0xb0d2a3d079455c,0x4061a4104f7950663ff15,0x2125dfa031b1dd1f715f,0x109843ae5833966e5635c,0x84030d1882bdfa413d21e5833c25d6,0x2134827a5cb315a1eceed156925,0x4620200c10a426,0x84034540e21efa,0x8c100d141b608cabcca707ca176dbd587745c,0x109a30a0d8216a7a,0x84006c02aa17694519,0x118e4201a30a0dd2c957c1f10a85d6,0x463908068c10a0dd2c83e,0x118201ac0429443472f608c092b59c,0x4201868c10a0db205aa7a,0x420144360691d154519,0x109ac5f1923a03f6,0x231c84030d18214a21ba0e5ec816,0x2100d2a3ce599d6f2b64dc,296033527884129,0x109a12058178be259325,0x108068c10374396675a88f35,0x9961d32593447d09d75687b,308415162237584,0xb0d20b9f6c6b377,0x90100c34214625734170d1ff75c32cee6a8135,0xb0d3d339f4c1f04d2f377,0x8c404018215324b39f7510781,0x8c404018215324b39f75107,0x84573fd9927237e65ffba50b9692b,0x8cc3421482b3892f,0x4620200c10a99259cfba,0x8c400c34215fa82e23fd257f333ea455ed45f35,0x161a78471257f49c517ca2f8313377,0x4828bc4941d8e607f,0x243df48bb33b1a53fa4a0eeadcff5,0x2430d3c2145735d1b892bfa4605f0ccfa976651725,0x4620061a78428c4ae7fb33892bfa4605f0ccfab6,0x11880803042a649673e,0x4620200c10a99259c,0x46018690525bee09508e5a6a327fb,0x2310030d18214628292df44f04a847c12d3581,0x8c400c34608518cc92df44f04a847c12d35,0x8cc34f4c97d825b307333ed377,0x8c430d1821463324b7dc12a11f04b660e66781]
def lit164 : Array Nat := #[0x140408018859e68cab2d26,0x201c4287b51f1ee88d60795989,0x80714310d195693311ac0f294f11f5,0x80714310b28d1951f1f49973c3582879,0x100e2143d6aab9cf22358087691789,0xa001c50c42ca26ac15a32ad265c15b935828,0xa0100714310b289ab0568cab4997056e404d60,1346021265853,0x110039a710b6d3533a61ba1,0x5010200621679a32acb41535,0x5010200621679a32acb415,0x4a22e7037a4d52,0x8401c50c428665a74d0433b8406212d29d3,0x4200e286214332d3a68219dc205d0969,0x207045d14c3f06d,0x9dc11723ffa48661e3eb6980e4b269d3,0x108038a18850ccb4711fe1bd34108fae7605d,0x88100714310a02b4655968e0886f490e28fce760,0xccfc43602709,0x9ce00ccfdfef52fa75d,0x5010200621679a32acb4,0x108e29e6be724941154bc66,0x9c52ca3cd24bb7,0x4200a1946aa49794189f60,0x140408018859e68cab2,0xa021c50c42c5a7af3467cd50c7d175e66,0x5010200621679a32a317970552,0x5010200621679a32a5d7915,0x5010200621679a32a5d79,0x5010200621679a32a5d,0xa001c5107af3467cd51177e18fa208ae4f8c23f966,0x5010200621679a32a79,0x5010200621679a32a,0x200c5ad20f0f981dfe8cf0b334accf4a99e3e0,0x217e973f45c85d1572,0x8807043d85caa1e7,0x110200e1bf482d79a33e5277c38519c574,0x140408018859e68c,0x280801442cc4d1509e8cf01e4ee,0x50100288598d2647fc8c5427a33a84e0,0x50100f8859839752efd19d56e,0x1404080e08594798d265d,0x4a21662a4906e,0x1404080e0859479a62ad26,0x5010038a188598a9c4ae,0x4408038a1885947987125121c95d,0x108e2865947984b2506091,0x108038a19651e698a9c488725060,0x140408018859e6aad12,0x50100e3f48598a9cc2e,0x2101c3184531f6d,0x140200ee14798ab00dc9a1760,0xa0204070428f31539806b32f1685d,0x5010200621679aab4,0x140408018859e6aa,0x44e082d698414a1f98519ee,0x5010200621679a,0x2310a40d093b334,0x4e28651e485610ebb7,0x108a3d792157d826,0x4238650f439692eb0166c2683f3ef21,0x8810071482779ca152ee8af80243ce22c7789,0x4408038a1948179c8c494a10fc2fa8af81c0d,0x9c7a1cb05494a0707fe69b8921]
def lit165 : Array Nat := #[0x220401c50ca3d039189293ea2be0,0x7e3d7a04c49d5f6a66,0x4408038a18851e81312,686696662839177,0x4e549c15dfee12c73,0x80771fb02660a93e111ed7dc182ba54dfeefe709,0x4200ee3e2d81321703b3aa4c47b5f60,0x13b8fd8130ecea9311ed7d7fbbf9e67f05709,0x5010200621678c,0x108038a188517ae93b6263f0130d28d,0x10802862145eba4ed898fc02aea78b63ba4910e6,0x840143108275eba4ef2612545910dc0d,0x8401c50c42ca3cbd749de4c28930c552,352120747885982,0x9c510a421e11edebd26,0x2800715f10a74951087f1a8936e,0x5000652f459f126cb7d44c,0x88100cf7a1a915a5558ad,0x25a7bd24cf7a16a2614262138d,0x5010200621649a,0x8450c429d254421e06e,0x84516f52aff5,569742897033,0x8404aadd785261f95fbeb09f2,0x21012ab75e4abd44a4c3e2cf95fcb7cc,352120747885970,0x50100e0858b70699d21ee,0xa1c609b41749,0x88100a217da555801cd6a3624c36c239d09,0x109c5561186d79ab2272bd7,0x2204029d601ad2aac230c0735a8d8930df9aac2375,0x110200e1943deb00d62801cd6aa8d,0x85c6085f60840540e61f,0x88100e34aab08c367be6b5548f861bd5a1,0x88100729d381ac62d00222aa73189,0x84011d06aab14467c4df31f,0x4203823ac0358a13cf19f,0x44080394e9c0d02db18b3efa0073446e554eff731,0x88100770429d601aa2c10b32e8684457c75,0x440803b821c42fb1400d4767,0x220401c310a75806a8b042ccba1a1115,0x44080394e9c0d02db4aab0ccb461e2d002cf7cd893b5508c89fbfc,0x42038c10bea2c1080b72e7531e61f,0xe6d53ae26a9e3,0x88100770429d601ac62d0d5422faf30db8aa9c73f38f,0x44080386952143deb00d5160859974449da,5501886685718,0x1100236b5b8c8d12be498b890c461f,0x1404080188b8cb2641,0x4023659b5b9a8f137bd08f33e2587,0x207e91b2cdadcd479bd62031b7bd4be84799ad,0x5010200622e32cd26,0x44008dad6e32344af9262e24261f,74781317338914,0x5940f1b557f23cb2b7,0x1404080188b8cb34,0x5010200622e32c,0xa0511d3a96987ba45ca0638478e7e6,0x46b9a50f79667ea5b098d,0x501002862364ae314d22,0x2808114425b370e9efd866,0x110061427a87d8e62dfd1,0x8801431096cdcd0e9efd8445c21,0x8806c534abef6df101e62d87]
def lit166 : Array Nat := #[0x1100236b88fe534abef6df256e80f31,0x220070c46d711fca6957deccf6d15,0x14040801884ae334,0x14194200e286dbab895a2d49,352120747885742,0x2100715d42cabc56c7c219d4cdbd42f2f72d,0x280810036c620d843350bd6fa98a0ce6,0x280810036c624d94285da,0x138a1a1514f41fce623f81ac860,0x50102006d8c41b3d6609,0x9c50d0a8a78da2a4fe731ac01cb,0x5010200620c85453a0d941fce866,17637024228743,0x80742d49fcc2602cd930d05e47f,2277633428377,0x80742d49fce842602cd930c7fe82f,0xa020400c418928a7b28,0x2808100310624a29ec,0x808252c2a1fa1f1a,0x4e11ed549be9e0aeff7c5,0x812bb18fa5347902a8b,0xa0c3b08038a188d9231f615ade82a0faca68,0x88101b252afd572e62,0x8406c633de47c196d,0x8810036c9192af4150a5ad515,352120747885708,0x807143109b62aee6df2f78263e5032d,0x2100714311b309ab33b28,0x22056ad17601dee23b14cac39909,0x4261c542672a6ff145,0x110260740c6aa72a6fad,0x8815ab0257711d031aaa84d58672a6f,0x1404080dad5458b0762,0x5942018f0a557eda45319,352120747885740,0x4a4d298007266,0x403934b736a667e3eb298263e025039173c,0x4200e2862364984d528,0x501022ba512d1d11f5,0x50102288eaf52d95160b4f476222bcfbe6,0x594222f52d968bb03b1115d42609fe9,0x210c930a1eb4d8b509ccfdc098d,0x1404080236bd494581d89c291115,352120747885730,0x16508a4981d614f39afe48e02719,0x140408ae084b65a2ec123c7584a66,0x16508063446509e9e76d,0x59420084b654581d611172e744674,0xa0ca10046c96ca8b03ac2522322e7973a2bab19,0x5010200621215,0xb28401436c931aae213d3ce78f,5501886685714,0x5061d8401c311b605a613c5328,9641877108977647,0x2b9b00859c137e9af322e522b893ee,0x5008ee27543149,0x1100236bdc0c1dba2,0x2201c10b385cd6eaa13ee61d1,5501886685708,0x4200e188d9c50c26c26a17e8,0x44080daf7060762,515956475438,0x165080196706109ec233197,0xb28400cb385cd6b03a84f6119]
def lit167 : Array Nat := #[85966979464,0x8801c57d218900d88a77f,0x88100715f486593640a8a5df09,0xc94095dc41514bc65df3931,0x220401c54afd2189593640a8a5e30d,0x110200e2be90c5ac9b2054509,0x1928584aee20a8a5e33931,0x110200e2a57e90c59201b26c9e45,0x440802be90c5acc814c26587,0x9542403e27277f,0xc861339808a6437,0x4200a928254ac4666c814c26738207f,0x110200e2a57e90c5928806c199b2,0x110200a90cb2645c109,0x9df49412ad638a6eea2978ce5e,0x275292c5638a2b04faa1,0x4408038afa43164a201b264d45,0xb284015f4862d64c61309,0x2715f49412d9326eea47fc4e5e,0xb43e94962b119ade9a6d7e57ae067,0x4408038a95fa43164a201b0666,9570493032794055,0x108a1a4254ac5cc9217badef0d,0x8450d212a562e64f242f8657e5dfdd,0x4200a1a4254ac197307279217c25df,0x8401c50d212a515832e2bbf072,0x4028690952b1c577a6eea47de,0x110200e28690c5928ac19,0x805484b15890b99016433,0x110200e2a57e90c5928806c7a0f9485914e6,0x108a1a4254ac5e81217c32bf732dd,4514751997248919,0x110200e28690c5928ac,0x12a43148102fca597,0x281c5494189293014e83f42717398f6a03e0,0x143e054a3882db66deb,0x5010afa431247f82aea51c41677f,0x5010afa431239129a3fc345ce62947a9,0x140238a928312d1526029d07e84e2e73103fa03f2,0x140408018c5928a6,0x88014900b877f,0x8050d22ddcc51c5919808a6ba5222597,0x8050d22ddcc51c59053178c849ac045331,0x110200a1a45bb98928e2ce082abaf2190d,0x210070d22ca39820af1f1f2bd,0x280ddb036cd00edeb,0x94348b7731480a4479621e597,0x50286916ee628b20a62fed09a13c0db33531,0xa020400c62c9440af2baf2,0x2014348b7731d5471670414f8e49731784c31cd4660,0x5028690c7550f060af309e6fe6ad33,0x2808100318b25102bcaeb,0x140408018c5928815e,0x501020063164a205,0x22004aead2ab02ba345ad,0x495288b5ce8ff6ba339,0x501020063164a2,0x15cd954a4a0679b780964c55366,0x100aa56d9b7f923f605ab3d006d37,0x4400a1a9495b66de87ff3757dec0b567cade0,0x110200e2869095661,0x3f4981f1e03589,0x80771f49419840ea87b,0x201c37d25066062f81a]
def lit168 : Array Nat := #[0x335c641802a63cf6eb287b,0x4091009b8c4a0c3a05,0x1284030e9aa1592f396b09e871,0x199661528eccf69,0x4a1009ae320c0d77d34db4287b,0x4a100320c3a6a868712da9,0x12840263d320c14e9a5a248af4287fa1c6c,672564126326033,0x3319060fcb30a94769,0x2018941425a9575199a9,0x250804d719060626bb53a6b85c,0x22013181b874d708e5d66f476c65,0x44026303708de9ae11cb9fed66f476c,0x9420044c6416b81aed45de9ae1,0x204d71894182e8da4c7a4bd2af0287b,0x204c640d16a55d9270287fa9,0x2021718941960ba36a26c4c7a4bd2aec9381,0x94201221719045961d343eb72c65,0x94201221719045961d343eb72c,0x10263d32031d946961103fc0a55d92687fa9,0x250804885c641165874d0fadc,0x2019060ae8da2d81fda9,0x1026320c3a6bc47566c2d81,0x8804c7a641846f4d5ef89fec7566c,0x12840242103208b2c3a,0x204c625060a32bba5a98f71a9,0x4098c4a0c3d54475a95ddb0b605c,0x110098c830f5511d953c7eed85a98f3571,0x2201319061eaa23ad4a9e3f76c2d81,0x10263128305195dd2da171a9,0x204c625060a7ae8a2b3616d0915e15c,0x8804c64187aa88eca9e3f76c2da13571,0x110098f4c822c34511d6ac,0x663d30f5ea205b11125c15d6,0x40b623e3c663c9,5089636976674,0x4a10021032b601949b1c,0x503085376351d,0x110600840c0d3905d904d47ef627ab,0x4a1060108126c,0x25080108195b00c82b2a69aec45c,0x121030845273a929a226a7eb1d,0x15941bb12cfe6deb,0x120c9d11353f9924cc4732d37,0x5e4620c0d599d3941bb12c14c44504d4fd606775,20358547906633,2017305817071,4034632167415,0x4400840cad80e5af17492ecb19f05,0x4400840cad8065ab1c,0x232066842293d5b3635051d,0x441802103034e76413505b1e5,0x883004206069cec826a0b627ab,0x220c0108181bf68422939dd5b1e05,0x5e4640c0dfb421d5b36351d,0x4418021032b60196ac,0x4a10021032b60191170ade59305,0x4c48346404ea5f3d79f1d11e4674d,0x25080108195b00c88b82cb75,0x26253a22b6c7c74d,0x663120d1901115b6,0x4a10021032b60196845c,0x17918831241386ac90ce74e445e7505,0x1791886e786fda10cce444d5d48ce7ab]
def lit169 : Array Nat := #[0x4418830346445e75,0x424c48e4d4b167c74d,79525577760,0x4205f2973607e3f7,0x250c4206040aca9be52a81a56f,0x250c049304a412df500acbda7af530,0x4a10601072249,0x88048420c0462d6ca7856f,0x128048259a625f4c292f,0x110099209b7e2d310d69,0x2500904b35524be8,0x12809984825a26aa0d7153d70,0x94201210830904b1ffe26aa0d71d94,0x2508048420c2412c7ff89aa835c76,0x25245cc20bd209b636c8aa75,0x94201210830904b369fffe2d89aab60d,0x440083168b231ab601,0x2508011330904b7c5a62d54c23c28,0x9420c020e1698b4c23fd530,325736766491426,0x4a402cdabca5b549,0x500b37ca584f921da7703f05,0x2020904e0cf94b62d33ce13e48781,0x2020c24138321cbf36a5b13122db4cf3,0x28344ed7f502e50b,5089636976428,0x94201210830904b369fffe1189aa8376,0x128021209689aabc75,325736766490806,5089636976418,0x3318904b0880fcce9ccbdf6,0x486b5baa11cfdecf331,0x442126b5baa11cfdecf3,79525577756,0x4840c09ef017b68,0x110840c0a65e8bc49,0x1100908418254827bcd9aaa8,0x1c54027a2f30dd0d,0x2210830c7b2509e8bcd14,0x9480c04d00e41e7,0xa0edc23aa5f,0x9480c053283b35a00f0885f2,0xbc80c0483e0fdc86c48b67bba5,0x11060242103027a2b3c,0x2812a082a4edb4ae67cf71,0x460084182509e05405f6f5467,0x4600840c09ee505edda8,0x441802103027ace549,0x25201083082f254827a2b395aaa8,0x252011330172e9b427d4,467496493587,810408036339,0x4418090840c09e8ac,0x8c048420604f7282f6960e8,0x11060242103027a249,0x440242106095209e6aaf28,0x252c05a00819f2,0x88048420c31ec9520a65e8845aabc,4957862189946,0x11060242103027a2,0x4a5079a261d3a5b505,0x9480830904f0cfcf9197,0xa0c048203f2732f71152faa9f6,1242587152]
def lit170 : Array Nat := #[0x42e2158613f22c93cd,35306281315775,0x941710ac309fcd91,0x9401c118975c42a51ea61b5,0x25050ac303fcd1d91,0x4a008382312a0c5fc2484c2a51ea,0x4a1060023166dfa8e126c,0x128400838233ee8f7865a98528f1ffb5,0x250801070467dd1ef093564c322ccb,0x4a10020e08c5be59e8f7849ab26191,0x9420041c118dbf747bc32d4c31ffb5,0x12840083823166df96683de126a,0x128418008c59b7ea1449,0x9452010704625f7462fe1aab2f12efb0c8c43d96e,0x80412a5f375c91e7b83e238b,2154974855,325736762819368,0x129008382622748a6,0x4a400985b489421,0x12900e0985a27dc975a26c23d1,0x25148041c1304a92df691609ebee4bb9ad1391,0x12900e0985b2627dc97509ed13d1,0x25007049213c3a6b7b,0x25148041c138c12a4b36e4c4fc4bfd22,0x403b608c49689f9019dd53997b89ae6,5089636919052,0x403ba843cc3d6,76666902342477825,0x2045c22ad13f2a29a0b2f79181f994ee,35260654297995,0x408b8455a27f7e54534148365a397bdd228c3,0x1209624d2e6212403,0x44180908382a38456559996a97d1,0x4a106002e11595661698e7c75e40e45731,0x128418008568e12c96,0x2028a6cc7ee2f1aa5c72677f,0x4021c5e7997d0b61b7,0x1286024202728e179f7ac0bd1,0x250c01c138ba31f9e0a2af3ff585a6e4d,0x94300704e503f3c1455e7defeb0a50da6e,0x250c04841c1394703f34535,325736762821138,0x8801c146aaa0b4fcc5c85b,0x4400e0a6635572f14169f9796c363ee,0x94201210705322bd46f0ab978aa4d056,5089636919080,0x102420e0121e95a2,0x11009083aa0121e94d496,0x128402420e09c15a80487a5352,0x4400e08576554658,0x220041c154caaa3258354bacbcb31,0x1c5180382153c5eccdfd54b2612a5fbd,0x1c518020e0854f17b2abe164d7ef207,0x8c01c16878b4619ebc91ea6f,0x110600838215a804f17b27337f655554ba9ad6,5089636919078,0x8c0042ba2840349a5db96,0x2510403a0ba28e84fc62f31,0x128418009c512cae,0x4a1060027144b2,0x80168a3f5e82ecf7813c15d6,0x250c40557141767bfc6b7ac9f,0x128600809cd3851fae72cf7458886e,0x402385128138e2d6]
def lit171 : Array Nat := #[325736762819858,4787367333800856,0x958a300705a70aa84fc9ba15162,0x4a106002714c9cae,0x4a1060027145b2,0x4418251426aad17247ddd213207,0x46002514279232bb7362cf7,0x71403945865b16bb2bf,0x5876300128a8a1332f9dff57248465f4ec23b9,0x4ac51a4094586515956a93,0x110600251426aa42d171c9aa5ee,325736762819862,0x44008085743d55caa58,0x4ac518020272ae282e6ac9f,0x8801010ae9827aaac9bca2,325736762819890,5089636919060,5089636919058,79525576860,0x80704f0fcc952761cbb9926aa3,0x220c010704831a650d262f09d1,0x110600838279432809,0x1106008382794328,0x251480704f25c304ba543a4030e5dc5df,0x80704f30fabb727ff,0x201c13cc1e3df576e7e,0x179094610befabbd3728d3,0x128a4038279250f5825d2a951d09,325736762789004,0x8c0051abd76998f906d517dba2873,0x118090e09425fa2af5d0b6d331f9ab8bed2eea8b,0x11800a357aeaeb6998f906cc57a2873,0x118090e09e53c24792fd157af2af09ba8,0x213c4035d5b64f649eea8b,0x11809083827925321509,5089636918578,0xbc8070482a3eb085f95e9b95d,0x25212842c680e7,0x2f201c120a911e90beb04a85f955d09,0x4418020e09e5085f4c,0x8c048704f29e22af5e55e1375048f,0x46024382794f085157af2af09ba8,0x4602420e09e494211509,79525576852,0x4418038201328,4309654834,0x2120b09bb3727af,0x100e0a65e6096af0e4266,0x5e4020e0a65e016096a3909,76666782083416140,0x4e1584b924d8161cb,0x807425e63ea67,0x100e1584b924d4c6c0b,0x441809083827804268,0x8c01c124022a78f,0x4418090838278068,1242587138,51797316688856,0x409083a00178568,0x11809083b4390964bac5d367ee62d2f,0x8c04841c94abf4390964bac5e6,0x2301210740026a90acabf40945,70609361208664,550830227895]
def lit172 : Array Nat := #[0x4030250448a70808,83907598616138,0x100c5046980e192561e1a,10210028455,0x4c10967fe5ad377d,0xafbde61785254cedeb59,0x2018a0984070cdaaeac95878,0x4031a6038649584b160eb245839da,90075301018897008,5350295074942041,79097775867991434,0x46b100c0941162539661787d5a,0x119000c2920e81678,0x4640030a483a059,0x4640030a483a0,0x4640030a4e59e1a,0x119000c2920e5969,0x140c1025650f792a5f,0x140c102534fc2d87,0x2324cac443cf6f08f,0x11903141122024b072a4c7610f710fcd,0x4640030a4839678,2891750727429,19310185714190,21526489425,4714400809,0x42e8eda04eda61b,0x4030468f6ae990bc83e57ec273545,0x100c0844ba9d2bd9c03814d5502782bf4c05ee,0x42e9ada04f017201f6cffe8,0x80604a0891fdfa9d380488302b66a85,0x981089744605217e60efa782bf6bfde8,0x4030468f6a45e931bcafd84e6ab1f,0x100c09411288e220c0a,0x100465e88c26574ee2ba1cb,0x100148c26574e0e7,0x403025044a2388830,0x1180304481594056d9aa32,0x11803025044a23888366a8,0x100c11acbf6a3531,0x4600c112050158a68c6f9203ee,0x46302504388d872659315f5a1,0x201822c5344bfcbf6a31,0x2300604a08902b29c440b14d0e4f2,0x4600c09411288e22029a,4837578671469,0x4c084e8e2362d551fa902e8a9,0x463021197a388d8b5546c7a902e8,0x1590510f542cfff85e52872b745,0x46302101594048f962d4161d5a6e8872c9c8e6d50a85b,0x2318128202b29c47cb16a0b0ebead37443964e474736a85,0x11803025044a238880a,0x403048a6574ef27,0x8c0182444405b324034d71,0x11803044a2220254d,0x8c018225116cca298b4e498dee,0x4600c09411288e220,0x11803021120565015b66d6a8,0x23200180212534c4b9f2,0x140c08409a9e5051656ed878d,0x14003021024d7f57df534f36ad9f753945,0x119000c012024a698,308962972435098,77173152470568]
def lit173 : Array Nat := #[0xa0604204d482f28b2b78d,0x986bfb54b9cc5a6e85fd32,0x140c08409ad35fd5f7d45aeaf32e745,4827546444298,0x5030459202664569727249,0x4c100484ef964c553a7207,0x460e9e4eebab4cf4,0x23182251104a40b6285b061d3c96d,0x2320608944710124ac417de,0x2818244404cca28aa69d272,0x140c122388094efccb0a2ccfc553a705fa9,0x98235dd09e8a635296de59fe41f,0x8c81822511c0240492964d8,75430413192,0x41467458686168,0x4219649cfff85b0e40b,0xa06042240a56b0119d161a14abb24d3748d,77465782641993,0x4645ceb6930799ff2977c0a65e3,0x503025044814e19b36586852aeb324f4,0x4640030e2985e,0x4e5ddb4585170,0x46302112e8660a8efe734ab7f8d,0x463025044ba38660b116a333989dfce6974fd,0x2320604a089029c3366cb0d4b1dfce74,0x118c094112e8e1982a58efe734bc2eab7f,19310185777761,35894850571669,0x4640c0844814ad60232506c2cfff85e,0x1652bd9cbba27fb,75430413194,0x132225d256ea1f7d,0x4c11e57df4ba24a99cf3edebc9,0x1b130488e01795db5b0950707b4,0x6c4c5044a239e5760b52541c1e,2572585895,0x260913c92afbea95ba4a99f4,0x1b131411288e198095070,0x10119b09537b796874,0x362608902808cc1612a6a13fb795e,0x2320604a089029c33630ac77fc9ab4,1178600206,4656101917386203,0x4c48af73bf5ebd4db9b0275d,0x100c0802e90295ed44b173b79dfcf1c82b0,0x8cb9300c0944ba5120ab16a1,4656097890461147,0x29753a58b2161c9c0babd33d,0x130251288154485872638b2e7d05e05d,0x2018a33c75b242f92fda,0x4600c0944ba5120a58cbea8b,0x2018974a33b79e3cf3d6333973e2497ebd342fadff2,75430412810,0x8c018225128cf1c82558560,5511018776833,0x23209753b79e3d6928e6c259e65df,1178600200,0x4ce944b173b79e7d17c66d7625f8e6f0,0x130252205511982d4a,0x1322519e3d84ad37,18415628,1109303256773,0xa9e050971d3d,0x54f360a12f7421f481f84314169]
def lit174 : Array Nat := #[0x2300a79b4813c24f84bdd0874efe903f4d1c4,0x80e29204aa977d3e11e5,0xb8a6c1425eed207e2111314169,0x464003882a429,0x80a7924422f5cf605e,0x1028f0a92e9bfa50fa998,0x4ea3608f7a6d1d,0x140070e20a922130,0x4070a902116bb8509adfd07e4c7a569,0x2038a15205108f41771db4a9a928fb,0x140070e2a488459e82ee18a5,0x140070e2a488459e82ee18,0x4640038a9221167a0bb8,78820750898798085,0x119000e20a9047a0,0x5000a90257ee3b1d7,0x4640038a916509a084aab32ee1d,0x4640038a9167a60d509a084b32ee,0x464003882a411e,0xd0548108b54cf73169,0x8c051e7495648108b55d4d033dee31,0x46028f3a482ac902116aba9d9a0,0x11900282a4116aa7425b6e,308963004426500,1411464477,0x101c5240844f7481fb15e,0x5001c5082a4e084470,0x17140b056d204f664c769,0xb8a6c1609088adb377da40cdfd8,0x8d62038a6d205824222b6cdc3bf505d05a,0x11ac4071420a9028b048445631b877e55,0x11ac4071420a9028b048444d567a01d,0x80e28548108acf418abab7f69,0x80e2854823b3762c75d37e,0x2800e1c54911088acf40cf7bb158,0x464003882a47a0,0x500142a42158243611f7026d8,0x232001c54842b3c121b08f509a0b32ee,308963004426526,0x4601c0122b640b8115aaf1ea74360,0x464003ab64e16a825b6e,4827546944164,0x7c0a10ee37b09789,0x4070e2923d682e210f338ac5ee53773efbd29,0x203876c960d04ab7445831d,0xf81421dc6f505f097,0x4070ed92c1a09e9ae3c5dec43fb,0x4070e292c1a1027aebd,0x8c029e1491eb417136edc9a873d5ee3fb29,0x2300e1c5247ad04abc4ce3726a91f0e79f4d5ee3fb,0x54d82219fcba587,0x4601c38a4b081a1027ae,0x118070e20a4b080409e,0xf8908102aece353cec0f89,0x205003b340bd0689bd30ec77,0x100ea077fe0094960d0811fdc17a9d9ae,0x4601c388292c20102,0xa00387647ad7f,0x5c09c7481eda9,0x5c512088444d5c6e665d9fda081e0581f34789,0xb876c96100442226af38dccda1f2c40f09f81,0xa8108fda20cdf4eda82f,0x54d8211c5dd219fda20ccf97307,0x101c3b64b081a088444d5e7158ba29ee66]
def lit175 : Array Nat := #[0xa900442977dd223826f4,0x80e1db25840d044222417357ae,194554807,4827546944176,0x8c0503bff006b7648210b9e9d305ea74344df332cee,0x4640038828210f5a,0x34009090422ddfe68bf4678d0ddd1563365ce76f2dd20,0xa1400d6a4165f207f0eb92cdd4bae98389,0x285002456a410997cd17e8cf1a1bba07f0eb92cc558cd759739dbcb74,0x1a0a4be4966ead33,79094529132627005,0x101c2ac582c876f786898e8fb,0x4671420ab160841559f9547f61d3,0x4601c5082ac58210566c87634d7868a071352ab1d7,0x2300e1c415624b04218b1365c345038955,0x241420af12a56b,0x464003882821189b2e225a,0x943a1a5ac277db9,0x342b2e4435f5827297,1213556333933,0x119000e20a084626cb889,0x80e1c415624b04c6494f1dbde18ee8fba13af4da,0x1a3c2924a78ec886aa9e84ec272d7d,0x119000e20a0847989b2,0x4053c22c48261af9240ce1cf57da74e11f10f,0x4053c20ab12084d562639356be49e2540ce1cf7d,0x2a78405aac0afc92a67956f5b61c8a741f,0x203871055890426ab131cb5f712a8fb,0x4601c3882ac4821355898e5afb8957d,0x4601c3882ac4821355898e5afb895,0x118070e20ab12084d579898e5afb8,0x119000e20a08479899a,0x3e116242a1a5afb10f49,0x2351e1055893c2b31ca6a53c34b684ed83,0x1190528f08292084d579898e434b78,0x4640038828211e626,96542437,0x10123171c9a910eb986d4c77341f,0x4640038828211e,0x46a08b3658c6aea660572,0x500001747803d2456d9b24118d5d4cc26999d75a,0x4642829213af902fb0729a1aea7b791,0x46400388282118,308963004424324,0x1400714582c1211162d723fbf886a0bda,0x54a3c20a484647c43584e94f1da92d7d,0x2a1042c64a5bf1311da98a18edeb55,0x46400388282632311d,0x8c4156242be2c2779f3ed33,0x119000e20a098c9e,0x235052442c648270d04ffceebacb9c98e1d7,0x46400388282632,0x2800e2846c1609088b02b6a9a7ff5d2198abc35a,0x46414a3c20a48215397a60d2d7d55,0x46414a3c20a4821115397a60d2d7d,0x119000e20a0987a6,0x4640038828261e,308963004424344,4827546944130,0xa0038735ff2,0xa003871092cd7f61ed99aa4469,0x1014f086bffc2a3a207496abaca0de255,0x103c21357b24d7f6bd46862af4d5222dfdaae56b,0x4053c22c6bffcc0a8e986c40e9a92d5755f1]
def lit176 : Array Nat := #[0x84970326ae47d70b4350963439bbcdfe2d15e6aeb216594c3795022def,518017273315,0x9810050c9ab91f5c452d8b421972,0x84024e2286ce1f462219ac986c7ee3ffed3d9d07ee,0x420127d70366fe02433591ffd68abe83e22293491d,0x563022866a2d08,379058950613172,0x1582a9c5c450d9c3e8c545f3fbaaa45d24e4185c0be93b,0x2b55c3ec4aa94359,0x5608029f5c450da19c3e8c545f9122e,0x3c38aa4280e6aeccb,0x158200a4d5c8fae2286a12e966ef43a31355e448,5922796103330,0x2b04e16daa08fed4df41f,0x2b18140b4e16da90a09047bc87f671f,0x563028169c2dc08504841791ef2,0xac604534e16e1a1058365,0x424aa2dd15bba09061b549cafee,0x2b18114d385b868420bc9562ea93a32,0xac604534e16e1a24fc8,0x158c08a69c452dc34,0x158c08a70b709122e,0x1302812de991d55900bcafd84e71f,0xac6045385b848aa4c8,92543689114,0x84308d2b23ac179,0x840084c73fb8d5d7ae09f89,0x2100920210ca3a8ad6f52d9fdd77c913563579c7af5ce,0x85c0d108d2b22e79,0x4c08028642213422e,0xa68402430940e9d620fc22957c9e,5502002710564,0x1302012190108a077a68b9df08a55f2,0x10804864042281deacfab5264,0x42012128fab5276c1,0x14d080486128263fd5a9331eef6,0x130200a190108a1a5a2e7281fe,0x8400c20e9d302bc13edb24761,0x9810050c234ac95a4ed5f97a611cb6,0x884283940c3247,0x2dc37844f9f09f,0x130200a18469591434b70ceb10757e5e,0x424864042121e3bd587ffad49db964,77436531733527,0x10804864042121e3bd587ffad49da4,0x4c0804864042121e3bd587ff3fbd6a4a99f6,0x2604014320211434b70ce,0x10864042077ab9917e485f4f3cfbe4,0x4c08028640421a4f6e645ff02bf2a942fc9df576,704256342947876,0xe6899491d86021,0x4c080286404228696e1d8dcc9bfe,0x1080a864042281deac5eb9da4,0x13020061074f5b662c582bf22161,0x130200a1095a4f7ff285f057e4a17,0x130200a190108a1a4f6c6e7e76,0x2604014321109a10cad2dc3,0x130200a190884d086569,0x9810050c2114368eb0b08ceb1e,0x130200a190108a36e87584e,0x9810050c844268432887f6,0x2309420bcd831101,0x130200a1b362108a2d6021b105e,0x4c49c4640482c4901]
def lit177 : Array Nat := #[0x130200a190884228b580e,0x4c080286cd884228b580f6c,0x781908842200919,0x56302286884d0865,0x2654e2321108a93,0x1302ab81908842246e6e,0x8405432021290f217d56e682f46cca3e8764,0x260401432110843c12ab417a36,379058950643976,44235794747,0x1080486136595d7d4877516e,0x421d7c68c80941ffca0f6026e4,0x4200a13cf529bb0d1aa74c7bf6d,0x9810050c844279e245761dda0e,0x8400c279eaabba0b9eb45ec,5922796103812,0x6ae064220122eb24,21071512505254,0xacb9ba86422708ba455493afbfc,379058950644270,0x108028642201228b24,0x14d4b81a201a0e41996445ea9,0x4c1805066117b462cf4a507,0x4c00a1a272839066599b7a99de,0x29a39f1a270cbe52abf6c1ab3c0ce69b,0x4c080286422708a0e,0xad50c844e10aa92793c,379058950644260,0x98070366c4e507b3213c47221,0x29bc38d479889652133f7,0x5736366809044b096c1805d3a68cf1d,5922796103816,0xa4321100bafaeea2fcbb4b226ace,0x158048642271d7c7d53a7bbf2ec7de964,0x2b18024321138ebe78eca74f76e,0x158049089cf1127b38e4,0x5671d74887c23e13e7b7,0x100601f12839efd7e67ab,0xac966b8ea9d3ddd221ebf378e,92543689122,0x2125c0c8082932164976b1e7c,0x424843a56e9bfa9,0x4200a1901257690e79,0x560aae06430108d8668487abffc,0x158200a190c04fb690e,0x5608028643013eda4,0x1092e06116672a23b24fee,0x15934200a1905fbcabc4fa63905e,0x14d0802866d11667f4acc7ab,92543689092,18323443410455,0x4281190957b960cbc90f72819fc,0x10a050217b295fb09c348f671f,0xac140a183842f65cb2bf0d,0x158200a190c1c3a47921e,0x4200a40964d9490d,0x2b0401432183960cdc476cac79fc,0x158200a190c1c3a4bb648,18143054782915,379058950564142,0x56302286928490d,0x5608048643072c19a127e699acc79fc,5922796102564,0x56080290c1c217999fcf9de]
def lit178 : Array Nat := #[0x4028976667f33027,0x20156a4bb374cfe6ef387ed99,5922796102574,90629999274153,0x981408c85ab937d41eed42fd25830d,92543689102,0x14d080286c1c11557b2695d4ca8fcee,0x56080c1c1120f47d72a8a32957c1,0x2b05838227b94aa28cc79d2afd3417,0xac10050d8382241e8faea657e4519,92543689124,0x56080290c1c79e67667e78b,92543689134,0x158202050c1cc981752ba3,1445995142,0x8088bef75d08,0x809009288bef49da96dd4e,0x10804aa3919e846ae,0x404816a391911a92839e,70679675856811,0x1080a9c4e467a11af287824f48,0x130201205a9c4e7a11a,0xb43c00125e8440eb1764,0x2600954024bd0881c9d7b9e,0xb43c04442cf08,0x2024024a21cf21c3,0x9802551cf42207f73ae,0x88f36ec454bec278b,0x2b1811427cbcdbb1152fe478b,5922796094366,92543688974,0x99500b1ec946444157cb88,0x9802551c888027d564f026e,0x2d0fa804946444157ca08,0x13004aa39e8440f64,1445995140,0x10804b839703664f67f44b6cde,0x2100977e8353ae90b,0x10804b8391971a92c,0x42012e0e5cd1e6d9fc663753d99003f0d,0x84025c0e7ce5c39746fa12f36cee,0x840240b570e239f391970e6825e,0x98100902d5c388e7ce5c39a,0xb43c04aae0e5c39091e,70718826955336,276245420605,0x2031e027c8b0a496f35f,69061355174,1079083674,16860682,4508411415343442,0x2008c4d638b126a6238b23c,0x22313449a98995c0bf1471a3c13bf05,0x2231358c49a98995c0bf1478c388be0,0x101461a9886c7162534c48,4419930876332,0x15183a1529f3b761,0x80a30d1d310ba57b,0x5460e3e7803e162535b3e52237,0x80b17c16a635f90233,0x5460e5168188dcf9e00f89854d,0x4051868e9885d,4419930876296,69061419942]
def lit179 : Array Nat := #[0x2028c1a98a44c406067e981296b7305,0x40518489f488bd460863adcc07eccb,0x405189070643351,0x514ef33ac54c52262036d05,8839866933448,1079084686,0x22302b1a94c58b107c052b327731,0x562ec0ab53278ca5c468e043,0xa8c0ab4127ef981604f194e85db,0xa8c0ab51a904cd0a0b0278ca4d74,0x2a605a2b1a970cc20f80a620f2276f31,0xa8c0ab51a904f0c2a882c09e3294d,0x2a302ad46a412470c2a882c09e329,0x220a987d2fd9841eccf31,0x150c2e2a61f69209fd981441eccf,0x1518156a35209fd23861544160,0x546055a8d4827f48e1855105,0x80a30d092e0291c5cd7cd74,0x405305a2269cfc05220b91b1,0x2a30470962d4402e38bc9,0x40518694602931,70718894399529,0x15072661f6840e44c58b007b51e59e49f,276245681248,4316338769,16860698,72416114821986784,0x1522cf4aceb151c99c9361db4b2649f,1079083922,9606656466816305,0x15194ea5b7a2cf1c7675a070e0e00535,276245487621,0x223084d00690b16f231,0x22329d4b62b31c58f80d43537e420e7c9c403f3a807fd,17679711210866,276245487669,1079083936,282875374404913,1104981931269,0x101461b0eda1a4200f31,4316335669,16860686,92772719952480,67442741,263448,0x80264e9050ce3f0c579748bd,0x401324e4a0aa768671f84cc21f15e,0x80264a5a41377a19c7e08334925bd,602618936944065,0x4051a39280a92c,0x802649c94154ed0ce3f0665eac27e6715e,282877523264164,4419961301002,4419961301022,69061895328,0x4051ada75e5db08bd,0x2a2cfa96d3af5932433157aeae10f307,0x54c9d36aa7576648e55d5c21c07f427b7,282877523175340,0x80a3e9da6d3af2e84a6eccbd99,0x2028d1c914f5e912b7,72416645932887880,0xa953c652f6985e8,0x2652d15fb4f6ed832d]
def lit180 : Array Nat := #[0x2100b1832e08721c3,0x101691b504e584ae74,0x803a518da420f0325ae4c9ccf9d85159b9,0x200e946369083c0c96b824c9ccf9d85159,0x101651b4461d676e6e,0xa96c1789951d5d095bc6a57,802691915101257,0x2a5b31405e0499a139ca8eaca1e74474806,0xc4b296c153773ad6952fa357,0x100a31405e13762509ce68cea3ab2879d116b4,0x200e946280bc26ec4a139cd19d851d5759d11,4535656468392,0x4203c2346a21b826dc52,0x3510dd76621c945eb46,0x805544375d98872517,580564027949507,0x4289423809856055e63e290f1857f6e,0x3110820a44fa98314878c1aaff6b6,0x2101e2842082f044fa98112,0x803ab28da402f15302af11d40cea27a32bfee,0x38a518a029e8c7c36b4,0x2101e28402f150abc66855c,290282013974790,4535656468356,70869632318,0x317862841c69b191f58806791c90efc21c6dae,0x18883b9a8c8eca8b,0x4c5083b99a6c66443be32bfe04e9bb,70869632296,0x81e2841c433f1098512e31,0x401df1420e219f884c2b39c16e,1107338004,0x265c23022943211a0,0xa7fd632e10650604528712c9fd08637346,0x100a32e1064c506046274,0x108030859118964fd15f247c73ef959d3882c6,0x4200a308b8419,0x4b8e97b593b27f4,0x2100710e10dc88fc5865307386d8ce1ff52,0x4201630e204707261c3,0x1a08b8409616736246,0x80b772a822e102584b4,0x2145dbb58ca9f2d658fe0238b61f5,0x420243bb4809e5632dac65674e7cb7959,0x84048750404b096c9363332b3a73e5ac9c6,0x4200a32822e112,587327292918589,0x100a39cd9556f1a52f2d12fe5c711,0x8051d438433d9453d98e8dbc694bcb4,0x4c3915296b379511,0x4834ba4e495365,0x108029ea08b840961d46,0x420167a8b8258553d,0x2b1d4113f6514f666cf,290282018999172,4535656546862,0x212c5de6847065a462bfc690e6a00e6,0x4090c110111a040657ec0b,0x2162bdc28169e80b53f055,0x4202431e6847064b463d8d2181,0x645fb984342205a31091fc756c0b,0x858ab3dc28169e9b3c07055,0x4200a30868449c1918f74,0x210123cd7094d2a0225ad231ec91caff24fc037655]
def lit181 : Array Nat := #[0x108028ce921a112706463d,0x2100518434224e0c8cc0b,0x1c51d5a438811c294045a46ca6,0x1c568966808e5800e897f81,0x2b35c280896e0026cf55,0x4200a31a48672c0074,0x62690112dc007655,0x1080308f54a8aeb22312364ed3ef991f1de882d9ce1df5181,0x108028ce921a11270646,0x401d59242a5f674ff6c0b,0x84014f24e14a0d353615fe6,0x11d5a431a4902da9357d01ad,0x4200a33a4868449c19,0x840146504089048cc0b,0x108090ea08603af017112702465d,0x22048cf2b39a6cfd9,0x840146342241233ce080faf4,0x210121dda430204f2e433cacec7cbb1d9,0x4200a3bb4860409e5c86791f5aceca5381,0x84019d24341257f1b0590d99fcc1fa,0x108028ca08112706,0x4200a32820449c,0x4258b95218f50baf,0x64691a04d4a60,0x108029ea1c10869d465d,0xe28e95408d4a1d5424679407f65302b27ad,0x84014f10aa1233ca03eb81c126554d6837,0x108029ea087519e50814995,0x108029ea1c10869d4681,0x108029ea1c10869d46,0xc8d34d19ea4d6e6070297d21,0x4200a7a871a75a95d,0x16d99c12c771f5a47d5a7427365ac9dbc6d6b,4535656546568,0x108058c79c1136e19,0x8402cf506bb2531b999782bcb5d,0x4200a32810c6e,0x624d18950112d55,53981753276090,0x84014f509bb12ce1e95a5d,0x188a4d189555011,4535656546578,70869633540,1107338024,0x108028c108192b975c,34982831,0x3578a1234a00b25,0x4200a3042064ae,0x1f2a20c435a6199,74312194447217245,0x18a471c83508bfeca57,0x18bc92a20c435a43661,0x3508378a12314f01a5e1,0x10a2f243aa11c48192c835a436,290282009559442,0x2708322dc66765,0x4201630e1081916ec1,5281394789,74312194447218542,0x4058ea97fe20d95844f69b9d26,0x10074a3aa1081915872e2cb951c1,0x10074a3aa10645cb8b2e547065,0x4200a3042065d,0x8123dea422a0e24dea52e77265]
def lit182 : Array Nat := #[0x317a908397bb24a20b61,290282009559470,0x202cf1d52ffc4190d1a596661,0x405a478ea97fe20c8243f46965,0x401d29e3aa10819150c1,0x1453bc7186d4c6053,0x8123dea422a1832e429f72f52769d,0x103c91e3aa21150683706561,1282674012177,0x40f2478ea9c484541a0dc3265,0x62f521150105b97b02761,0x2d672322e3abfe443be21395,4535656399366,0x108091ea916f5272e2c6965,0x3e1f0d84866d6b,18142625597533,0x81e48f1d510c774439f0ef435061,70869631240,0xc472692b4c85e6,0x2101e1d5269aeda9ffa4b623f7e2c699931,283478525021,0xc4f54b1f4d25987eee88a7d15e5e3c1,0x203c754b1f4d25987a5bba229f531a2be6,27020869947649,0x407aa58fa692cc3f7744bc78229f,0x625bf9ce29a4b94c3fb,0x81e48b7f78ea9c53674e4b30f43231,3389964722839,1107337988,0x4200a3187f9279e6,70869631506,1107337992,0xae5f44c665201b,0x312e5f21fdf6803d5a73a7,0x625bf9cb979b21fdf6803f6,1107338022,17302156,0x1016f0c5644611f7d15ce4f74,0x200eade18ac902308fbdc393d,0x401d5bc1931107df4573935ad,4644511221563741,0x18998439a2b975c6,0x1016eeb7863133088280f8ce74,0xf9d20a01bb294e0,0x2974a0817f94c2f307,0x1e0f1ec0c9e750bc67e7df35f,0x210051083c2036c4f7113eaa79d42e617,0x8401442082f080db13dcce6227d54965,0x4200a20016820a39fe10c919c,0x4200a204005a0828e7f843246,4535655489854,0x57deb29d4c21c4247f30bd83212cefea57,0x57deb29d1130871091ff34c2f6509d2ae3212e0,0xafbd653a8922610ead21a523fe6d826fa13cca55c6,0x10074a50c7a8922610ead,0x4048efed872f18e4f4,0xc45b31c1abcb433997f6,0x4200a99c4e150d1a0,0x4aea63b06abb05ec,0x19163f94804c44f35f,0x4200a98e1518d472668f545b1fdc,0x8401444c20c617,0x3d221c05f18ff669705,4535655489798]
def lit183 : Array Nat := #[70869617028,9071310879486,1107337766,0x138a4d1e20c69705,0x150b7a29106823fe24f,0x57deb29d1c02c08310d96b0473da86e17,0x80b29d1c0252c08310d96b0005e39f82d43,0x625fba9d1c02c08310e6d96b06ce17,0x202cbf753a3804a5810621b2d6090b805f6,0x80b29d1c0252c08310d96b0005da871cf,0x202cbf7e1103a85bd327c83804a4d1ec083684247fb20,0x4050e2bdd2b030b5e36c493585,18142621402797,0x153a380441854360,0x4200a2041ac85,0x7a2bd8c6afa4224f,0x4050e6064935b1f48402e7ff,0x210050e2c6c126c8d7d21,0x312ca16f4522b8596a24f,0x210050e2c61535b2358ff92863,4535655350700,0x2029d10715ee94cbec083249a98cccc61df7d85,70869614854,373436674032480,0x401d59448e2962a5f6cb549ad,0x210050e2e36cc002ede7,0x4200a1c5b1dd5ee2b9258f,4429351081,17302152,0x803ab7863d448c833702212da9e73fa4a1d7620,1107341188,17302206,0x312dfce719a95546483,70869600672,1107337510,1107337504,17302148,2214675931,0x3136cc75648af6d162dc9ffcaaffc06c,270346,0x420046d18bb69401c3,0x8834142fa2bf341f,0x1884051cf8d03044ba1797d15c036c,0x14db82ac9112e1774ee67b19f71,0x210027cda325006af2e4,0xc49b75945e28f2d,0x84009f368c9401abcb,0x849112e149ee2ab71,0x16d9a8c4b9b7d09ebe9dbd657f,0x109b66b935081989704dbff68614d6c667fca7fb8d,0x210027c40c94136ffd35b1f9,74310761482052768,0x84028b252388ac293dc7dfe244b,36286912177231,0x8407c32c948e308715,0x42004f9b48192,0x108051896eaa1fe5626df427b33d8d,0x85109f10312fe015c0c0ebd0c8fc807d4cf027,0x85109f7040d00ae12181d7a19151f9,0xc49b75381968057090c0ebd0a8a0fb24735,0x108013e6d20680564,0x31285e050fbcb06a467,0x108013e206758055e7758f935,0x108013e206758055e7758f9]
def lit184 : Array Nat := #[0x6e890a91189df9a0559b248e01f,0x1ba242a446274527f340a0bf63facd8583,3789420176511,0x210054900cb24fd8,0x210cec7b3f813e487,0x4a4a40c56e116c54e16159c589,0x8401522db6cbaa29fad4,0x8510cb0928749fbaa29fae0ae44f,0x8401524032c93f75,0x42036f890e57bb1,0x4200a4324dd98e643f285a487,0x98adb2c73b911,0x8052062b65871f70a8b38a77b9989,0x8401522db6cb1cc854,0x8401524032c93f,0x210120cb0893b45815ef9ecd8,4535662805398,0x4202415097562c44,0x42034905425d5158,0x4200a920150975,0x1b8643501509149b1fbf64d80b24739b1,0xdc92c7ed80a797,0x210120c2a1292f604,0x2101a4830a84a4bd8,18142651221513,0x3720c4e89fa8bf02b0e2827ec,0x42024805447660475,0x4202415d981086c,0x42034936c98974a4352ae8f04a487,0x3745a4880e7c458ca955745ca14ed,0x26293fe155b979,0x420349209b6604,290327516835224,0x8ca06330a88ecf0258fdc2c3387,0xe698f0aa48b5d,0x737431e227eaa48b,0x1080d249b6d911d6c7e,74323844309812341,0x210124db2224bec,0x8406886d52a99db621cb,0x2101a4936dc0952a99da577,0x370ce6c4633702546508c795,0x42034926db644a954c,0x8402023b09f44b0923ceb1,290327516835204,8607308268,0x210054936dc3efc650f6d478b,0x1080926e1f4c8e3907c8cf51e3f2,0x4200a9201be32a,290282419548044,0x10804367df891ed1bb1,0x210086de3f780248f8e3919d4,0x2045e243e119d35678b,0x1420f1215c3f84674d59e3f2,4535662805438,1157645212321,70869731334,141739462039,70869729558,0xdd14aa6feea805c158,1107339524,0x6ecd0dd0c61655f66897805c16ac0c,0x1cd0dd0c61655f66897805c16eab0,0x6ecd0dd0c6461655f66897805c16a]
def lit185 : Array Nat := #[0x400d4a7e876747ff8f0986da55a1,0xa3fcc36b874d580f933137,17302180,0x6e61d90318a1daceb531,0x210020d41cdae20cfbd0963bb89,0x420041965139b5c71415d9f7cffc77705709,0x10801966d73a67df3ff943dc896d8,0x4200a1201aa58c4140175,0x4200a1065a839b5c41b015889,0x10ae20640b5b50671ec741cb,0x210040832c8289ce38a080aed8123bb45,0x108028419640b544e2b9b8a080aed938f0509,0x42008c86590516d71c6d7a6cdae5845,0x42008c865902d516d71c6d506cdae58,0x4200a1201aa58c41401,0x4200a1201aa58c414,0xdc4249882f5de,0x1b88496844e6eb63f897dc505ed47,0x370cadde2288491963106ba2d31,0x6e21246310eb9515e,0x8401020cb201e7e8b610e82e2ead8,0x210050832c620d079fa2d,0x37449a84aea985d8,0x5b67115d4ab1cf809,0x1080284806a96310,0x2030ec86258c624a0a8d44e31,0x4219206397aef161e71e3a1cb,0x10802041884970155f4b0f44fe84961ec,20436281073237,0x10802841884970155f4b0f581258789,0x4200818526720b1604b1ccb0e1df793d,0x587790d828b4a0cfa0efc0997c426c7b,0x2160a6e0d20a20b,0x4200ac86c0526a2720b0f59bac73092c3f41df79,0x8401420c42b2580aad450587ac09,0x8040cb12a42abe95ebd9ba7fb59b989,0xdc2306bba7bb61,0x10b0534147ffa335f,0xe0909a91dca053,0x2100408312a42933ba582bb9ad80bba0573d,0x4200a1062158c49461e,0x8406074e9cd86a487,0x2100c3b1064b05139870e6c,0x4200a106a96312518,0x11925314e0d5796623,0x8cf0d2af37f3cd1e8,0x21009df10856f9c0ee1e30b98bec,0x210050842b18929c4c999de,0x420324be703b870e6c,0x252321a510264b25f3c199cf6e72d83a1dd,0x948694464b24a70727ffa1bd09,0x10802841aa58c494,0x1080204189526815e60eb28dd,0x1080204189526815e60eb28,0x10802041895205352bbb0758c7fc5e9dd,0x1080204189526ba7983ac,0x84010224d4e9caba2acb5ddd,0x1c1190d88811269ea539574576f68,0x3110d3d4b7ad77609985f0,0x420081065894c49a01e9e60e,0x382426a5a2fa7e1,0x6e123970ef6c,0x1080204196253126807a798,0x809746bc76a43d797057]
def lit186 : Array Nat := #[0x10a22ba65df6af2cbbe1bb,0x108028480658c49a01e9e,0x108020459269ca27583b0,0x4200811649a7289d60e,0x108020459269ca2758,0x210052c935d1ab8f3432ee64e,0x2b175926a10ee6ca4fe370,0x4200a1201aa58c,0x90def40b4eada5,0x7201a080677b89,0x3916dad6815c49e56b,0x4200a116f5414,619046511991,0xc4437bd0ada5,0x129888120f106875cb9c5919d,0x4a622048065bc41a1d72e7170,0x129888120196f102e5b4b23ae304ce,0x240cb64a0d56986dc8d2d,0x4200a1201aa590,0x84011912faa09d2c0e1cdbc1bb,0x4a4818866b12f894738d566e7280f3d,0x2100408310cd625f5413a5826bd28e70e6de,0x252321a9df2325bd4052c283989,0x4200a106a96f5494,0x1298881065bc417b541ab0b4b04ce,0x8cb20bf25268d716370,0x12988a204196f105f92def49aa185e,290281882675862,0x6e204491844c41e,0xdc420e3086745,0x108020499071b5b463a1cb,619046610343,0x311020c228396a3bcabd3,0x3744c3b204192ee2a6207bf50eb5e5a53d,0x4200a1064bbcc620a1cdeb,0x3744c3b204192ee2a6207bf50eb5e53d,0x2100508325de631050e,0xc4408234391b3265fe53d,0x4200a12641c137ead0cbbc74726da3,0x210050904c838a08bc4de2af5d1d,2418151111,0x1080284806a8c414,0x311020aa07bf68eb53d,0x2100409f4c620e1cf285f45,0x1080204fa631071ae8e,0x6220431071ad53d,0x1190d20775574726053,0x4200a1201aa310,0x108028418c49e50e02b9ec88a8d879,0x4200a106214439893ca1c7fb02b9ec88a8d8,0x1080284188664297798c49e50e1d3d,0x1080284188664297798c49e50e1d,0x420344d31a5465bd81,0x1b8c6950ebd2e1b3fe8,0x10804d31a5465bd01,0x215da1092634a8732de970dc58,0xe4f1c5f7109970dc68,0x10802841aa98c49e50e,0x382321a42688a5abdabafa71d,0x4200a106aa6312794,0x8401020c88731279a01e8e81,0x8401020c93cd7472b3d8,0x10802041a631279ae8e991d,0x10802041a631279a01e8e]
def lit187 : Array Nat := #[6900982825984015,0x382426a51a217d1,0x382321a4268a889893d1baaba00b1d,0x10802841aa98c49e,0x1080d0418c49c53038e5881,0x4643721148b681d793999,0x1080d041844c49ca141dc1e4e,0x8401420d3189394185d41d,0x4203410631271438e5881,0x6e2125465619fe47f,0x4200a106113127146538e58,0x108012630b47d6ca77047f,0x8401420d3189383eb50e,0xdda1093908a2b8a32802f56658,0x8cc42168fae865005ed1c7,0x210050834c624e0fad4,0x4201255ee9394343e7843c0b14a7003f0,0x10804957ba4e50d0f9e10f02c529c00f,0x84008af749ca1a8160e,0x210022bdcc49ca1a81,0x8401024c624e23eb69e664e,49503275985,290281882675852,0x4a48f2a4d528e73f25f3,0x4200813d40504f52c265f794,0x129888120f2a585a4d5aa0e,655188012507799,0x8401024150afa80a09de,0x129204cbc018bbd4d6b8872acc65d4,0x1888110690bede7,0x4a622048057ca9ad7105968e,0xc4409079935ae2061b596a37e57ee47f,0x94c440907993535ae2061b596a37e442f22bf7,0x8401024030a88f9920283177a9ad61710,0x10b215c9fd72848b70,4535654416810,70869600262,0x4021b2ed4d1d5972273fdd456fed290b4e8,0x420086cbb5347565c8f473fdd45f8f38f993adfde,0x840365ce71e48173ff,36284966940055,1107337492,1107337484,17302148,4981496549525,71264498111760,290282150617906,0x53be442a8f17dd7a69d3e0b0e61791,4535658603404,0x21005246be20bc9723d,70869665678,25583393761,0x25170d4a845f431c765,1107338526,70869664562,0x10d4ef90fb342a893895ce82fb987ff4e9987f891,204724592,0x1cd2d3dbc33f85d,1107338508,17302164,0x16e18ce686c443e888d0a43b6906da1,0xb43e223c5f5095f32,0x400d888f11157b8d0a43b690,69208737]
def lit188 : Array Nat := #[0x5b5272706ebfd625f7308,4606099633,0x222a8cd435678ab8a375d9402fbd05f6,17992576,0x5c2b794b75d9069ab1f1a65d25f137,281134,0x665867a0354553ced9f,0x181b672bd3ea6cee08e8b1e26ec0f61,0x181b67610a12bd3ea6ce81823baade31639dee26f2bf,0x3036cec21425467a7d4d9d0304775455bc69e7,361777835715043,0x3036cec2149425467a7d080c11dd515,147401475199,4605710464,0x11287d4d3d78fac55ba647f,0x1b08503bfc65cad6773,0x60b0852500897e77f6a1b74fd44ee56b,0x8942c842add3,0x8943ece9ebc55bae47f,0xd842928568477f6f7c65c4ee56b,18422841877,71964226,0x3010a0b22f9d131f266ee69b68ffa827e47e2a577,0x3010a12a8bd131f253bf37734db47fd413f23f15,1124441,0xd84284a9dfcad624f,0x6c2149425460ba,9658178902807421,0x3610a12a5e7bd35,0x894269eccf6f4dfe47f,0x894040374cf4bce9e7,37727261339091,0x5737333cc55baf2b7,0x514f64a8c9aa30b7bd9469e709,37727261338087,4605378581,147372116455,147372118711,0x112cf95966342837,17989760,281090,4829061426546525,589484438199,2302674999,0x284aa28c9df112d,0x5886c3f9bba0ce26eca3,281088,4392,0x4403a3941d9e59d,0x272f3cb52b1719,0x8800473316941f9415e437,0x110008e662d79e5a97d,0x11005908e50662d79d9e5,0x8807411ca0bcecb69d3fe44b,0x446d016424145e5b4f10fa901,293266100368,4582282818,0x111b40eb24e505926f3cad379d,37538060964535,0x88da075927282c93799de5,0x129b5079567873e0,0x129b504d79eed59eabf8a7873d8d9,37538060960843,1168299420256]
def lit189 : Array Nat := #[0x4a03a43449a922bb080719,4582282832,0x88da7b36e7c29a3f6677e4f763aacf50fd80bf,0x2201d64c2ecced8d37,0x111b40e874f92dcf51347ec8ccefc8ea87ec,0x223681d0e9f25b9ea2521a68f413c73d5de44b,0x400d8e78cb4cf45ad72b7,0x111b40e874ed6379255de9d7a919,71598169,0x94910847bb8d8939,4966636432,4966097760,0x4a480182e8050,0x401ba84b80c27ce691d0d25,69311551573,1145569466,40684137582585,0x128019442e09ad5798a7f8,0x1280182510b89604e3a7,0x220032885c1cf8b8,2484735355043,0x8800ca21712873f8,0x88004839ea8a7f2249,0x8800c12885c4a44b,0x44006510b8978,0x1c5194639ad54ca29d257ba3a7,0x4a21190a896a52567cb1921d8ebc93e22e2c27b9,0x443d9908c85d424b5292b3e5cc3a31d7cefcca61cb,0x110aeeb7719459caa66c453a4af74055e63a309,0x110f664230485c4b527cb987461cb,0x89f29558af31d,0x251ecfe5bb8c85492bddc294c888,81471411589469,0x4400609442e25,20418292061304,0x128018241c519ac49,0x4a00609059ca9466c2c,0x44f825185c626f15e6eacabb349,0x6e4ee640fdc03f24f,0x101459c99626f2e535723477321c76,0x2200a2ce4cb2cd89bcc00596e535723444b,0x88028b3932c4de32dca6ae46b6,0x200ca308a5b235a2bdb3204b968a7,0x1006516aa65966c22eee0ea5acb235a2bdb308,0x4400651672a99659b1379800baa0dcb4747729ab91a,0x9402154cb0bc3ddc2e641132f6948,0x4f66f0ca3fe45407d2ccb,73316443182,0x4a4be61b54165996b298a8fea68d48,0x88900a1cec62a3faa65a,0x88900d17b541579b2b1818a8fea9935f989e948,9384504725279,0x129200261396883549,0x66ad053b8d401b,0x1292f82610db54165996b2b446d5007e0,0x1292f82610db54199459665acad5691b029dc626a,0x94920a02c8d1367aada7f9,0x25240041a835a80b2344d9829dc7560,0x4a4be1986d504b50164689b35dd5f9,0x4098b5a6d1885f2,0x12920060940d3991a236,0x252400c72d00c5fccab4,0x4a4801943975456880132a,0x9490031cb40317f334]
def lit190 : Array Nat := #[4692252362376,73316443162,4692252361270,158914933216,0x4a48b4cd17b6c0f,0x129200242d5066512d20cabd74,4692252361258,0x808246400b31,0x40232005a97d00f34f,0x9490012aa8c86bf20cd2f7235,0x252400c12acca25b21afc80133b74,73316443144,0x1286090512d1135fc71de76,0x94900120a26bf9179334bd35,4692252364080,73316443188,1145569424,0x4a6259df24425d53ede3,0x9400c9aa1da3d62b1894b4139a02325,0x9400c9aa1da3d62b18cc1ca605a8cfe6c17f8,0x12801935586a1cabbd1eb158c660e4165da,0xfc74c1e12e65fa5331a0cc3be3fb,0x714e23b696a91,0x113e3a60f09732fd2998d0663fb,0x38a711db4b02791,81633307337731427,0x11001935596ac350e55de1a3d62b18cc1e848,0x290dba634311bad805,0xa400cc272aef478c68622cb967da,0x22009a76da3d626343e310e6f2052925,4692252519736,0x440134ed9eb1a1ca625,0x9490035db69623f7ca6c15f7fab73e56ea3fb5,4692252519724,73316445620,62290190960683,0x12800943b6cd2014c60,0x256284a1ce66f0900a6259779a,0x440060943b67080531,0x94004a1d9a44862b8cf8a7e0,0x128009438a734891a84fbcc277d25,0x40290514fb114f55,0x9400c1287149def3480591a82fc27e33ec2709,0x111b4018250ed9c238,0x446d0060943b6708,650923864169952,0x100669b94965cb3eaac777815a,0x250c12e905e57ec2749c88f68af,0x2200305b384172cb967d55aeec7705,1145569462,0x251d8c650e31390d1f4e05a63ee293b8909,0x250031923506062b3d,0x4a6d0060943ae3086a0,0x9400c12874843413a345f05293bde6c4c17d8,0x252400c128748434f04e8d17f8,0x129200609438c2005a09,73316442650,0x10149088213f06fa338a6f8,0x4019438c908011181698ff4accea09,0x94028648408c06b31f84ff000f,40686347764247,0x4a3b1c06bd25cf,0x94028648408c06b31f84fd2972f8,0x128018250eb8c2004460]
def lit191 : Array Nat := #[0x95f04a1843c0b1212ba62bc148faece84eb331d,0x12bec518250e30801117b805e18909,0x227c1289b320761685625,2638546906039,0x4a00609430811058189cab5660370,0x110018250c2045e058189c87616856,0x250011883771858d25,0x4a00608c8bf88b8c6a3eee70,18769009326109,0x128008e308781604f625af70,0x4a09277c2b171c03f19f,0x44f9596726cc865b07f742ff731,0x1112f8239366402f09ec4b32971ecad,0x128008849df0ac8272e3d919f,300304149218732,4692252331542,0x9400c11917f113d8dc2cb9ad,0x128018238c8bf88bc0b027b146e0dc3,0x9400c11c645fc45e0581293d8a370,0xe57a913315c09d06626765,0x80711976882e04e82b,0xe4013bd48998ae04eca833,73316442680,0x7e1984e2117c75602746a,0x2018e48f60c2b0fabba234788dd68ff,0x3719e60a8b0fababb3a0b8d1e289,0x10064d50eb9a4c708017917c7509,0xb4b81b0ac7eacaa347,0x1f984e6931c2117c0d856077f563589,0x1f9a4c2035871553feac6a527c7,0x80c273498e108be3a86b190eb8aa9ff5635,0x20309cd263844de3a86b190eb8aa9ff56,0x110009438c708983583d1d,0x100e6931c226f0358c963589,0x406931c2263ff86c2b192c6b2072955,0x100639a4c72421e9b289635,0x7e6955db843a86b06bf,0x80722f8eac646bb8d81,0x131c853d35de1307b5,1145569416,0x250031c6492302d87490ef8,0x4a18e320ede9198e7bce4a6f,0x128018e3246283b7a6a195e9ba8e6e39ea2dc3,0x118e32001a915d5809,0x200c6390606bb85632b5,4939734974316381,0x4400608eb8cf18a0,0x46322781604055642f41709,0x2200304624ee3ce227ac275d,0x110018238cf189ee06556c8f388c77cf70,0x44c50a478160784663ce5c745,0x110018238cf188b3ef7002dc3,0x11314638c9245276bb7,0x8800c11c678c459f7b801,0x8800c11c678c459f7b8,0xadfc63a27bc09c3468beafbe1,0x200c9a75cd2639244f22f9fa0341709,0x4038c8bc6325d5d9d09d3a65e3,0x10063ae6931c8bc0d60f70555d,0x4a182f18195571791a1915c75e9df,0x9400c11d7192313dbbe473c64f7055,0x4a182324626b1c5bc3deba847,0x252dfc608c9189e6b194a97e2de1ef5d,0x101a6ed63295f5a3fcbced53]
def lit192 : Array Nat := #[0x2810b4bf8a057e5f587bf0683e9d7,41798677032981,0x20580bc2f2c36a281b04f774,163276082160,2551188783,0x421886a358704ed8eb135798f8a4f22d124,5350225815310645,0x140020547504f31f0d561f89afc119984,20899319591057,0x50b888d124e8a25a5012df1,0x13001885105e9a52b3f9694054260b247,0x130018e21435124ea070a,0x5f5b4638892ad1,0x4622364319d5217,0x576a1dc87e6d333d,0x3fb70c71072d09244bb56481319,0x7f483b9d59ad3381,0x4c080214351248ba,0x2838b68c710d60ab6194e448ad1,0xa031c4468922403916c0abb19,0x5018e21455124480722d81c,0x142e18e22344912280722d8075819,0x500ae18e2145512448a01c8b60,0x210c458249150e4f2afb19,0x1402006388530553512448a,85603613044592932,0x4c00638850d44980536070a,0xfe8071072d086332ed45eb19,0x17d0083951a9d319976acd,0x130200850d449807a,0x142e388559d1266549829c,0x5022cd560ad20e5,0x140038852c1262d48ad20,0x21004589df10c661d7919,0x5008018e214559d1262d6548a,0x4c080214c0d44,20899319590965,0x14151e710226c082b,0xa07109b324fca,0x5008038853c13a,0x50086388f04a12a4029b82ab,0xa0120848c710a2af99089152014dc,0x14024171b9b424638853055f0448a824,0x1300388551122a661c,0x4c080214c042a0,0x1086230b13bfe6425094f2c2bec364,334389113454858,5224829897732,0x468d25918ff357,0x282a3c62237ce93496964,0x140200638853c2ba,0x14063888df0a920718,0x14024638853cc8a4a481c,0x1402463888db3ca9920d0cbedc319,0x50090665b424638852cf32a9292920,0x2311678549ea1aabf,0x140241996d0918e214b3ccaa4a4a4,0x140018e215724a4a66295c,0x14024e22ce266e1e81e7f1,334389113455264,0x132e664246388b3ce0a9b4490d88bc6dc3,5224829897738,0x40188aa22f5999fa,0x5f4622a7239ed1388bd7217]
def lit193 : Array Nat := #[81637967152,1275593236,0x9970c710b146a6534d,0x10063885b0354a264,0xa1710b145d3120b18,0x4018e2164a24b4455722,0xa0010b44cc22aedaa51dcd19,0x14020085a7528998b44650571aa5,0x500802169d4a2662d119600571a,0x280400c710b4ea513316aa9c4658015c,0xa010031c42c54e974d27e94c5aaa711960,0xdcb174c47962c,0x280571c42c5d311e4a58,20899320039989,5224830034618,0x507d0063885b02bc4a4,0x50b8858a82c118,0x404a613a4016bcf,0x140811367a79cd76625b1cf,0x500802164a68040571a1165a5,0x90b25045fda49,5104067027,0x500801885929a0101595a,0x4c08020a4a6804,0x2604010541c097d8,0x140200e236292c9e015a11367d05dca5,0x500803885b629283278056845c,0x5008018e216d8a4a0c9e015a,0x7886386b09c876dc3,334389122214304,0x4021649e524462c,0x1402008592792911a,0x140200e216f1279d04,0xa17242db141bc34c274ec,668778245606635,0x50b9216d8a490de1ab18,85603615286730266,81637968906,0x2fa42d53444b31,171803362759,0x17d69216daa10c5a,0x507d00e216daa13a,0x500801885b0058046549a,5224830011396,0x1008dbe8e7c4d6a6afa,0x80455026ad7a747f,81637968928,0x2824232db38dd7ad863d0cafda,1275593264,19931144,0x2800a229301f1124a935,0x500801a8e85546d497c4644,334389961114264,0x1402006a3a156946d4944bdf1,0x500801a8e855a51b52512435,0x11ad4940615756fa7,0x280400d4742ad28da92c15c485,0xa0100351d0ab4a36a4b118c15c4,5224843142410,0x8c74ac0b0891251c6559f9200de,0x84e37368c7749abb07caef4981612912488d58,98005042641,0xdc31d2ac2244f22e480319,0x10063975a95816112488d5e]
def lit194 : Array Nat := #[0x225e9fcea4e582724f,0x84bd76be4929101494072bd3d,0x420063bac1af92584485,0x201c9abae4a886330ea2a87d8,0x1006393575c52560584499e,0x3fa040e4aa48863334cec58,0x420063bac14f925844,81638173716,5650708704637233,0x98a8fa135cd896c5967da00fe23cec7f,0xa6ec0a510eda8f1cf,0x2630eee215478c750bd74d73658a,0x80bab4a94c5fd15a,0x4018e5d5be577a494a47c445,0xbe8031dd2df2494a47c4,1275596464,19931194,0x4018e48a507436a11c,0x290e88c33fe29e7fb,0xa015d123ac2269933fc42e6ad8719,0xa015c1290eb094d4268c00e47b02b38a837855d,0x28057048c90eb094d4268c00e47b02b38a83785,0x108039e10c744599b0e9df19,0x280401c93c218e8c229ec0978e6,1893653038393,0x1402b8246487584a436a134600723d598185c5,0x17db8639e12245c8f56649519,0x140200639229a7aa10c746224581,0x210031ca3d509a448abf3c5,0x4209518c96621ed87cd,0x14020063922947aa12245,0x2804e2da31d80ea09ead1875d1,0x1b9b8652a122395f9bae4853c5,0x8570c70efa8872bf3ca419,0x1086622397541b80c99a9d35d,0x280570c714a0ed5ea23111cafcd08eea83701ca4,0x130200a51e122cb5640e32213bd3d,0x140218a6aa8a40eec7,0x130200a51e122ca619,0x4c080294c1e122,0x108039278431d044d9f349fd59f14f59,0x13020055e134114d7eef2eaa0bce46442600fbd3d,0x26040142af09a08a6bf7545f372c9bd05f14f3919,334389147010948,0x463922940dabcc9c,0x420928356557e833,0x420938a0de3cd039eb28a7a623,0x108248463a829a7b8f22d188559,0x28044231d43c1bebe4872623,0x1402092118ea0a51ef5e3c8b485,0x108018a437c898996579705f,0x2100306c531eb61f7528e833,0x130200a51ee3c8b459,0x2604071a3072bcb45,0x13264629aaa2d18d5393d903941ec,0x280d54520f8eba6bf7645b4ed17,0x130200a51ee3c8b43d,5224830422046,146973751,0x2124a02dd35182bd49caeaef44,0x9812351424a03938dd351b585,0x997048d4245284abcf01c9c,0x285c50aab3d8b1804,0x4cb86a12294251d62c60]
def lit195 : Array Nat := #[0xa010c53593b1ea1f9aafe2,0x140200648a1568974a84,1275593364,0x10063a848a59e704,0x401a848a59e49aac801554570f22,0x50484ea1228a435c05db278113d,0x130018ea1229679c,98005079505,0x4018e496d0a436a122,0x5008058a6a8bfccc1dcda2d913d,0x5008058a6a8bf88ccc1dcda3d,44000648558385,0x40296d2a1182e3af2ec,0x500803922967b4a846511998,81637975940,0xdcac1b57044bc5,0x37243414b3cd470de18d856c,0xa0b54c6c2a5b231d768ee69ab,0x131f66485a6859eab8636152d91649ce1da,0x4c08029e63615,0x4cb9028296d037861e762e3af2ec,5224830461494,81637975960,0x4658a6c556c3cafe2,1275593374,1275593368,0x50092511b15131,0x5041699b60f6ed51e1c59,0x1410426811ed5100797fd2ae7223f,0x13104246a2849579ed831151007f025f8f3a55dc,163275951555,19931146,0x237c92abb63662e5,0x8ceaf34db39a259,0x1213a8e9a9e1b06513,0x13266e2118ea12f9cb1d5e698019a2,0x260031d425f3960e92fde518,0x2e2da344fdd3057,0x13266e211a8a1f9c62c7662,0x267e8031d425f3960e92fd4,0x4846a1c750159e894d73a347,0x4c41b88463a84be71d4a40567a2,0x2e377dd2b08ecb49d731,0xb8dc97d624aaed605111365a,0x261d8dc6e213a84be72c7558444,0x4c4171b8846a3ee959e11e2b70765a15,0x4c417199b8846a12f9c7559e11e2b705a,0x2051f3852235b829b3863afaf615,0x4c0063a84be72c59e,0x14121a19573b5357137,0x14121f9ca3ff6e0cf1d7f6d6f,311424,0x9924137082cddf66921a,0x132452c826497f082cddda48,0x13d7fcf082b4d09bb69b0710f58fc79c4,0x261ebca0d9bce6cd3431eda,0x2606cd4ea0f9e169a1376d2f53188ccb,0x14077e3a7b3e7859ff5b45f05d9a5366c73107d69c7,0x14241df95cd4b3e415a681283eb7b91,0x261ebc366a75641f2cff059bbb4a6cc4,0x4c2b9d8cffa2f905d516a9bca4612ed53,0x151a2e84f910e83e7cf,0x4c3d7941b351ee9c,0x28295bb48d1fc8]
def lit196 : Array Nat := #[0x207ec73e61e06319,0x101a41514d88fa5aa05b,0x212a90e680bef8db84a0b10e771877daa4327b3,8931940446991,0x1c1694535c623e9296aaed49b359,0x1084b2055d80bef5d5c6dff425a,0x4242ccd0027418e,84112649066509,0x2108859000bef09a33e946ff86,0x1090b0873408fbc59c27e48e,0x423fb94430294ca42468ef23fff949796c76c39c35c683e7b3,0x1084b20529948092f2d84d0d,0x1219bf90ddf3e7b3,0x842216400aa53,0x98859b00ce7,4540060532750,0x4212c03453464eddad49ffc5,0x4212c800d161346,0x57362b2475ea439ea5b,0x6c4a0186968b63ae507d1c75fb095,0x9962c352548ce8e3afd1e7fd,0x16a4a9f9b4e85799,0x26090252a80c34a4d476815eca5a507a919d3b5c75fb0,0x4c1155849a6592a467471d7efd,0x1b10186968b4a0fa7c0285795,0x2608a14abba030d2906b40af652d283d49ecc674ed71d7e,0x842580bba050c34a58a5a7b3,0x130461269964a95d7573eedfd,0x362500c34b45b1d7283bab9f6885795,0x1b141057f6900da2605b,0x9824094aa030d29351d05a057b296941ea575d5cfaf74,0x302030d36bafcabf95,0x2109601430d29351f14b577e,0x4212c05dd02861a5352c5,0x84a599a0309a904b4a3ab1177188f9f5fe,0x3b66a4da8f8de,0x21096400309a9351c25a,0x42cd03809784be09f95,0x84210e69ffc0e120979f920bbdda25f9d,0x4212ccddd028e120979009fc905de,0x42b12101a427e2d95,0x84a2043bac24f23ff009fcc8e27b3,18160242131264,283753783301,0x9822166cba7,0x10ac0184da3fc45e24f46f499bfa6cc6,0x2129604a880c38c47d3622f37f4b557e6d1f5fe,0x262a970fa0187148351fea0315,0x2129674a20369d87188fa6c45d2d52d91a,0x1094b3a5101b4ec38c47d3622f1074b56e,0x13142b6c13909510187188fa6daf6a6cd2d579a,1108528768,0x4cd8e7a2539527e2ee94a334d37,0x42d897c5dd066837e85,0x84a6c73d129ca93f1774a519a,0xec73d1cbba52b7bf95967f2d37,0x108a39625f44af2ed28cf31cfe185,0x10942b63905e894e786,327647718603,0x858294d1d0612eb7b9d,0x1094db0554842494e7a95261a,0x84a15b60aadcf4124a73c9365d8,0x42510b014952e16be85,0x10b6552564faa4fcd29526cbf2a6ce83eccb]
def lit197 : Array Nat := #[0x8561cf24d97e521da6cd6f6c278d,0x42510b01494e4b8795a,0x24abba52a5c3f2ccb,0x92bda365de4ec6b1f01,0x109442c05e894e85,4666614043543886,0x4229548616e9431aa2d,0x108ad954e48584d85fc2dc6,0x10842956862685ba50d22d,0x161d95b50d30bf49e54de81a92b,0x10b054c692090ed96f2b097a0f80fd906b7b9d,0x1db078f127ecb7a13b20e52e503,0x4210adb0440e4bc24f2a6da,0x84f3c827c96ec87,0x10987656dc34c2fd279536f292b,0x98570a634a1e841765bcad07d90643b,17318956,0x262881000c3bb68cfbe33ece7,0x4c51020018ed844170,0x262881000c76c220ace7,0x26409031d0bb00d078b,0x13048120661d9a01a1c2019e3fe,0x4c1144080063b61105,4540048892854,0x9840de364f058ccf5212ca,0x4fefca3ad9358847e72331f3ff9aec4677e57f,0x42506e51d29a181b26a8f655945ed5ac8cc7ea4259aef211,0x84a204003728ef943c35ace7,0x281000c71ed6d056084b,0x422063bca0a3ff9e2e7fee45a2ccf7,0x108440638f4a6828f173ff722d16,0x9880031c7a56078b2c9c42af,0x108440018eada1a2b0,0x4220018ef175744d16972cf7,0x84430c43a3813a61cb,0x120661f0a6c5dca78f2776a,0x42110006381682a688460,0x8421000de02e2953217cb26b4cc45a7,0x108440018e05ad68a,0x4218e29a329988460708061cb,0x990231d465d2e78c91c45678b,0x26408c751974dcb86bff1923b3dea,0x13204638c4f465d372e1affc648ecf7,0x26408c730d1974dedc90b86bff1923b65ea,0x119870923b65cf1e207,0x421063984c4e5343592d331332c47a6f60,0x425061d29a1ac9689b1684b,0x260c7518b33a751d7,0x4c006a2f7ad973c44d6cf7,0x2a0d9362d54f93bb09f,0x9820031d45ef4e78c91ea,0x4210018e31394d0d0d64b4cc4ccb11,0x210800d71c62729a1ada1ac969d,0x42110006b8e05696,0x2608a2031cc2627a1acbd456e01b998ba60,0x201c82b3eb3314effa,0x222880c730989e86b2f515b806e64c8a0,74384161093419354,1445257428473,0x210840035de2e9f1674a,0x1304006b9a1f99ffcf1f3efc974ec6c9f,4540048894862,0x262840c9db28570,5222793311537]
def lit198 : Array Nat := #[85644293589305877,0x4250800662228f70,0x42b10068bc3d99c7d8931,0x10842001988837c5189d95a0,0x842103220e2a8af1c515ba85,0x108420019888af2256,290554539378826,1389077,0x210800ccb38aac9631,0x421080068a46ac961d80efe47f,493152170879479,0x8421000d42da74e9c52354c7f258760,0x109491ab25a24fae7b3,0x8421000c0ba342da74e9b2ce291aa63f37fc96,0xa8401165eaa2d07,5673620576,0xa844554c7fd54477a59,0x84400837a8d863a38b9924e8fb,70938263982,0x9831c5a332bb93ff,85709158202183274,5073323095332656,0x110800678a4538bc7b33efa16,309063257778059,0x4c11020019e2914e39,0x9822040033c5170d1434e,0x9840c52ea2a76f0,0x1318764003276c0524e4be6657,0x98c3b20019e0d600525d60,0x4c61d903148832d1b892657,70938263946,0x847f72007b23a3475a82a,0x13001994ea5b596be3902becf0995d1500e84bfd65,0xa03327d4b7946a0bd00f09f,0x4c10fee8274080067b28d5968ef67339f02becceff856,0x4c19ea53902b8d5db1629f,0x9833c72057d96c5881ccae7eb,4540048892832,0x982003650ad7c77be9b16bf745,70938263950,0x1318763327d4b78163f84edb69ee484f16807,0x4c0067a0c502b8abc536929b3,0x421080067b2e20,0x4251e911c5a4ac1bb,0x13068e3d5d34eb24759,0x10940067b291aba1c5a4afdd6,0x84a0033d2357438b497959,0x90f6154c7e2527d5e4754563e3,0x108420019ec246a98ff5133a93eb3bf79,1108410374,0x9fdf956129c19e60e69b0ef9fecc563a3,0x212881002571cb3e88d56b3ef3531,0x32253246f8a5bc9,0x212881002455c72c7ebab0,0x1094408012b8e5aa547988f26f668e62b31,0x98a5d4b7a3ac9f,0x212881002571cb3e9faea0159,0x210880055c740b1faea,0x262002451c2537d1915fe00e7b53531,0x50212290566559051d1d6c6c17e13e487,0x212881002455c72c09f329b28c8aff0,0x131020049a3961298c8afc5de3570131,0x9822840055c023ac9f,0x4c418452625315f80c839be959]
def lit199 : Array Nat := #[0x2220024ca287ad9a3402ea93,0x8840054853346f992a5b,0x8422001571d02c7eb,0x10a05020048ab8e59170,0x9822840055d0a8a02c9f,0x10a05020e61584a6032514239b59,0x10902122836e39861605ab4a6847363a39a359e69d3f2a,0x8422005cc302d5b346805c50e47f,0x4211000ab8e816,0x2a4694dac8a5b15,0x151020048ab8e1578ed094e89faf0,0x4c1144080122ae3a0137d02b71d01,290563130319776,4540048911246,0x9822847122ce1decd4450a7067c915,0x108423889b6459f4ef66b3ff1131,0x98228470af391670ef66aac3118915,0x5020a418a41d1e0487,0x84220570af389b645b0,0x4c114200e1b6459c01113115,0x4c1007d31f26c935,0x98210014dbe4dbac0f,0x2608a11c2bce459c118915a935,0x98228401c36c8b3802b8f118915,0x130401262447fb2cc85735,0x2608024c48fa8ff65f26c935,0x22000a5b30e2e1678f2b7,0x2108401c36c8b380304f,0x1084200e1b6459c013115,0x11000d8a47d1d1cd32487,0x108420048ae226d9160131,0x1084200e1b6459c018915,0x2608810024506b05a43b1cd80cc85f259b44d0af20735,0x10844002ae5896647f,0x36324cac3e9f12f3cc3c7163abaa0,0x4211000ab9611,0x982100245170c3582d47fcc85f4abb44d0af20f35,4540048911254,0x88a1001453136c82af4eda74f0,0x9962d20b120abd587da0277f7d59,0x203930ca14c54cdf30f,0x13144080189281ee4c328537115,0x4211000af6c68c940fb547fb8fb30c98a14e0ce61b35,0x4c1144080189281ee4c3285315,550409545365,0x84220015ed8d18a413789de81e8ff71f661931,0x26288100170d8904df40f72651197115,0x2114c68c4347441a3fe65f98ef87b05f,70938264238,0x24009147b3a761c258f,0x13082904f62cfa2c7cec19e649f,0x211002452091fd14f62ce61f9d3b0,37385891594037,74381962837993294,0x13082904f562ec6049f,0x84c3b2002885048fe8a7ab17630,0x982001b1679a3be85f31,0x130800a2e186bcc351e68f3c85c68f0a931af35,0x982100145c30d7b458ff0d479a4de49f,0x260053c8a7ab1f6013f3461c4ef1293067,0x900170cf563faa053,0x4210801229e9d,0x9001541ab61ce,0x4800a4595641f0da58f]
def lit200 : Array Nat := #[0x109400a420f0fdf244cb1e6,0x202058b32bc4cbf5dad,0x161d805216368ccaf2cf,0x9802044bb0b16657e5b56f5c49e2,1112572560,0x26000ac38240024302d70f9ca8178cb8e879e2,0x108e2002987048255e9a4302d06f8817bd,0x4238800a61c109505348605ad837c,0x1094b9858087281d9c477762,0x130e298704414d6951eba7,0x42508284ab60d,0x131736714c38220a690b4e4f,71204643114,0x98714224d97895b84fffb0eeec65d962,0x13143802844963ff8eeec65fc9141,0x9c414c2cb7f6549834,0x4c50800a4887847755b9f1a20f5581,0x98a1001492dc23b1979585d56e7cadf8,0x98a10014c0892dc23bb32aca930bab08f,0x4800a496da54ef7237,0x109420a1160ddaf7c,0x4250a61c108726b61ddd7141,0x9c524b38a95e174,0x24249df2cbeac8dcbee20f,0xae6ce20a7044966b6dd2cbb4c65dc5f60,0x2710524b00ceb8b1cf4,0x4250828458376bd,0x9001492c02d6d23795,0x4250828458376,0x211efc829cb911225fac58b,0x9c400530244acb3da44b117a4cebe54e74,0x2710014c38224b3444bd845e2af491d95,0x138a4969d7b8a95f4,0x138a7125e1c4adb08bd2675f01f,71204643094,0x5a1e41493ecac75db5a65eb4,0x131461219a655bfce1fc4e535e407,0x13142006121a5768ebc73e40ed32adfe46f387f101,0x425082840df2f5a,0x4250091f44a61bb,0x26102243347efd1391d,0x98a1004c90d2bb475fc4b3e597354d7c83e49e207,0x13142004866b68ebc73fc640e429df,0x4c5080187044866498e6da3f7cac75e39fe32073501,18228388627324,0x98a1c50cbad38a95ce74,0x2628714966b24da5a7152bab0c06774,0x4c5082921975ae1d91ddb5646e9df,0x2628c24334b7f65d1f14d7912e70e407,0x2d0f4a32fb6aa6bcbce40315,0x2628710530e259ac936b87a71d9bddd01,0x4c286b04de6f7,0x2628710530e259ac930d6ba71d9bd,0x91325237f1d93de207,0x2128414206a6bf6a515,4666467488579702,0x4c6879532432e81bd0ae3ab103ab0c0169df,0x98d0f2a64865d037e8a6bcb168571d5881d58600b,0x48712197646e207d5,72913554509057,284818572301,0x26343dc19f455e9d3159501a5,0x4c51e4a4861a3eec2bc80302fc51d08e00b,0x84a1490c22f1a3f9da73ba7b3857900711759]
def lit201 : Array Nat := #[0x109400a71219f445e2af4e9cebfc01,0x138a62615b221f41f3d98fdda,0x2114c0d6443d7e70a3ffb9296ccb,0x84714c4c3324c5675f60e2e21f1175f9d07f4,0x5815887afcd947c698f991dd985,0x84c4c20acebfc887afcd95a1f18fed31f3334f1d,71204643132,0x4c50e29871289cd64989bc55f387157152bf519701,1112572548,0x4c61dbc945230a8ebc05f8a3995c68e00b,0x4250a2918045474f96f0e2da,0x109400a29311804574,0x10802bcd8c465d19cd2b5a26bf558d,0x4cd86073b4b5247d12135fb69e3cfaa22f,0x4cd9a5a923c79cd9f333c7,1105244516055,0x1326d860739ac91f47c48555b4e207,0x2128015379197d89460739cb4d29ab5247d14df909aff8,0x109400a70a4946016915,0x4250029870a494601,0x198a6b47c694f1d15,0x422bc251ac4ddf46f7,0x108e29898a4946b1b4e9bb605b2cda,74661282162317958,398510319347,0x130a60857469a2af,0x108e00a61c2925c9615,0x1322ce1e7255965a39d0416cf3b5,0x84714c79167255964e74,71204645560,1112572586,0x8eb68e12eba7ef,0x98714531a92f19a3bd9f3f4,0x10802bcda34b2e7232e8daa555d1,0x213c80538531a59719746d1f3e978,0x211c014e14c6965c658dae8da,42882372314095,0x84a00530e14c6965c6,0x138a29963a4bda5b4,0x40296ad5532bb1cdbd72cf,0xbc80539725291cb592d5aab3a715c50d,0x17900a72e4a515289396b25ab4d5545373a715,0x17900a72e4a5152898d6b25ab4d78,17383946,360842334413,0x210020c82cb0d2a36333082f92439ea,0x8440082cccc3e1a3d2490d,0x108e200f841905b801,0x8405898cff6e0d,41839501110941,0x210020c32c45828d896d03d86a,0x261c00832d6169b0d20da1,0x8420cb30a520e8e05e1cb,0x211c40020cb2b0ec6c2d361b0c17d20d,0x261c00832d6169bad26da1,0x42004196e922196d03d860be936c81cb,0x11302da07b688a482a5fe0,0x7051e9b122ec2909bdb6485113ff82b55ee,0x260833432b74910ec2d6182fa426f9047c,4557095593016,0x108442958519a12f41765982c1be481fc39ea,0x84701f08320b3c9ab01,0x2600321d54c583c634499e4b5,17663745397005]
def lit202 : Array Nat := #[0x84f2008320c54c5828d03cb6a1161,0x4279004190e98a98b05178b6a,0x4c38010658c4f616abad2a1,0x4c004190e967a4b5450d,0x2600321d54c583c91792d6831,0x260031ec58289a3ee493ffe0c17a3a7,0x100640b278abb20f,0x4c00418f62c144d1edb7249fff05860,0x2610008320583193de9678b5292d5168,0x10880041902c18c9ef4b3c5a9481cb,0x40110a9b1211fd4525,0x9840020c8160c64f7a59eb1290468fd,0x80854bd6500a6a9c7,0x130042a62c145eb129046854fb55cffe0a9d361,0x9840020c8160c64f7a59eb1290468,0x4042a6c30b88f6af2daae9c7,0x4c20419a1958b27616a5208f6f4910d81677f61,71204618640,0x423be19ce1a31,291234183669560,0x42380106918754169c931c367e4f96bb305b5,511918908381025,0x108e0047545798aecd797fa43b80b973d84e3ef,0x423801067987545798e0a341cc21cf97a32cc17f51444ca643b,0x42380f8419c62275457a0b4c298e0a338701,0x8470020d348c3aa0b4e498e1387b5933973f4,0x9834c5cfd181,0x108e00419c798754169c931c270e433b5,43212832123831,0x108e0041a479889d515e63060a222bb36599c8290ef4,0x108e00419c79889d515e63060a367422cb3ed,0x8470020ce3cc44ea8a7457a0b498e0a35b387b3a,0x42380f8419ca96,0x409225f4d86d07e5,0x84700e44e0e03ef,0x211ce66e0e8b3375,0x4250091e89a1f424f667333e1afe2,0x211c02aedcc10947da50e64d7f223ef,0x202aede09d264d7ea135955,71204618666,0x745e5af0cc6e663,0x130e12281947363ef,0x334e9f0a17969174edb47cf31,0x13104f161050bcb492e7a76daed,0x423880041a69125a0a34,0x11a65b2683e7b4bb7,0x4c00699e5a83e7b46370531,0x9800cf2d0506a920a97f55,0x4c4138033cb4141ab4bcb49ed,0x4238800419c7925a0,0x4238800671e4988b0649b55fe553e3ef,0x4c0067b05d6abe9f2b27c70555,0x4c0069a479259774f9855968f8e05fe8468ed,0x334e9d796a9f6ae,0x4238800419c7925b4,0x4c02649889d5f5aaece71f1a4bd31e957e5,0x108e20010671e496,0x84a10338944e0a3ed2863ef,0x4238019c7b3705774593e382ab6f055,0x4238019c7b368c15dd164f8e0aadb8a388be370,0x423807337057743e3ab6e35b463af,1112572166,0x4efb2190105c9,0x84701921055436fcc58a7b321]
def lit203 : Array Nat := #[0x211c06484157140fee6843c47b3,0x108e032420ab8a07f73421e2,0x8471007c26484157140fee6,0x260174503f266305,21141675153821,0x4c03ecb8ba2c9fd09,0x206585c69b656da1,0x109a1e07d952a0be0ab8c3d6cba2,317811181321629,0x4c4db90be22017f90905,0x984008709a90fb2e9142fbe88805e4f909,0x844002214ab35709aab6387aa43ecba450be7b3,0x21002215709ace7b1b2e91fd,0x1094204420ab8a30,0x4238803e132420ab8a26,0x8193e9cd36cadb027a1,0x1080f84ca960ab801d8d5fd6cbb862,0x2465d36203bba4442e617,0x4250811082ae28,0x108e03ec9082a219a2,0x8471007c264841526d8a4be6,0x4c399ce29342f817cc262afa90952b999d4de257,0x4c388004a9359ce92f14990d805fa1,0x4c4053612bc33515f8a1d7ae37f,0x108800440660a936c525e09fb2409,291654120639160,0x108e03ec908326866,0x42380f84c96420a9ea22a1,0x42380fb2420c9926,0x2616dc8213322639d,0x26007af2084b6ccb1dc496053,0x130019b932984cc7ef402e6a3a7,0x4c79200c903d417bc6532db90514271663f337abc7,0x131e48004c903d417f503d12dfcb6e414509,0x3740c9bcffed979d,0x13007a88856e8105,0x8cfadc8b02c49be7682ea8f,0x403d90952a6053,0x2620bcd1f1004d8ee6a3a7,0x1310194179a3e2ba4df3b8ac7735,0x4c0324064f505e68f8a4f5b2e458160964de93b9d,0x1080c90193deae5345681febfa8ac24ed7aea8f,0x20207b25cc12a4edaef8a053,0x2100f5125c4a93b125f2b1ddb657ec27e9,0x133aadb9329c9bcd4717323a7,0x8402033d56dcc592653b8964dfcac7741fe29ad8b09cb9e03f,0x100bb1dc64f8a03b,0x4201ea24b982549d892f95aeec776de9,0x10804064f7aad7a888ca725cc12c9bd27624be56bbb1dc64e83fc5,0x108e200f84c96420a9ea22,4312245350,0x4010f60a9e91f5a1,0x131479200f84c90ea0a9ea24640941,0x1308b2e30b84b39f64d9e85f2e7962e82e61b1105,0x21108081e46cba4097d673ec9b3d0be5cf2c5d05d5d661b,74663454883620873,0x7d584d2c5cfde82e8aa8f,291654120639144,0x422001101982a7925ece792c09,4557095634986,0x9c401f209184e6,87961197603596449,0x2110020b291a3e62149f22,0x2421034de498845525b062af]
def lit204 : Array Nat := #[0x4220600a4043a2516455e,0x5a1802848945915e1c0252,0x4220600a4043a251658,0x240c014728ca1a397,0x108818029010e89459,0x90300520744a38397,0x422002843a27055e,0x2020728027280f19,32238745897,0x2841244a00fd6213c7e6d336151,0x50b18825a66c224f,0x784518029080e922500437e2c5964d809b0f7b76,0x1e114600a4203a4894010df8b16593e966026c31,0x784518029080e92250055436afba598,18382879695373,0x85c00808728e00f0ae8ff583109dd19,32238746921,0x5a00480e5f7a8d9770058093d59275,0x1680914718093d49452873ff9fbb4a4a21f6,0x2d0c008758c9128e3013d1ef6ac954943f8fd658f,0xb430080901d6333244a38c04eef47bdab2567c85b,0xb430080901d625c39992251c01602777a3ded592,0x40120397dea049eacd2ea58f,0x46814137962d0be017,0x460101203ac6251c6024f7b56396975,0x468245007e9436dd8c,0x2300240748a049ef6b4cf9e7ff3f701fa50db4d76,0x14518040480e9225174613d1ef6acd357c58f,0x5a1a091409b0b27b213cc,0x100e91746c5885fd9872,0x403a45f7b16221d85796947,0x4080e60f5a6c427b0af2d28643b,0xb4300840758c9128ba36024f7b5a6c2c5a17f6,71808123810,0x2d1030050871922f20a53d2,0x4220600a10e213165879,0x42687805096269f31664427352,0x5a1803844cbdf024e50bf417d9,0x109a1e3005087589a7c44c599109,0x5a20010c69c3f5571535649d9,0x85c0c2589a7cc599179d9a52,5073149394581086,0x2d103005207312e632f7c5d390dd9,0x100e32f437a7eb5157a84de,0x3a3c86adf284f0adc5,18382879696473,0x5a20038cd1718d9,0x4220600a10e2131c49e,0x1684b130c5e83d2c0f,0xb48a30021c6216f153424c5e8326f29,0x1091460043844cd1718014909693c21262f91,0x10b818438448663345c612,0x421803844cd17181539c3c91,0x5a18c0139b529,0x4218010e2e1c8638c61e47ff60d,0x4600e2e1cc7213e481d00e85b,0x42e0610e112198cd1718,0x1684312aeab862a6acf25a349b501329fc82873,0x108010e31c21da55da50b6ab8212f153567949b50191,0x42e0610e11215bb98e2ea55e752,0x168e31cbd0dc3e58cceea6534179e9,0x168633cbd36780962e82f22e2a57,0x108610e31cdbcbd0dc00457e58b166677591,71808123814]
def lit205 : Array Nat := #[0x8440c01421dd1a3d44ba5e,0x8440c01421dd1a3d45941498,0x10881802843ba347a905749e,0x120600453c59570fdd9,0x211030050877468f516645052,0x85c0c21cfbd089a3d459,0x10881802843ba347a8926cde,0x90300228627fd55c3cd9,0x21228c0087379c854487460262f29,0xb430021ca3892aa12d24056b5d906758,0x5a18039449570fa7449e58f,0xb430021ca3892ae0b10efe419d79e9,0x210c008728e24ab8212d2474602b5aec43b91,0x211030050877422de72134b9a3d4712,0x48180284394555bcd9,0x4200a38b87210b8b6084b65010d,1122001934,0x21228085d325a4af4e5444b5de2850d,0x4220029012e99259,0x21100089772c394920c746bb347db03c9515f057,0x844008aa0cfc55ee7c3a8b8f324f751,0x422040115490665be2af73e1d45c77d,0x211000803325fb10ca5de12e5872991,0x210170acc938c4ad6a0ae34774,0x8400970acc938c4a961eb797755d7057,0x42200404ba649e7c9d843a0cf94c6a7d,0x211082514ad91a3a3ff90c,0x168801032fa5125dea8d1d81,0x8440080974c93914af93b087ade5dd31,0x211030080974c93910ccaf93b08729,0x5a35dd2d6d2f9d09cc,0x8440080974c939165087d9c64317d,0x211002025d324e459421e12fb38c901731,0x4220600a404ba64a21995,0x8440080974c918f87fbe57d79,0x8503c91a8cf0a5dc8424c,0x844008090197c55288c4a4ff73243504aecee515ed9781,0x4278c7c2127bd82031da59d51,0x8440080905d32511a8c9894f95a7fbe57d,0x1680498ad545bad09db7e15197ccc,0x4202e1599271889ad8d545caff4,0x2d40914d6aa2ec791f3a5de8117d09db4c,0xd8d57117974d84e957,0x8440084174c944c0ce0535b1aa8baac79,0xb440080acc9443b534b1fd3618e92781,0x2110020f0acc9446b9b5b1aa8ba824c,0x84400520f197d28b36347460ff3504b29c96e515e95381,0x84f46921daee2036ab92dca54e4a59d9951,0x84487b94a9c933f,0x42e064264a2193129,0x4200482e48d46777e66ef33a509db4c,0x8440024174c939126a33918fccdddc5f74,0x2140f246a33970ac97721b0c,0x4221e498cb0b36,0x8440024174c938c449a8ce5818adf3377717d,0x4202e1549c62246725a34774,0x2110020f0acc9446a33966ace31aa8bab94c,0x108800a41e32fa51319a307f98d1da82496e515eca781,0x42e064264a21931,0x4220012e992722891947d82ca3eb74,49549161571276,0x4220401154a2f12d57bfcd45c77d81,0x211025c2a945878968f9e51ff35171ec7d,0x2110025fa429775d9abdfe4b8e4a8af8d2981]
def lit206 : Array Nat := #[0x10884b02d1f382ca3ec8da9,0x42e064264a219,0x100c054dcaa55e74278ffa84f4,4595720021154,0x8c5351d06f33210ec9863ff,0x2110300508920de64cd5d08774277105,0x8440c01425d324e20dc466484c35d59a7a48e8f4,0x108812e70c51c54dd5a9d56a92d,0xb4238628e2a4d5936a5e37189,0x5a78c4dc248e207,0x2110014241732b9fa2242668a8e2a6cebf5526a75,0x2300628a6d562a9db5a4c5f1cf29,0x4218041b88cc98a29b558aa7c9b4c5e3ff,0x2a29b62a7d54ed200be1,0x1514daac54faa9da40be00b,0x8c628e282b6b4d4abee33e00f29,0x42206004b92659a0dc4664cd1d5aac2d,0xb430023dfa42668a8a6f0d122ff529,71808125330,0xdd30c8fce26566684ed7724fb51e78f057,4706086055983385,0x211000905c72837301565fbabaf4,0x2d103142185a0ab20b8f81afdf,0x168431641b18367ec9a20bbde9,0x5a20628430b41569105c6c603764d,0x4828478c055a802fa0d8c06ecbd3d5,2544986336483,0x2d1031423c61682ad4017e44171b180df36,286632165,0x2d1031423c2261682ad4017e44171b180d,73531520320897,0x85c0025d31ca0dcc055b374,0x2d103148087261a9682c4817d05c6a75,0xb440c508f08986a5a0ab5005f9105c6c0d,287232501293,0x2d0cf009c9922f29,287232501377,0x84414438212d69015b2733f4dc50d,0x211031472668908ef884b5b6a2405,0x1180b8e7d7c728fb4,0xb4314f089922f92fa6ae890357531e487,0x8cf7aa79cbcf3bf,0x4218a7844c35f5917c97d356b512541a20b75,0x8cf1af9b52d93bf,0x210c53c2261afac8be4be9ab5a89326a0d,0x5a19e3930d7cda8f8eff6473d8473bf,0x168611e3930d7cda893e60eff6473c80ec23,1122001958,0x84400241728674b338dcc216ed8f2d,0x120481b1e3a3af05,0x4011431671b1e92803a34,0x2110240a18ce3c1b1ec423c76405,0x4012050c599c6e363e27ea34,0x5e50c671e0c5166c6bb,0x181e50c6f7b38f06c7b108f928b36,0x4220600a40482e50c,0x120601015509414b0e22fcb4,0x23004adbd408ffc75f978a2aa72e3abcd23f02f,0x421801095b56ea047fe3af9dfe59b578ca128fb,0x421804047942505a2fb6c08ffc75fab3bfcb36ab3c,0x8022e8d766da3af9dfa9af2cdaa0be7ac28fb,1148929967489,0x481801205016a74,0x424519489716a9a997285752d]
def lit207 : Array Nat := #[0x21228c2280b12e517faa9a9975728575,0x42796eaa597285b182d,0x48284796a1972b186f7a6cf6,0x108818a11e5017aa9abc,0x84414240f280ab75535338d82d,0x120a11e5d1ad460c58c32e7cb6,0x2840ba35a89223f5b0cb9cd7e39be5,0x60a306184d7ebcb79,0x142088fd6c26bf1cdaf2c0be22f,4488007685,4488007721,0x14500a42e5285b419,0x2d14200fd42da6dd311652a9b3,0xb48a508023bf50b69b74cac44c52e769fd17f295,0x5a4500a12e011dfa85b4e99529ec44c32e769fd17f2,0x2d228c014809700928efd42da75e1aed952675831,0x462941da07ce77b11,0x5a4518029012e01509477ea16d3c,0x5a4500a12e011dfa85b4e98a0fc545f61973a53d972,0x5a45180290120b8054251dfa85b4,0x168829011e52859c19,0x90508f50b38c5996cdef65,0x9031423ca50b38c58c32e7cb6,0x8023c4873dc9286bb3a56d6d99aecf1ea2d87,0x202023ca48b55d444873d61c9286bb3a50079dfdb4d7678f51,0x90300520240f2993448b55d311121cf5872,0x40120a18b0f57dec2bcb8e7e03e7,0x4818029012079425c9a245aae9831,0x4818029012079425c91da245aae98,0x4629011e1d73a5d6531,0x2314a0ed092223e7,0x84f6c436b852e50ad87,0x4220600a794c95aad8d76cb30f497521f5c1f6972,0x1086404794c9730a5263b61db6f26f,0x4219011e5325ce977cf5a552b931db0edeb,0x210c808f284b93c3254e74bbe08fad2a95c98ed87,0x108011e509577c35db2a55c453674a4c76ab9dfc01f26f,17531280,0xb40154382ae0a6cfc661ef225b59,0x2100550cc7ef55c1d20,0x840154331fbd57074,0xb40154331c7ef93058,0x21010abef1598ec15d32b979e0,0x840154331c7efc1,0x16802a8701174c59,0x5a028574cd13674275bb9dff2,0x5a0284e80cd1f54271ff3bf999e752,51734802185,0x2d0142bf73954480c734,0xb40329d4b674867cc7b4a3de86a13e42e44f,0x21005329d4b70a749819f195d8f6947bd0d,0x21005329d4b70abf73ad64c174cabe32b999f2,0x84014ca752dc2afdce93010cf8caefa947,0x4200aa15fb9c5c3b5c0480c,0x805509fbc45d25b959,0x4202145774e551205d25b9734,0x10802a14562ce7084b737a1a84f7d,0x21005428ac59ce3f7884b726570d,0x21010a74902edccefc77f49b2e58f,1122003342,0x1088015d7760a29f64995e970174,0x211001543760c08a7f195,0x2110018dd82ba8a7f1d549734,0x16b05e7c52661ebcb75c2aa9a04363f7]
def lit208 : Array Nat := #[0x206c85c2c5da10af69df,0x205431c9370d0e2c,0x8cabb4824d157e04302e6ae91ff075e653,0x19987632aed2093455f81135748ff83af,0x809709aea43fa3791623ab,4514702311087112,35271124729392,19380135709799,0x102a19527ea8709b02cb2b17453a44e8,551111323896,0xcd50c61f7ac588a3c,0x6618e49e58851c5,0x401919241eb08a049101fb1ce368ced2f,0x102a1918e492507ac228,0x333d62c404f8d2f,0x4e4925620b4409f2f5a56c7b8d,0x4f4e3113772b1,0x102a3924908b1ef1890231e312f76672,0x8151c9248458f7ac20b440963c,0x139278c601024e477072fd,0x100639209e58880409391d35db3df2,0x33241105a20ee0addf498f886dafd,0x8031c924a0f2c4168812723a6bb,0x403d392490ac2046077772,0x40a86463924941eb08,0x205432a4c3cef58b488afa3c,0x27a31c93cb48fb474a22491f2,0x524110ed22cd5c436207,0x205431c920f5923ea2be8,0x9c93cb3ec02221cb51f261,0x8072413cb48fb008b0737aba3625b51f2,0xd4758fb00853bad0eafa,0x102a18e4827ac91f601160e7c,0x139279691f601110e7261,0x80732bf6425a47d632b801e20b455d8d,0x100e657ec84f2d23eb0cf7cae6c1803c41652c73,0x201c904f5923ec022c1c8eb3df2,0x19922d3995697a294addd3ce00b,0x202411688732b2474a7a77da697a2c294addfa,0xcc9045a723b2474efb4bd14a56ee00b,0x10120b9647d613bec734529b99401e2038d,8611114435,0x330c724a70d5cd9ca6225bc5,0x661a957dea7173cb34731828,0x6618e494e366562c,0x6649678d995361670e1d7512eb89bc73fca20f,0x465f7a8b3b3290b09b0b38721f9680fe0ce017,0x6619251678d994858b94d859c390fcb544bae39f,0x2b3b26a889bc68eda7,0x159d935b1ea9b852e7a8975c4de73ca20f,0x1197dea2ced2aca42c26c2ce1c87e5a20b,0x198649459e3695652162e535b1e97b54dc2ce1f0,4305559094,0x2054352fa987d4e109169a3cdde8d5,0xcd50dc2d1b347a04427c,0x4e494439661e29b1146c455edad57c5,0xa0cd1c43fdc2c8a0ed90724f,0xcc7a31c929c2162d4087cf51fd,0x102a18e494e10b28,0x40a8639253842cb1,0x2025c053473b58857b6a47ede3,0x40a8639253842c,0x2055eaa210bf419165bb20e360cf02fd5,0x5482fb20e344427c]
def lit209 : Array Nat := #[0x102a1925165b0e826c0da2af85f965e8,0x205433cfaa43d4667aca09b0bf2d75d5,0xcc92cf17ba221b0585dd,4305559088,67274360,0xcc3231c928f2ccab17c5,0x232352f4987d47ac5b6b9a20,0x661918e49479665c5,0x23333de659ecca72de3,0x8c8c752f4987d4595b66560b7c72,0x8c8c752f4a8f6cc35e320f2f3c2b6b61f858b69c7,9919136208357213,0x8c8c752f4a8f58b6cc345a730ada9c7,0x100f46463925165eb36,0x350deb2c77ac5a8d5,0x5230fbcb288a6c5455f057,0x4f46392963bd62d408a229bb1,0x102a1918e4947ac428,0x4f4e58c6012c4572,0x27a752f4a8f58b2ddcc4b4409b1,0x232752b2bd40846b2,0x10297a765e4108c44216915b0e9c7,0xbd672842361d2f65e75d,1051161,0x6a3368992a734200f875cc2642a1f,4305919038,4305916802,0x402876e5a75d5,0x16e7b95af2eac34986c42f02deb,0x132264c0e7560eff022875dc5,0x27a614d689033f749,348758964357553,0x13226479613c6ccb,0x4f4c70a6b707562ea3fcfdc9599ecd7c1,0x27a6391344981cf2927751186930d885f2,0x98e0e5e2489ef2ea230db839a9c7,0x100c719303983bf887db592662fc115c5,0x4c711cf8877fa0798bf04562,0x2644d123cb077f30db24f3576741f814cedeb,4409261080853,17223676097,0x1322689089ef29271183bf986c80ebad8315,67279984,0x101c8990a56f815f9b41f,67279998,68894709025,269119957,0xb73c72e52b30d302467ba2,0x260e5e2645889ed08c34cddf2,0x198c89916684cd0f7b4bf47a,1051249,0x809efc6351d09a26397,0x466135fd5dc93378ae8bef,0x2638330b6ef23511568ebf43ae42eb4af24cde61715,0x10114d4947366178b4,18803024417,68903698978,1582214200438,0x13d51c1be55a2057877b2bf,1076620296,1076620322,0xd460c14d1cf8e613,0x99539b26484de965f4,16822192]
def lit210 : Array Nat := #[0x20146a12fbc97d76,0x80362ae92fcbeea1f,0x5445706f93fe22a851105f740268,0x544ff8847cc91fa,0x1513fe417dcb441e00f,68903512200,68903512246,17639332385384,275614048841,0x202e0df08ab14852817de8,1076617378,0x98e0c6a14e9f1f6,0x1a16dd901b09f65,0x80a88ae508cdbb555b2500921a27417ac374,0x406a5115ca119b7792aad9280490d13a0bd67830d,0x80d4a22b94237d908b2f0f250228,0x101513fe3a416883d0ae58f,1076617352,0x4ca95521c90992374bd,0x20182ab983893b6a8163c92e48f50fe8ba87f,0x8057c106d0a1f,275614040936,4306469389,0x2035394222aac804c93afa0fb3cda3709f,1076617384,313411888081439,16822146,0x404f7ea0c9af35129dc984c8,0x1306129dc893d43e7c3,262846,1076372022,0x20144201a6aaaa53,73043356232135,0x6842203554877c3736ee18f09f,0x405463da2b9421101a22a90ef85a6edd,0x8572caa354be8ccb,0x8142111521a6aab7507d64c7c27d52eccf,0x40a1088a90d3555ba83eb263e13eaa36d,0x805044069a8909f,70655773009299,0x5408869a5a5726f,70541113511236,1102204898613,8831248370095,0x98345e41c27cfc34,0x66015080511861ebb6099,0x6601a8c18e2100d0511861,0x460583b6651f6d3f,0xcc0260c1108028822c3511fefa,0x2a228c110d457263f4,0x40540885d182dd333bf1d75,0x3300983044201aba3058d104586a2,0x26383102349092c8e97b5b26f,0x151c201603195e151c0d86347,0x2026383108028901092988ecaf523467d30,0x5420409e9426aa7,0x20263831082e8c144808494c47657a91a33aa8f0,0x98e0c4201a2349092f522aa35b4cd,42022619721151,0x330098e0c4201aba30511a81a48494c47657a,0x80604420d5a84e8aa7,0x100a088056a76d6e5b4,275551224644,0xa8311045e23af256961]
def lit211 : Array Nat := #[0x118220f675b12a5fc495b769176b4,4305487885,0x8051087cb02e64461,0x66013060884041161a8817a,1443681562185,0x27044350c78ae41,0x330098e0c70442132208b0d431e205,0x330098e0c70442132208b0d40c31e2,0x20263831087ca17c46a0863909282988ecaa53fa,0x203518e0c11087ca17d816235030c7419d212505,0x170221baf3a22bb92feb7b,1076371972,16818312,0x331831db15ed867ee1cf15565cafe78e2ab,0x460b6e930d873c57225,275551164598,0xcd52eae2f039f2bf1541,0x3db00ab4fc172,0x663d3061045853ae453f34506fdb0130ea455a7e93b05,0x335460cbab122614eb914cff7e68873d06fda4c349,0x2314c47fbd15d1c118741,275551167073,0x5736a373c2e1f98149,0xd4314c5020e8873c97c,275551167041,9080458751474,0x5b9e308c0d3fa0782c8b55ea7c54b880d06fdadeb,0x98324ec8a7a2203d26ae00b,0x261488226322bba298c4267c3,0x4028a4441a812772bf1569fd03fa,0x40302116dbb64b2e7b3,0x805087fbd935,0x40302116dbb6637c,0x201415c5cf101d484e81adeb,0x4c0a442e4c784e8d83ad,275551167049,0xcc70452235802aa9f2,68887791804,1076371746,0x100c0845a24bcc1c4a6f27b3,0x98e0520884bddb90beba957ad,17635275125297,68887793458,0x98148c212c45771cdd2aebad83ad,0x8050427873731,0x98148835243be17975,1076371772,0x131c90441212580254683fa619b7a9d7,0x263960d20882424ad21004a8f4bcbd30,0x40302104676d5a43a24b8ae8ba87f,0x2014109d0ae877b,17635275081076,275551173141,1076371770,0x100c0989db5690b9b492fa2c9d7,35270549153483,0x4c70291841251d79159975,0x20193b6ad5cda497247ccac77b,4305486869,0x98e0523082f37360f0,0x101b9e114cedab4d23b740ac77b,0x5c0a053a678700788fdba727f,16818308,0x11ab7c60893ae6cb]
def lit212 : Array Nat := #[0x38117bcaf473e36e3a3af1591,0x2a97e9a968b522edeb,0x551e64e9cf67e25b0cf5d,67505825,2492923331940,0x80a8f334674ea5b3d98aaf4d64b5287e2bfb,263694,0x2fb17424ef92b7,30386495208653,0x80c0812fbc3467c,0x3745d0812fbc3464f4254485a,0x40604085434659485a,0x1018102150d196521,276526334485,0x6e888bde8409d7c,0xdd1117ae088859b755e99e84a13d421,0x1d3221c1109ecab7b,0x376823a84a843bd9007fab62da,1080180994,0x585af78a45e889b333398bfc,0x1615b0c520d7a11366bc321,0xe1a10e0952ebe292f,0x161588704e97864f657e,0x161c34c521c117867be2b280f8c778,0x1c3420b862077046410653765ad5,0x6ec3420b86207704641064753765a,0x3a10e08c823cb29a6cfe1d5,16877828,0x37373c8ea4e515f3e,0x189b9e4749470d09817c04a8bcbf7,0xc4dcf23ae5154a38684c0b89e0253545a,4320724348,4320724314,67511317,0x7022f4d5d4cce7c70bc,276526307873,276526302042,4320723469,0x3908853af2d4921dacbd830244f,1080180890,16877826,0x70d08bd3575333a6cfc,0x1c3420d7a75317a4bfe,0x1c34c521c30f52aec931d438,1106105293345,0x3868439d324c7504da1cd,0xe1a10e5022c931d93bfad0d49284b,4320723802,67511309,0x1c3420b86ba60cbc62f3d43e,0x38698a438ba62f0de3d5940778,67511329,0x5d4cce5be25e3,0x1d1cea4591d4dcd,0x38684382320c8ec0a4b5eb2bb284b,0x1d0870464191d81496bd7095d9,0x1c3421c11906474b60525af595,0x38698a438917119066a56474b706041525a,0x1d0804fb82323d02926cf95d5,0x3a1009f7046478760524d9e8cb95,263716,0xdd111d24ec213e,0x374485f2c5889226f,1080041788]
def lit213 : Array Nat := #[0x6e8951fa2ef4d22ab21162c49dcd,0x80c4e84ccfda,16875652,8613871891965389,1080045338,16875708,0x2dcf21ce92761729ebc94321,16875674,67502625,263682,33755967,637223404325661,0x4cbe9a4c3a143fb7bc0263b7,4120,0x100a4847932d95dcd179362bcf,33589323,0xa284e37bf84ea1,91700620249491821,0x100a10e9d4e9872c85e,0x8050875447f99,0x8050874ed447f,0x8062909528b28eb6e60,0x100a484a945a5946837216d,0x806225ca25272ac3b9,0x1a3ffc248dd4275099e2d619,0x4029210eab669a52921,0x201421d76d4a527b39f79e2d6,0x4008a4843b55e,17601466011349,281623456181662,0x4029211440cf0188ee6a,4400366502838,68755726606,0x4029210d6a4ff997c862,0x10022843532fd91d739,72095604824254302,0x4029211756daa99,4400366505386,8818174116947,563246912490151,68755726622,1074308228,0x584c7e3246ed86f9fd896ada5,0x3f48bed4fccadd4,0x4008a30e79f76416,0x4008a30e7aad90,0x80114654a2db14dfc6a5,0x4c727946c6e612eac3a1e1,0x8011463d56cdb14dfc6,72095606556695394,281623458867894,0x10015e748dc87cab0e252fc79ce56,799500609,0x100228c39e7d243be9d0,4400366544810,0x51477e63918453697d8c25c6,68755727262,0x201464173101bea,0x40318324f86fa83739,0x80633393633773e1bed8d8729,0x100a998b26c66ee7c37d,0x100a3264aef12baf6,70545427550306,0x10323206d64fa9bec6a]
def lit214 : Array Nat := #[0x2019c30479f2504e7c339,0x2014670c0dac9f621c79f6,1074308238,0x2c2114e18f04a61ad085c1ef50cbffa40fad39,0x8011490db07bd4,0x200452c36d158731d7,35202933271703,68755726774,68755726740,0x1002f8c78a63af558aa3,0xd08451c7b26,1074308230,1074308254,0x111312531f7a9fba6ee6,0x100a48c5da101f1a21e654,0x402924209db22,0x103e30d6064fa55ea,16786066,1074307334,571574398937834,563946364880912,16786052,1074307470,16786054,0x20386239f25c0c81e,0x100c4c364b8297cc8176a,0x80e188e7cc364b8297cc810,262282,0x888451a71e0fc2b9dab32f6,0x422046f7b8dc8291469cd15ce889a525,0x110643238366f0ae6b7b,0x4008419050e696,281616815571866,0x1008106a865b1e6f7,281616816081556,0x40204791bb40417e,0x8022aa0715ced59970b31ff36,0x8040832161cb12b32e6,0x4010643b68b525dd91,0x4008418ea097a,72093904811562533,281616815670166,0x80238a0128295798fccfe8,0x40204190b01425066,0x1008106402507768,4400262744846,0x2c2408332a161a894e6,5862118354403006,0x2004cb107ed737425186c232585,68754105388,68754105488,0x100810691416a14154,0x2008e2830b31f05094dfccfe8,0x1008106416a1663e0b6281c266,4297131629,275016426062,4297131573,16785670,68795057166,68854875408,0x80240a1fac7de57f4a2,0x2bc301623b32e68efe78378fde8,0x80408f304f5d88ed4342ba75fe,70507384280301]
def lit215 : Array Nat := #[17626846070078,275419469844,0xa29024082eadc,0x8161caa3e3105cefe6,0x2058744dda86aa3e3105a5fd32f3bf,0x2010230fcdeeaa72f,0x8105881c76b6a1aacefd6,68854876944,0x10081203f58fbe805,0x1451206bdd9900d020f1fb988cc66d47,275419469864,0x402047981886397,0x80240976e5a20ad47,262276,1074291996,0x85729900d13e7e9a13b50b09fc169,34655905527,0x4cb947101b589403b5d27eb,0x81728ab1a02b350a857,0x2005728e2ab1b92ddc140564039ccf9f8,0x8015ca38aac6e4b772cb8280ac80739,0x400ae51c556372015900ec3fc199a85,0x120c19405010db54d893b5e0ccd0dbf8,4400299993498,0x232f2c04362587f8302d83,68754687398,1074291990,0x130650957d7a3fb5a44be9,0x11120c19405255f5c71f47f6b66,16785812,4448079918345,275018786357,0x40086a2601053e7a6b51f8,0x100ca9b1698e2dcbc,68754696626,1074292134,0x80632c41c7274b05f837a96f2,0x2019bacb107094ddd2c47fc,0x200433858b5de824b72,1074292124,68754697400,0x28a11063d644dae47a5308f,1074292146,0x21312d6d7427f94a3b2ee2,0x584220c1a8010d056a3adad25e7ef24fd698df8,0xb3ec2625d086e9cb6b49796adde2,16785814,0x145213a603414c429b4f7c19da5e3f795,0x5148306b32012bfcdc50b1729,68754763304,0x9060d66537058729,1074293176,0x514c7ac4198e4b4168,0x132a588761ece62d5dd129,16785830,379076583929,275019343913,1074294312,0x229308830641e17ee83329,16785848,0x28a7eb1f79e884dc68,262278,16789398,0x80600b4bc7ef0679a3c0bc746fff29]
def lit216 : Array Nat := #[77059858555747241,9148705699,0x132c09755bf988d25646013aebb41f,0x6c2bface53b729,0x22149206ca6a0fe4,0x263aa480829a583,0x2214e2301b29a823e5a9,74944520143197,0x2458b15fd67229,0x2214e2701b29b7a823a9,292752162881,0x4429c460134b1eac35e5d5347,1143563136,0x4ceac09786d9411a75ccce2b7,0x133ab02562bf8c58fbd41,17868174,0x99d04b0927bb5989699b4ef446,0x44753d5a4ace8a680583,0x133a097141966c43bda9,0xf4bd3329a4a2bd79e053,17868160,2287125175,279190,0x7a09ed2cb97ddc,74889705238623,0x891082ed5a8f3c719,0x22151082e4456d5a8e8b3c7,4573986865,4573994816,0x871ece07fe2a8a9bb61,71468669,0x66092f38cb220f,71468609,279182,279174,71467057,71475008,1116797,4362,146927691970,0x3f2d42f6aaccb6ee0de92b,73423941276,1147249024,17925766,18330835010,279450,1114645,0x88704018f126f,292999400568,4578115633,17883264,71533149,279426,0x3142b4b33e65b66b7f,4578550293,1156172958,1172107120242,0x260c02aacb9a24f,300059472655417,1172107315060,17883164,71532565,1172373518105,75563680002519]
def lit217 : Array Nat := #[0x221d739251003d0a726f,4578095665,17883186,163915827,71532593,71532669,0x221c00e8e0ce2b3,4578088798,71532637,279424,71545449,279474,279440,1117789,4366,278578,2353040805717,17825926,4798503932250210,71303781,278530,2282022864,1156173080,278556,278544,292077005791,278552,278534,35654839,4352,4354,17633,68,16870721,72239714899677869,1102774955285,138206227367,0x806043a35d0a92b,0x403021d1ae9dc9e,0x4c09c2c5b28e8c72617,0x8061410e8cba3b9e,0x4030e40a09b46,72489704732069145,0x4030a09a61488b9e,0x80614146a29ca4617,8616258471,17644682117741,7178033889216025,0x100c8128291192b9a,0x4030a0864aeb1e,0x20185049595a8adef8515,0x403204a0a4464ae,17644809921606,0x80620134d4319,0x4030a09a614ae41,0x4031028269852b9e,0x40310282d9a39614ae,68924539522,0x557e573018ae4619,163574492818,1076945930,0xd1fcb626274386d28a41399a28ce5cb19a,0x25b131029b30e1b4ae6e648689bf972ec15,68924539014]
def lit218 : Array Nat := #[1076945922,16827280,0xb3ec0626342274a,0x201870435cca47b,17644667383397,32274423185,0x980310ccb9a0e7,1076945030,16827266,262926,68922441866,1076913154,16826768,4307653976,16826754,262918,16827416,72223569041705434,16826512,137868953447,4308146181,0x96e861b3d24390d17c8,16826526,0x68ffb162f4f8848,16826520,0x341752da61f8594e0b0b0cf,262914,262928,0xb3ee2b9a0fb2dc8,4108,35312894550618,0x8077b671c4928d429db,0x103c22a9947a24946a1,0x801784302ea293a651e,0x80179832a4302ea88394960d8,0x10102a82162591a21cb639b6ce47e7cf506,4534528288791972,0x9e2ca20fdea06b412f,0x10023c5954116b01fbcc5ea06aa3da,16786492,0x111e0891250b5e2519a,0x4469525275e2518aa1,0x111e0891250b5e1acb121,0x40e16226a9251e891acb1,0x1010e16a522649478946,281629739771166,0x101c422598212e519a,0x80b46a485718aad,0x101c58892e6b3a4a729afc679,0x407108966084b946,1074333192,0x8884e211359e25e78f19,17692292510868,0xa2a090f5a9559e5359e25eaf73c7a4abb75a1,0x2021c243d6a561bb681749e,0x80e31b145cb2d67be144fbd946ce3,16786456,0x40c9d551e6a913b71df,0x180f7a415bd7037,0x80464eaa802f35477e4,0x8082d024464cb1cf54,563259417644343,68757253130,0x80b407b23fc26]
def lit219 : Array Nat := #[0x20407aa2d21a0ac73dd35,1074332166,0x202c3b197488dbe913b69af,0x4452d94f88706c,0x101681223653e2a43dad,0x181223605f8a90f5e4b26883,0x101c41681223653e2a6,0x11181221405e979a1a,0x4042c52f1d94f83706c,0x6d4881056c5f4b41d7,0x40416812f123653e0d,1074332180,565197303381030,0x405994ea5b6bb919b815f26ad31ee8,0x202cca752db5dc8cdc014a3c7fc987cd5a,0x103859aee4600a5162cc3e6b633de8,275029035573,1074332170,16786440,262288,0x1002218f306550a612b,281621413520828,0x40d08614196e1278968,0x2235283249b3c9794ae4b397fd,281621413520798,4400334586262,1088749,8643989104,1074300476,16785944,0x1020d5a10b6c839893f307,275020842521,1074300166,68755212604,8800667063423,1074300198,16785940,0x15a0d55185fd476795,17688873488806,0x1034220c060d0535,0x109c8304a24d98c1a84bfd,0x10346c52192ef8b24c3eaf5,0x81024306a5dd0978aa324c3ea,4297197281,0x100881218352ee84bc551aa4,16785926,0xb0ed62205185fd476795,0x4058883055da6,67143733,72552606433184420,0x20684418b40480c49da,550043037051,67143925,262280,0x1115d1b5bbe27930e39afc253cf02137,1074423100,0x88e8b35197512907d0457fd,71276947969098,1074423080,16787860,262310,0x84d325db273efa254b604ebab075c05d4a6a6375,1074351908,1109804051031]
def lit220 : Array Nat := #[4305722613,4305722609,16819228,0x1e128cf0e610d4395442,268849653,0x784a33c390dd5163b9bdd2,262800,1101483076199,134458287,275578394978,1102313615717,134785983,4305912421,0x100e4a10e3bda10e9ee6205,0x80576847ab41,275578400354,551157786369,16819970,8818525405172,4305920517,16820002,0xdc72eadaf620c4ad6fb9,262812,4423234510384,0x8056692f08bdaaa741,0x38b9a3bc31ec74ed33e7e5,282198837576005,4305494557,70549759299944,0x100a1cfa2baaebc6,4305494597,0x371cc35ab33ab0510e7ca68,0x402845dd9dd41,1893636659782,0x9d3ab0516c94f2af5cd36d47,16818338,68887343509,0x3724b6cc3565609c7446,0x2014170bf76ebc77cfff1cf1d,0x80505a292b5fb921dbaf1df315d,9029260591759133,1076374020,336155843825573,67273365,0x6e4961599dd119,17221967133,67273309,67273245,84357008087622,0x261c100b4baa94daefb39a94f42f98a4af845,262786,16820392,262818,1051229,8611898831,262824,1051165,0x261cbcf016bbb4ba98a4adee3650bf9a94f45,4106,4297145440,813034954824134,275016876616,4297137250,72095201192731548]
def lit221 : Array Nat := #[0x400a82341919250e,0x100201908d16ee80c96c807f5,0x8012f2e348426daa7ae96d6549,0x400a09b6e9c6d9cfe412b,0x10028109b65571b6f5a,0x8013c8ca094db201dc91,0x9ecdb217c757d3067,0x8014caf2e348426daa7ae96549,0x400a660194a6daa555c,0x429084949b6e944ae6dbd248b,0x4f76554d7e42038189,0x27a14cc843ca4a4db2aa8880da,0x2005400c0c9339192,68755154318,0xb0110b742adbb164da65,0x2004200c0b6c66f31a,0x40084018065aa4c,68754245638,0x2c0441cc75d94c,1074285088,0x80151331f7b8890e465e46,758066547975,282614440762330,0x31ab54c0de05e0fb,0x102801b888d394024c,0x200545c4629c8cbcaddd009992,0x2111a20b026c172,1074285064,378139627916,0x80c3bb32432573,17188486992,0x400a801b8346fd,1074285062,0x58083490ec7335db7bfa,0x2c054389a5db66b17610da07973cc,135768315,0x801376c354d525e34,0x801b66a92b7be3bfc31cf0,16785704,1100065695586,68754227596,0x2033fe46498d34e7e09949,0x200443ab24d01a66a0d2f5c,4400263227040,68754112922,1074283014,759403119180,16785672,0xb075684acf1dba239b4dd9a5da,0x1602383566d35d929b4fa,16785676,4297131773,275016424009,1074282906,16785670,566303268743419,0x201cb1761ad982565a,16785682,67142721,0x80712eaf07c704db51f954a70275d,0x8086363f93bf0,262276,0x5832bb63c658efec5b49,0xb0152b12e4f1b1ed8718c]
def lit222 : Array Nat := #[0xb0152a13c74efc47c8,1074413978,0x2004329226bf2f3965c8,16787718,35293327561498,0xb0152964fa20de6b77,1074414344,16787724,3019149187482,282386151801874,8801600275639,1074414096,4658940742540238,0x1356c7aa6de4afeda3,16787720,9036648094163996,0x403552cbd3964155445affd6ff1e7,0x814aa59225e7390,262308,9307033283318913,4098,67818256,0xb0c7757bad3a90fb965a,0xb5ec43a79f72eac95ade6cf,262412,68791412528,1074857628,16794650,262416,16794778,262418,262406,262448,33592255,4100,4114,4108,262542,4102,4324192455,4110,528583,64,337,0x241d055e61930a225b0382b97,0x120e8347aaf1736736427f0e9a0792324280311,0x4421250c3a0a17aaf30c911852d818cba97d00eb97,0x2424a18750bd5465e3cf237,0x221092861d06942f54fbe598742242a5f,0x110849430e834a17aa7df2cc3a1121,0x2224a1870ab509f35,0x4420648c28e7aa7d3fb9ee057f,9967027139778309,0x4420649430e157aa7db30,0x120630e7aaf2c21509f47b311,0x120630a39ea9f7c39b085426d1782fc23fa,0x465347aa95c12d05,0x90320a1c2af5442a13e195c111,0x110819250c3855ea9f6c,0x90a1871e2d3c7247,0x1194d1ea814b599709f95,0x908232861c2af547258b0521,0x88420a4a1870a9e2da35,299619171517198]
def lit223 : Array Nat := #[0x2ce3b119250cb27ce7a5a7b7697583619,0x892588c92865ad90af787a225832d154079edda60,0x8840ca02f90342c0f,0x22101206580a9df,0x4420652d417c3d8579a112c196e87b3,0x4492c4649432d6c15857844b065ab7f4079ede0,0x1108b119250cb5b0145485e11,0x1108b119250cb5b0145485e,5255849879,724749707159,5662295151,6077181910,184991565,1454157,185181919,184995661,185181911,185181927,5920973783,4835960151,598002,179298930,179561074,206457559,180220665,239796217,5783831711,26666525143,780786,1847945,265179919,55985319,21846,705611,1311574,166381999,6052039087,1321814,289686,6085571030,3246021,5544543224,42156502,0x2cf3e10f3a6994d99f217,2622405,5920842703,5920908239,155866616,155873238,19951380335,22563596167,22496487295,624666511,175099006,175230078,593918,526078,1326641,594430,5637129311,1838206,175361150,1032779,240110055]
def lit224 : Array Nat := #[175496789,1646165,5593438,179030519,1398694,5662302,5660317,181127719,5664606,272306,84249,3252105,163899087825,36046351,6119127504,6123321808,594152,36046335,35748336,1129072,36046327,36046343,223618975,198452343,191484005,1743184,5268933,2634629,1058420,1085550,34820078,83092595,6055796,264959450,143238911,2256721,143664951,143664959,4489661,143664943,8286298,1585262,30544,4577158055,6014264296,1186196,1119078,154265093,435238,2624285,557139,47741200,47773968,1724745434132,518416,436496,338192,21618,175238853,6780101,950669109,3157813,596212,50544622]
def lit225 : Array Nat := #[688251,227181839,6056215823,5198881,151731668,5729620,151732180,5722196,183193556,151732692,5665121575,0x1ad545b64d4639aeacd2e3a7,6081381663,6077187359,18266,6810,18041,842714,124281,27226,26970,716250,724968,725992,740271,32090,593626,5540346842,5540470746,740287,5565521384,2086042,267060698,173928552,2601741,2605837,2250509,2607885,2609933,6329656431,143238903,143238919,143238927,2665433,2667481,3877051,2382645,143009661,143849341,6081376238,2646865,21814568295,557067,4469201,143851473,2653065,271534,172621621,43545768,8259981,763858185,764382473,4587348511,0xfa9e885c386617]
def lit226 : Array Nat := #[2655113,30237,2630533,3250001,4358,17433,2642769,855135,2142127,1009499909,1009977093,31566085,899720391,66845,24767292767,5569830888,787944,855143,842728,3780535,19829819341,118149,25168,2636677,2335807,954423,42289655,659495,22547382069,395950,273070,55734766,1746548,591604,7235188,1748852,68214851,22547380021,2626333,5730132,29599130967,101181335,2172207,657879,17812481351,24492982025,0xaf2ecd56162e6bb,36185861845,0x33268c464b9aed0445878,0x9536f6213f10f61,0x4b96c21309fa487ee3217,0x13de94580766c2264957,0x1907fc8ad97c26c9e,5368647719,22890187898360,0x17911a56cf75e3a2eab59e82e7c3,90540301094119,0x57449e7b31d7b0f2826cf,37591138757223,0x14958ba68c45e5976ca66,0x3940d476b3883e4714dfb9207,4604947391,344125292666129,722043]
def lit227 : Array Nat := #[0x282f64b8e6f24b0ebc7,0x19ba397978222c97,143142551,1963093518943,4499913,0x676b56b178602a53,1205013259655,0x121b6694f9d00edeb,0x5801af647ab27f8,340922176,0x2c9f69591cb417,0x48cbe6b48666536a384e25dba910ba2bd93e4ad4f,302989385,1183552,0x163be4aa3c157037,3450365631717,0x8011460c431b7ce9729,0x8011843057359041ccfda5d464e,0x8011460c431b7ce97,0x4a30ee6ea9d3a07f87b711,0x4008a306218dbe58e,0x100228c188636f96,0x4008a306218dbe,0x9461dcc80ed2b6d3dbbaa74c2681fd20a14e2,281623356016182,0x8011460c430d7b,0x988014ec5a262df314a2,0x25183307ef416ef62d1316f98b4cd2,281623356016142,0x4366411ffc62019a67e621a22e50cfdd7e61e34bc,0x250c411fcfdfe3100cd33f310db111561b9433f7441b02d2,4400364937752,0x2004518310744d7b,0x200460c72d291eefc7515f9c590,0x801416349eefc1571691a5,0x182cf1c59726029eb,0x100282c3a2f1f080e2ae2d72b9301,0x801409188c572,0x4008a30620e4a25ba,0x100228c188392896,0x25716b0976ded457960fa,0x4008a30620e4a2,0x10021a025b0e5a4455ca5,0x81fa3338e025b0e5a32ee2e4ee7c01,0x400a0396948572,0x20043104b61cb48c65c5405c,0x100228620e4e48b56,0x12863b82d29e953edb6a030976519,0x8031c5ada203dd,0x8011433e9dc1694f422a9fa5,0x100228620e4e48b7a,281623356015506,281623356015522,0x100230620e4e8d212d716,0x845c3671c0257d8a669ab9b0d356807,0x42c19c701cbed03c75ee14b24c0c794d357101a99fc,281623356015546,4400364937742,0x95638b3c7f3,0x100a1889525b2489c5865e,70812680619063,0x100a1889525da4896,0x402a2e0fe6dbd76afbcb0648b69,0x40675cac9c39da1cf84fa17fc]
def lit228 : Array Nat := #[0x1004818f054c09936e5,0x1004818f054c09936,0x59f763a33772c18ffc6,0x2009031e0a9921cbd3b1d1e5,0x401202bc15d064c09,0x4f6166c5d5711a72ebdbd1,0x401202a2a8c85,0x40818f0ce8639568,0x160c6dd86752f194fcd3391,0x4012063c15d0cea4d8e,4432817867046,0x8094f80af0b4cea43ac46,0x129b4526653755e994a2bc386467cd6f7b29dc,0x1020329af4ca515f9a00b,0x204051698db2295c527627265375296e9a2bfe,68754114570,0x42053c1b3ec0683f427625b2ec6,68754114574,0x400ab405897097,0x20100a028351cefeda7c97909,6755749253642905,17601053335892,0x809465e688c0923b987d8,0x2004424a5b549b0c89e0e2cf1979806230641dd09,0x1002ad61d80a12d8,0x20a0311873bb6bd212cd797e,0x8444002374f64d1fa947d1,0x1220018b74d72659ec73,0x2111002808d6bd1abc453,0x400888016601306,0x4008449526c35b1979806231e4258,0x22101cd7e6c5d488be553ceda7,0x4022098d445f2b2474f391bcabecf3,4505869653983870,0x44203cd427bd0cecfb,0x5aee4079a20935a13ce867b539,70404213343497,0x400a0ad9804ce98,0x100420ae60313cf484bc04268b2efe5,0x801084410a1c3,0x84440a9316780e8f4f512acf739,275016458373,0x21400a22c3b93254dd,0x9104495ce32f274ba36a3a2b02d4d57929,68754114580,4400740975384,0x4405112b9c97b81c9aa12e2,1074283040,0x2108429fa0363095cce,0x80a59d2848dc6faa435c,0x486c6c786e09af,36357260617591,0x10042144101b044fafd28363e24a,0x1002114fd01b04506a3c48286e4c77e8,0x3158852ecc77f0b5,275016455301,15349507081,0x11142e1c31e83f578ac6261f,0x80109928738fac0b863ec01fa0fd09d2,0x2108a170ca728618e1d38e38edec,0x40084c9438a70f5e,0x8422872142572c3ba4edc63161,0x8425cc9755b509d82705f,0x80109724322145d52db184ef7e]
def lit229 : Array Nat := #[0x100211490e28f50a12baa5b6,0x40084c9490e29c3da12,0x4008450e29c3d428b3651,0x2a1c7b66c30fbd6,0x4008450e29c3d428b36,0x100213252438a70f68,0x40084c9490e29c19,0x42108c9438a01,0x8422982cb55481d28f0c7,0x80a62e030ea09af,0x40084c9438670d92,4400263283594,68754113806,0x1013a68292d6740c467121551,0x80244429332032570ee89affa8,0x802444293332a033895d207a11dd0656,0x22444293332a033895d207a11d03419,0x20099274e24999071712,0x402144140c4672c51,0x2004a6cd95419e79f3c7b561,0x40094926d91aca9a,0x21293388d506a99e8ad,0x84a4ce2339506a99e8,17601053138012,0x8014524ccad6740c46fbb45545a,0x12225d1cc62517513678e2d3572b7,0x10129e432a1da9173d7e6803,0x205cc8876a4bf3fdad,0x404a79115cc9332b59d03118a2fda90aa89b3c7169ab,0x400888ae55d64324ccad6740c46c121551,0x80108ba362190a4b2a0e385d4350ebd6,0x400842147149a,17601053138002,68754113802,119559954,0x40094b3d6d765a,0x1002518760b4089f3ecf5dd,0x40084c949815c,68754113810,1074283028,0x4c91c39a1d1965,0x4c63c55786da75046b9b,0x99e3d3adefd5,0x3e295e89dbd333b60e3af2b7,295564505359,0x44312bba63c3b455786dab68,0x9498dac1cd34cc6dbe91,0x4429312ba4e8876da531e1da2abc36cc97,0x110a4c4aee9b58f0ed155e1b67121,0x110c4aee98f0ed155e1b65cfc75e8,0x22149895d27443b6d298f0e1dd06555e1b6,0x110a4c4ae93a21db694c7870ee832aaf299c6,0x4c4bc38e5f657368,0x20085262459fba4e9c298f0ea9e,0x20085262459f15ba4e9c298f0e,0x14906947672e48fb5,0xcdbc8784619a51d999cb878e57f4c6e3af,0x1112ba6de833285dae11866aa5317a8fe8,68754113692,68756375960,0x20084242b81a8f1ce62,0x84424517794632e1a231ad37,37122296844573,0x223cc7b887bccaf4814c644bea8b]
def lit230 : Array Nat := #[0x8420abc0a3af63d9d8e3621ef32bd205319,0x21483af398d79e901,275016454709,0x442932ec1888e39a96522ed3e8db2d10f,0x22149895d2748ac1de7cf2c8e95a0ca99c6da56f3a7,0x221052625749d608ac44754f2ca45c6d96,4400263274934,68754113670,0x7e396d333e6b7bcca6ea9e7,0x8420ac981c5bf1cbea2bec4ccf9aba76f7ad3a7,0x210860ac981c5bf1cb4fa8afb195cd5d3b7bd6,1074283026,0xd886aaf2d61d9d2b0ccca1d31b66a,0xe5620a1aabcb587674ac3332874c671,0x1032b1841796b0ecc7374ac33074c6,281803754670224,1074283032,550052331472,0x6c35f5dd8905a,29046624674,74331684222485340,1145738123142,0x44b0d7d490fd3d1491da,1074283042,0x880a22f4686c91dc,137508226935,17301768,0x40120488fe50c1352e0facc7e4878547f33f49999fba20c3c710f,0x200902447f4140a1826a5c1f598bacdf2a17e151fccfd268,0x8902447f4140a1826a5c1f598bacdf2a17e151f8133f49,0x20090247bf23fa0c4814304d4b83eb31759be764c,0x8080c129af7521f9268,0x401135889028609726,0x10044d62240a1825c,0x10024d4065bb54f9213161,0xa68c1381dfc8524c27c335789,0x80126c480cb54e061381,71193076121,281617117520278,1100129800205,68754179082,1074284048,5593227676,0x29ac1cd471b08158c,9636610971033684,283756562310,16785688,0xa6d8b2be34f1ed334bbb60ce46,0x82c6816de10980a6ede56,0x842268288c6884d8f6f21a77b,0x217282a17fc50961a00f,0x111a66cf74f187dcf2f27f,262276,0x10022d5346a82f9b08e4ea,0x1008411b6414c8d1f39f69c51,0x10022d5346a6df417cea61,0x782988864e9cc7d2566a822dd4397ba6,72095020802742876,0x4008828641669,0x804208c82994e7cc5c51,0x40e0841190c93feb08afccc5c,4400330859542,0x13758e2cf4e1ebeb,68755169680]
def lit231 : Array Nat := #[0x3e4ea75dac6dbf,0x1e117c18ec57d58db47a453,0xf0bf3b9535b6eea,0x42e114b4678e59a3dfa8,0x3c228c735a2cb46cc3d9c8b9b,0x784518e6b4f965a36fa75d32a,0x3c229031d39f6b4f925968dbe9d74c,0x4008860679669,0x42e116219e3b15f5631c6996a,39707944884817,0x4008888678ec57d5964c71a,66119082886027,0x4008888678ec57d5964c,68755169686,20951800412,0x42e1148606383574c69,0xf0336970e84c9d,0x42e1148606383574c,0x85c1111cd130d5f9dca9ac85a,1074299526,0x8011692aca6531fc1d1a69a9c,0x212d94c90e0883f0,0x4008829641a69,0x80116a931fd1aaa6df2074d7d05e8,0x4008b56395263f3382ccb6aa72e,0x80116ac72a6531f99c1665b52f7a9c,291837227593840,4400330925082,68755170704,0x4008a2579a55675046c43,0x2004512bc934deaace9e772,0x100261e9bbaac0b9b,0x2004512f8bc6342ba1e90ed269,0x801144af342372e9d886453,0x1038299e64a63422a07b957e,0x801144af18d0e8cb8908a81f2,0x100261e3d81737377,0x40e0a679929c6342a3a32e08a81dd7e,0x801144be2f18d2e1c5477419712,321196,0x207052d840aedd221ef,0x81c145a4ab44bd840cefd7487e25fbba91,0x929cd2cc8bad13,0x81c145a4ab44bc961033bf5d9121f897f2,0x103828b495689785474652c204a677ebb229243f,0x40e0a67992ac718d0e8ce1f40aec888e0a81ee,4400330924826,68755170700,1074299542,4297118762,1100091048784,0x80106b5e2b2d436e59ecd70e94769,0x80112869cd24d436e5b28ea,68755170956,1074299546,0xf0c17de8574eb0f4c,0x3c14c169297de8575eb166a,16785930,4400217211974,8800665078247,68755219488,1074300304,0x8288de818c01ec77,0x207020fbd509803f4f5]
def lit232 : Array Nat := #[0x2040a01ad15fe55828ba84c6,0x2058806b5ecd5a09,0x4081203b5ecd5a3f7987d0bea17,284500838371617,0x40810900d353f7a84cf1ed3bf1,1111331399889,4341138280,0xd90286cd449caeb59c613b,67830285,16957590,0xc084835ee838a,8890670440652,138916725635,16957608,16957578,0x2040a4a13886988a71e7,0x408140d9fe028e07eb7f,8890662302118,138916598470,0x6c814126bdf8c7b7121,2170571851,0x302945b23b325bc4cefc6,264962,16958886,264982,67832353,0x81c12b05377d3997da2e773,17364639953,67830624,67830602,1059853,2223161092543,67838161,264992,264970,0xf0ca76c9a63ceff38f,4140,0x59c6bc3f188e549a6de80ba9c35,318260486782,0x8021460cb0cf8c42a3ef21,0x40197625181cbf4ea617,0x54e9d55582e437,0x12c19d5085c0c6433,0xb38c65d1909518aba7599f90ddc,0xb38c65d190950b06c55d3a885dc,0x20045008cba336a653098942c190c1a8e5ea,9302808019437020,0x1000674e5a413f5280341,4508034852406370,0xd03c4800576d5d59f611ba206eda383,0x1013b685b092598d649e203,0x24b31a9ffe49fda57f,0x802276c050b709709c09487a352c19eed4,0x20089db80067673e85b5db584b84e04b410c05ea,0x401022a00d1121,0x340f120019cfaeda92d07018ea,70438044568849,0x854a328dac02f6a98dc,0x40102280441e60d3aba336b08f84b994c24562,275148611597,0x404a2506d9d4146c0f,0x4008a81288821,0x80430600c2917d3fe067,0x202c419f42917d3fe1ef]
def lit233 : Array Nat := #[0x202c64c84ace6a01c04d862220b,0x2024b1060c77c12b2a39a62aa7018511,0x3d2704aca8a01cc2e45b,0x10122958860c1be095940380c2a7fc86645f,0x1e93825654500f8a45b,0x80914ac43060df04acadfd4cea39a62aa70185,0x52a863944b0620f,0x100248a5621832a1be09595bfa99d4734c508eaa701,0x10040922958860ca86f9f58427a,0x200491cad40d7afa835280311699d,0x10040b248e563d32a18ebd7d41a92c3a00d8270ef0111,0x8073d283736d4961c4be028ff91,0x200816491cac7b81950c75ebea0dcda0b52c1301,0x1004c963da927e72082d4961e1df2b430cf59,0x40102c923958f4ca863af5f505b416a58270c711,0x40102c9288e4a561560ca86,0x4aa5487c483750860ca2a531a50e6,0x1002a54a241ba85c32d1d7910790dfa,0x401022928855832a,0x4a8943d218c13e3cea4fe6,0x20049ab4a2393d20cc1386,72128556731291148,0xd2a80c7b94c65c773a,0x12a96250f702187a6,0x1012896518e9d46736,0x801338d28965187ba7519c,0x74c8a5421878ee8699553afaf6,0x4010229289421878ee86,0x2008114944cb350861e3ba,0x2126acf5e051a66f5c,0x3a082af1cc372cb1338779,0x802650163d61578e051a65876,0x10040b288e4a56153814699bd7d61a0b8e5cfa8b0e57f79,0x10040b281288e4a561561e38146,0x4028cbea02971ea45736,0x4028cbea25fde056d127971d15c,68787152930,0x92ccf10a126d81e457,0x125f57885fbfc0a7,0x801144bea42f200c815,0x10022a025f521788,275148611617,0xa4324a0dc406943,0x7467dfa9842862bf7,0x40102486611fe610db52cadfc24c5454cf9adeb5be,0x74c91fea36adfd7d7137,0x40102c921a8fec23fcc23a317d51cdf96,0x802049db48667dced1fd847fbf5cc492057a,0x802049db4895830815,0x10207567dbf5d248549b4802fa,0x20081276e048958308,0x4012067dbf5d2515ea93690100587bfa,68787152908,0xe992f5cc4b2dc4127fa3d79,0xe82648ffc923fbd73133c765b8864d927fa,0x3a0992f5cc4b2ddaa7a624cf79,0xe826504e874f248fef5cc4cf1d9675f7214e34805f93d,0x3a099404a7072c3a6f0e6ee57b77214e348,1074799264,498904276001,0xaaaecaa8657,375503614281711,0x5055031f8bb09795c199fb2fd4,0xe8126ad01931c606]
def lit234 : Array Nat := #[0x20a40edaf2af6ea,0x8050290e0ed094321d879ee65bdab20f94afebdb,72237966050843174,0x212f0d021c48b475a7ee5b549,0x8452f0d0308711522d1d3be,0x4009070b4768695549,0x108a487b83a72aaece86a2cfa86bb,0x108a487a05c3711474e955565f973d767435167d4,4400366101256,486630433,31895538872333,0x4011061c197a6afd850191,4487909257561,0x80220dc31a861c197a52676a,0x802048370c6a187065e949,4402377794310,0x1010d93114ec0e8fbe566,0x801208a5a3b4083da5c99,0x10022903114e8a5a3b47e883e55a5c,68787153036,0x76521b681ba8aa4b7,8167461818327462,0x20af4cb824f91fd,0xecac90cc384b7536,0x3a049ab436561978661c,0x2020f0c77d82fde449,0xe882c34ce12173f6,68787153030,70658216560486,0x80520e171d176,564359716899091,0x4408a4375e1dc9d8cce6bb,168637295,0x88114bc34375e1d4573276,370307427516309,68787153052,1074799266,17189315893,0xe821480c1d3f1eba6,0x401193ef3e12dee62678f718a55f0,16793738,96797494,22146560102455,0x80d4d42753856,281641014152200,0x10046a8ba6ef82c7d15f037,0x203464c1e7a13af4df7847dec2785,0x100468c998659beafdd63e8afe1fd,4402378336560,0x80d514279bbd17d906a9b65b8fbcca7297,68787161508,387196961,0x101a99454d914271ff9ded14ecbb,1074799398,689176162359,0x2d56b2ce8fea8b,0x84d38d69947cb2cd2e54d,0x400591f9908e5641d28edea,0x2138884fe48b990782b1f,0x8013571ac8fd6,0x4264fbcf871033732ecd647f377,281640538098696,0x3a04d5699422fcb2cd24d,0x4011a33e6e907c28fbc02f377]
def lit235 : Array Nat := #[0x100468c914b7563f75520f85fd,0x80234648c896eac7d15f71f5ea,584433414685181,0x84147167a4fd3866b2472d6bda9a26f719,0x84725bb825acf74f3978daaf19f,0x84824feb6838c3e96eac7d387832472d6bdb3df46c4bc7377,68787161392,0x5c503126464a573959536a,0x3a04e281892213919295ce5654d,1074799396,0x4009a30e21370,0x4009a30e5084d,0x84d2065071f3d53640cdccbb,16793740,0x4011adb2418e6cf,0x80d4d232ecc48,8853221800854,1074801060,0x169c50ad4a65084d,0x16aa7c98819bbd4baedef,16793766,49780277872232,4532706236135542,17705883734896,276654433357,0xb4c9f79adb9977c3b18c73c8,0x2035c3b165e48e333c7,0x100268ebb877768e7965e4df24719,68787301430,1074801584,16793764,0x746993ef35a92846c631cf4d,262402,17007270,0x782d29aa6aadeba1,0x74e1356deba0bf91374c7b6ee0,0x81c64aadeba0bf8cfb,2176929583,0x1203a2e42342330cd1cb16db7,0xf696d094c6e046a8d2347d0b685331,0x401321158a6370235469130edefb1,1100627592548,0xf6901d17211a11909ec2db7,0x3db42531a4213f15a3e85331,0x1138203e422531a97f2109ec38adefb1,17197306133,275150889990,0xf072578d19d051316e32ff0,0x40e0aa339dbd471aae1e7,0x10382bc68ce8173cedea392cf,67176977,0x3c6477901e91aa8205b9236c5aae1e7,0x20707790108284f4ffadf078da2e58f,0x402d18f9f22d14f,0x10383bc8081b5506458a7e8d42d878d0a6d17,0x81c6477901036aa0c8def58a7e8db1,0xe82351d2aed33,73045765911513378,0x81c647796301036aa0c8deff96,1074833444,0xf0762b6dd4672e9ff,0x78c8ef12ff7b8adeb6dbfca21e7,0x782d386c56dbfca29ff,0x207191d7505fc154bf8d8adeb]
def lit236 : Array Nat := #[0x9c944a268dc75f9bca01fd5aae9ffa9,0x4a4957e6f2807f96f7f0c19cc36bef,0x42394d595d1288dc7617e7ebf2def754299cd67dd,17734665285,0x42394ed95d1288dc7617e7eadef75dd,69276036,0x139a0fb27d9f6dc7,0x1822b9796554f8e5ec,0x85ca4b0451a7216d53ee97,0x4239a0ff44acaf822b98d79dd39bd6eacb3,9320356017826999,0x108e5a1f41fa0bf44acaf822b98d7967dee9cdeb,0x4a4a382dcbcb2c28e7ec,0x42e52928e4a0b731af2e1c85b6585,1082438,70939328590,0x9cb1ccc3ed87dd0d,277106766,4329793,8867510990,138554859,0x2802cddc426faf85,1082446,0x4e426664fc115c9286aa3ee,4329949,16913,49533501377791,0x16905aaf140dcb86a67,0x1086417561c211f7c444b,0x2026ad05aafab66914bbf85a5085,0x10864151735784b50f501,0x803aa9f977884cfaf067,0x108018c417521d22,1586591491528,74421803102716014,0x849ab41756356c45309960ca,9071178583855,9363452892881995,4644443435205949,38590051765064,4651141418751918,580585429059544,0x21003189e154288,0x2100033af50a411663fe68b29ad8,0x80a2005369b08705689511de1,18142357168773,0x849ab898707ded244b,0x421bd5458735784b5001,18142357168701,0x212442e9bcce56957,0x4200630488048,0xcabd4a524831950ec9087bc756ff2bf,0x84318f529483195090d487bc770,0x4200631401a5290b163421a9,0xb7de54c51ea529059632a17dd9d087870,0x4200631401a5290b15963421,0x420063045006950b159634,0x108018c11401a542c5658,0x2029c205b1382a36108eacd2d07,18142357168641,9302007050655598,0xb43d75576f090f44aff4,0x4201a1e608a10667298,4535589292168]
def lit237 : Array Nat := #[0xb7bc67d59d28,0x1086314790632a17dd0870,0x84318a3c7cf418ca85f74,4535589292184,0x420143e796aaee63f62d823aa2437a1,70868582690,8917673416,4535589291288,70868582676,0x984e11fa2b13,1107321604,75183642952,0x4ecf31fb1944be834ad6fe657,4429286561,0x171053b3d8ca25f41a0f207,17301900,70868550164,1107321096,1107321108,0x4201356c34b83a43b9cfc19e2,17301892,70868567320,1107321364,17301896,1107322136,17301908,0x21740a831aaeb678d0709,270342,0xcc0ac736565dc73c821decd07ca,0x5bee04c0ac736565dc73d8b612a1038bd9,17302792,0xb7dc0983593f8b02dd28816ecb63ca,2214759723,17302794,0x10a69bb90ce84e84381ed,270356,4224,0x109c5153663f37f4a9a00d546c93,34654055,270724,4230,17113,66,273,11703,11719,10403,10747,11027,11243,11411,11531,11619,11167,11335,11539,0x88940e64aaaeec3294f,0x8982dffe780e5999d2598090ee64994c8,68957522196,2569202120,0x9c609234aca,0x4ebd4ef873e3bede7,9606877892432745,0x275ea79c39f1df31]
def lit238 : Array Nat := #[891175078494497,167908773163,326723950344,0x27487ae411c25b60,0x100e1243d7071fd30472826b40c710f,0xccb05cbe94981e4b94afde,0x4490f50e949faec0f2581a,0x892289eb8874994d27ebcade0,68957522186,0x11157e7eb41b5f726cf1bc6acb69,0x11157e7eb710b9b4c26fb93f253fcad,0x1124953f5b885cdb8a8fb,0xc9e2e2173f9db60,0x22492a7eb710b9b7429,0x449254fd6e2039fba02efe76d,0xdedc44b95b8ffcb06aa7ad,55044245316691,0xc8b7f3d42e80bcadda,1899833704365,16802564,73597256,0x100e6539d9d84a41658,262540,0x27170d3bf24bdc8,1323845898,290436,0x1e994f8ae6d4174c3a6ed28e6cf,16804104,0x7a653e2c65e643dee278d30ff378ca,262564,68822279448,32754502337,16802314,16802324,0x2722dc9bfa8dfe9e3,2150697443,0x10545708fa3498e9e719,262536,1075356952,0x803289a3b199,16802452,0x7a59876816b0a362331238b,70474560001182,275291248274,0x4158f12e5bf7c02eb73780a6b7f15,275291248286,4301425754,0x2074cd1ed661e77f,67209881,0x202d2ef109b5125db,16802458,0x23459db0ee205aa2b33a253f9e,16802474,262538,0x1653c65ee31ed4df960e372,0x594f8a40761db9776a6fe41e8078de515,231091871,268867849,1050265,1218230263049,4102,26265,0x2b2551aece1555,0x207ca55499cc47666e3]
def lit239 : Array Nat := #[0x80b1095526731,0x94a5830c43ec0d,0x198a58869212a1555,0x6621212a15c1da03b0,0x8040e6d212a933e68ae0d15fc9d38ced0121ce,83680124961571696,0x2014b10d2425491715,0xa5b1c6676c5e192dd7,0xcc510529083cf3b8,0x565d1a5b1c6bbc18271df55,0x1588105b492e895245ca3ed439e3ec71aef0,0x8052c4346095245ce,0xcc510d253c75e7b1df8,0x128869228fec1a6bbc18271df55,0x9447cb465491728fb50e78fb069aef0,0x2014b10d182547cf,0x4029621a304a8e,282185934881066,0x33a5072c81cd94a4248d48ceca539bb8eaa9ce61,0xce941cb2073652908c9f2c3c8a6d4f833b294e6ef629ac74e,4409155232516,428393733,1076453914,4527943054563150,0x1453523e1d9e0c2909c350db369a315,0x2460c3425c268f4,0x5148fd103782abc03c7,0xcc6a43df7eb0d06241bc19ff6,2655493631711,0x331a90f7dfac341891bfc378,1076453900,0x4028d48fa8e8e,0xce9a91f497f81509,0xcc51a91f5125fe366d15,0x331058ffda040de0aae3c7,0x6692ff1b4f1ec3d09,0x198a3523efda3a0de36,5221894143471327,16819592,5788342869,11577338799,0x101643c5c4d1ab0ca4b78,0x4029033c7b472816a3d83eb,0xce9890e7d26819259c4a94d770,0x404e9a68cc49d9d276253,0x402963274e709e24a74ded14da0658e79351ec,0x80818224a8f40339378f3660e213b5,0x4029631a384f1c5368369e4d47,0x10103123844951e80672cdb5,0x2014b18d1c278e29b41b4f2,602610574370079,0x202062472488bded136be50322dd7b5,0x101640c4a74e709e2488bded1a2036bb50f372,0x1bd4d579a0cf421baf3dbc79ab2715,0xcc52452708e37a9b22af3529a0cf4,0x66296412299d39c278e35ba37a9a3aaf37d,0x4029229392541db5,0x331891c2339e081ed0078e3f0a9e49,0x80818934708ce7a3291b5,0x67563127041cfd0c9f529c4aea4a4ff019,0x13fb9a5d8fed47133897c0a6017,0xac85122c735459a5d79f9a257,0x80b24e1c251ca6293f,0x103c5a3848396b656a]
def lit240 : Array Nat := #[0x100451a0907bf5ce5,0x2028d20f7ed42323f,0x20209ff58fe9bb99,0x13d10a52e502d553aad58327ee,0x4450240b557ce5,0x110ad262d7581718999,0x54b61212321aaac2b89277cb2759,0x12b498ed66ae2b270d21,0x9e88166ca1ee,0x80308a3411695cd6,0x100489a93f40162177154ff6a630d99,0xe4a9527160fe005b956538f,0x100610868240c958dcb8,0x4018421a09032e8d,0x80210a4172818c9fbda555810159e5,0x100428851a09032e69,0x4018421a09032e,0x80214428d04818e46f0573,0x100610868240c8de26,0x4018421a09032378,72164282772753549,0x4010a21469032455f00566681e5,0x802144a63922a2ce7c35c206953a71276795,0x4010a21469031c91a4e5666,0xc04bd322a6da6e6cf,0x4010a21468240c72478,281891729581068,0x27a214a5c84816aa9da6e,0x160610a534b90902de2348af05f487925e6,0x5818429481356ac3d09764240b788d,0x11b409090d555c918549c964e,0x462b4b90902d90d557072264606152677259,0x8d925684a12076b90d5d5c7072649c834e,0x160610a83425b90902d69757226466,0x5818428881356ac3d09764240b78,4404558274704,5927299947,0x40288810157ad78916424b2e573,0x4018a83a454c575dac89d36981356659d9e6,0x4028868551ffc6ac8b2573,0x60254057c7ad6401e5,0x4018a83a454c575dac8d26accb3b3a74e6,0x3012a02af5ac86cf,0x4018421a33859,0x2014a34af7575f1444d52a573,4404558275384,68821223052,0x22110296c95e55ee5a24ffb80959,0x110ad3c4b7e6975c0366,0x4428881357a129fade7c55ee8872dfb8,1075331610,6230592649128587,0x2c085456748424f3f5c21f8,0xb1159d212a2e4,0x2c4567485228421f04c,4402511432450,9149524903,0xf89913f21c1,4796665669292245,0xae4cc3bd94a84ce,0x588857d43eedd705,0x802442a6209bfa52d2b,0x802151582a7eb310,723819]
def lit241 : Array Nat := #[0x2c6c16cd6a5d00b75e3bf1cf,0x2c64ecc211cecbd23f4ba0121,0xb19246d27cb08472f48fc252,0x2824c953eac33aa280308e4c7ab4a98b069df21,68788789388,0x27a23efa859aab34f1c736a6b0171653ce5ce,0x16042125f5767ea166a2aa9ea992,0x501125f55a66b9b025076e260aeb3719,0x223efab09a855141db8982b98ad4d67d321,0x581125f55a727ab09ae4166cc5172ce,1074824834,0xa104953f3822be191df0119,0xa104953f3822be195b1df01,0xa0c39608a9feccad4d19,0x819243493254fcb0c05f0454c,0x88426aea3896b52,0xf8cd13f2171,0xa026892faad335f155cd813e1876e66f1c4fca19,16794138,0x588e3845291848745,0x1604b2875465bded87,0xb02116055296abca8b19,5136749005977377,0x91fec4dfa462d3709,1074823314,0xb0114a8ecda6187e57e80f45,0xb0114a8eccb0176d3045e19,0x580945b5e31450521,6214948358260145,0x2008114a8eccb936bc62a1f45,16794114,6132991343964942,0x9ec71fc52293090e61f45,89267125427285291,0x31c7b128efc0de7,16794130,1074823956,0x10054ca9d88a6a2529ada48745,0x1405765179b6d7c19,16794124,3728110339849,262408,16794754,262418,0x162c2908e4c78619,275148637765,97515691840290,1074799366,0xb05212898f36ed347114521,4299197509,16793740,262402,16794402,2149683183,262412,4100,17601199912161,17670350643694,0x2c043289691cff16,68754687156,1074291986,0x400942b4f886872,0x160252d88f0fc4212e384d1d6,0x100250ad387e1909a1]
def lit242 : Array Nat := #[0x47724ef885372,0x160252d88f0fc421283347e16,0x400942b43be19dd,0x100250a6b87e19a1,0x4009429a3be19,333417558,0x11d2af615c029bfdfa,0x8010ca6874aacde1435c71c025d72,17601200033441,0x52ef8b2ae268e9d04b364839d0971,0x4050efaa9571350729ddd,0x4050efaa957322819a6e13e583,0x4050efaa950d7135072,0x20298cc368333307dd,0x1531986dc997f3bfde13e00b,68754687630,340584359169,0x13d0b022ba0947ee,72095065397123606,0x8022f501a20b900a661f4f3a0bf2,0x81011108bc65fdd2e1d01be198cef620b,0xa9560bdff106e,0x8010d108bdc61420b89e701,70404749828573,2163393991,72095064035951190,563268132767175,0x90a5582f7fca2e,0x81011108bc65f0d2e1d0663713ce20b,275018554017,0x9ea950e5d6d1e2e,68754638486,0x100621ea072ebdff2e,0x28b03d0a729af312e60128259f,0x200434422f50e279f04101,0x16918b378a217d1,68754638512,0x204044422f501a663713ce20b,0x40191fe59b4101,0x47465090f0a62e166e0ae217d1,1074291226,68754637754,0x53bf8ae194d6b122b885ccce7fb,0x810268ecc57264ca70575ac48ae667,68754639382,0x1ed8acc56a1994c72e65f31,0x23a3295b8b0571cbd4d6b,1074291240,16785800,16785850,10640060398,563238461872610,0x202aed42e84bd5a0a7175fdebd3,0x80a17a0a2f1ad62702ae803fc75,68754695088,68754695074,1074292110,16785814,8800596760546,0x20769cd8a17a0a3815fde393,1074291632,1074291618,16785806,0x2d300da3618de994e2]
def lit243 : Array Nat := #[0x8eb8f5ed2aecc1dfee213,262278,0x4742d17d934f9612384d6e7a,0x53473b4186d675,387223757948334,0x4fd6abb1cb9ffd2,6195582770867687,0x1002619dc846657990954ac0b,1074325654,0xa6edfcf431fd2,16786338,6081923851694,1512471632897,550077679615,0x2c05d361cb865ff05,0x2c04732f493a9fed6,340916940590,4297308677,0x52ee732f41ae04c09da,0x11d09e6b5a86025c7,0x8ef6a4f21b504d8027247f1119,0x11d0bb7a49e437209b137e0a301,0x11dedd9e436a09b128e7247f1119,16786362,1074324910,0xace257bb212b,24199550822162,0x2004bab14de39997be53199c8491e22c0b,0x8ec0abb5d5ac4a999d97be53199c91e837,0x2004bab38502ccbd3,0x2004bab140b37848f,4297299461,16786326,54718418,0x80fabb4176fcaae,0x23a1b53861bd94af679e12b,14266378855,0xd061b4825ec7f3175,16786322,521460932404335,0x50799d39854d19,550053654991,0x23a141b2ebcc8e53140a837,0x30544b4a61398398ce3f0,67145221,0xa8f6ed5299db559e22dd7,0x11d8365d0da9007314837,0x30176ea25a530998ce3f0,0x920e04e87b714d,262286,1074341282,0x2c05a26292c5c36505,0xb012cca0a701,0x141a6e9a3053972fa,16786582,5028693709684514,4297374213,0x4047ff9d453ee,16786618,67146245,262290,16788386,67153006,0x557687b1ff95634a48b]
def lit244 : Array Nat := #[263710,2160234959,263700,4120,4301762882,551140321193,4301755397,16803732,18327516773,16803766,262558,0xb1de34ad9a999,35650986846922,262548,137645625807,0x9e8c5086028cabbd4cf3b7,0x4018a310422199,0x27a31414067f79,70474559144481,301331386434,0x28a0c72e7a53e0,275291255329,4244861,4301425729,16802444,0x32a368c89590eac150,9861795387335008,4301432837,26915514184,0x6546d19128422597de74650,16802472,262538,44563524303233,67211616,1050145,148094969,4102,4106,138785626052,0x406131a4888250,0x80f051018e27f3b7,1081655842,0x80f6e90cffc2144,0x80c2633ffe4e56,16884488,43687294651273,263820,69157849266,4533240265807810,16884240,50650861382347,1080592514,895251937252,16884258,16884226,0xae4de39099b79d0647fb6931f9656,0x201cd1f832241a1eda494c7e59d94,0x30b034dc963bea2b,263816,4122,67248681,1075847970,0x4b86536261b531f0b3712a,17628582455629]
def lit245 : Array Nat := #[4303402113,16810124,262658,262668,0x301d97cb2126344afea,4104,2156020676,2148667479,262288,262276,8690833265,262284,4098,4257137,1052809,4112,4100,64,74,10507,8707,10515,9671,377,449,9591,70,12479,317,12899,461,473,9339,10275,293,9403,327958,41980415,5124,5620008823,271368,45285682813321,4240,345553180456017,9703342080219249,4626912929,1356288840826,65223406,73556837972,0x13a49f3ace16cc517,20465942,26331544,20464164,0xb4e00d29dbc458,0x9cb1dffad1c800787da52d51,430268645,1309765294,88607542973365729,0x2206a8da1efb5c94d,0x421035b528f1ad37ad,0x2708bb7a84ffda1a92,0x2708bacafbd5286a,1108542906,30091618925]
def lit246 : Array Nat := #[388187654994,0x6cc1619b9c9ac6a,70946743854,17318422,0x80b03f8a8b52,0x2758438028accb49d1f5d456a,0x6ce10c62aaa9415cba620b,313727135116415,0x112cd80476978111555498,0x44f36e04455352,2283163711433,0x2759722a4e82bd2457ad,0x42b1c99274119f7f4889ee58,17318458,270600,4228,0x21baa3bf78a538f,0x86ea941c77e6cba22fc52,1084796,21107597725,1084760,1084758,16949,1086133,4242,66,297,357,8779,102,481,5294,82,110,493,305,92,12367,10659,12787,76,313,1]
def litRead (i : Nat) := ((if i < 7872 then (if i < 3904 then (if i < 1920 then (if i < 960 then (if i < 448 then (if i < 192 then (if i < 64 then lit0 else (if i < 128 then lit1 else lit2)) else (if i < 320 then (if i < 256 then lit3 else lit4) else (if i < 384 then lit5 else lit6))) else (if i < 704 then (if i < 576 then (if i < 512 then lit7 else lit8) else (if i < 640 then lit9 else lit10)) else (if i < 832 then (if i < 768 then lit11 else lit12) else (if i < 896 then lit13 else lit14)))) else (if i < 1408 then (if i < 1152 then (if i < 1024 then lit15 else (if i < 1088 then lit16 else lit17)) else (if i < 1280 then (if i < 1216 then lit18 else lit19) else (if i < 1344 then lit20 else lit21))) else (if i < 1664 then (if i < 1536 then (if i < 1472 then lit22 else lit23) else (if i < 1600 then lit24 else lit25)) else (if i < 1792 then (if i < 1728 then lit26 else lit27) else (if i < 1856 then lit28 else lit29))))) else (if i < 2880 then (if i < 2368 then (if i < 2112 then (if i < 1984 then lit30 else (if i < 2048 then lit31 else lit32)) else (if i < 2240 then (if i < 2176 then lit33 else lit34) else (if i < 2304 then lit35 else lit36))) else (if i < 2624 then (if i < 2496 then (if i < 2432 then lit37 else lit38) else (if i < 2560 then lit39 else lit40)) else (if i < 2752 then (if i < 2688 then lit41 else lit42) else (if i < 2816 then lit43 else lit44)))) else (if i < 3392 then (if i < 3136 then (if i < 3008 then (if i < 2944 then lit45 else lit46) else (if i < 3072 then lit47 else lit48)) else (if i < 3264 then (if i < 3200 then lit49 else lit50) else (if i < 3328 then lit51 else lit52))) else (if i < 3648 then (if i < 3520 then (if i < 3456 then lit53 else lit54) else (if i < 3584 then lit55 else lit56)) else (if i < 3776 then (if i < 3712 then lit57 else lit58) else (if i < 3840 then lit59 else lit60)))))) else (if i < 5888 then (if i < 4864 then (if i < 4352 then (if i < 4096 then (if i < 3968 then lit61 else (if i < 4032 then lit62 else lit63)) else (if i < 4224 then (if i < 4160 then lit64 else lit65) else (if i < 4288 then lit66 else lit67))) else (if i < 4608 then (if i < 4480 then (if i < 4416 then lit68 else lit69) else (if i < 4544 then lit70 else lit71)) else (if i < 4736 then (if i < 4672 then lit72 else lit73) else (if i < 4800 then lit74 else lit75)))) else (if i < 5376 then (if i < 5120 then (if i < 4992 then (if i < 4928 then lit76 else lit77) else (if i < 5056 then lit78 else lit79)) else (if i < 5248 then (if i < 5184 then lit80 else lit81) else (if i < 5312 then lit82 else lit83))) else (if i < 5632 then (if i < 5504 then (if i < 5440 then lit84 else lit85) else (if i < 5568 then lit86 else lit87)) else (if i < 5760 then (if i < 5696 then lit88 else lit89) else (if i < 5824 then lit90 else lit91))))) else (if i < 6848 then (if i < 6336 then (if i < 6080 then (if i < 5952 then lit92 else (if i < 6016 then lit93 else lit94)) else (if i < 6208 then (if i < 6144 then lit95 else lit96) else (if i < 6272 then lit97 else lit98))) else (if i < 6592 then (if i < 6464 then (if i < 6400 then lit99 else lit100) else (if i < 6528 then lit101 else lit102)) else (if i < 6720 then (if i < 6656 then lit103 else lit104) else (if i < 6784 then lit105 else lit106)))) else (if i < 7360 then (if i < 7104 then (if i < 6976 then (if i < 6912 then lit107 else lit108) else (if i < 7040 then lit109 else lit110)) else (if i < 7232 then (if i < 7168 then lit111 else lit112) else (if i < 7296 then lit113 else lit114))) else (if i < 7616 then (if i < 7488 then (if i < 7424 then lit115 else lit116) else (if i < 7552 then lit117 else lit118)) else (if i < 7744 then (if i < 7680 then lit119 else lit120) else (if i < 7808 then lit121 else lit122))))))) else (if i < 11840 then (if i < 9856 then (if i < 8832 then (if i < 8320 then (if i < 8064 then (if i < 7936 then lit123 else (if i < 8000 then lit124 else lit125)) else (if i < 8192 then (if i < 8128 then lit126 else lit127) else (if i < 8256 then lit128 else lit129))) else (if i < 8576 then (if i < 8448 then (if i < 8384 then lit130 else lit131) else (if i < 8512 then lit132 else lit133)) else (if i < 8704 then (if i < 8640 then lit134 else lit135) else (if i < 8768 then lit136 else lit137)))) else (if i < 9344 then (if i < 9088 then (if i < 8960 then (if i < 8896 then lit138 else lit139) else (if i < 9024 then lit140 else lit141)) else (if i < 9216 then (if i < 9152 then lit142 else lit143) else (if i < 9280 then lit144 else lit145))) else (if i < 9600 then (if i < 9472 then (if i < 9408 then lit146 else lit147) else (if i < 9536 then lit148 else lit149)) else (if i < 9728 then (if i < 9664 then lit150 else lit151) else (if i < 9792 then lit152 else lit153))))) else (if i < 10816 then (if i < 10304 then (if i < 10048 then (if i < 9920 then lit154 else (if i < 9984 then lit155 else lit156)) else (if i < 10176 then (if i < 10112 then lit157 else lit158) else (if i < 10240 then lit159 else lit160))) else (if i < 10560 then (if i < 10432 then (if i < 10368 then lit161 else lit162) else (if i < 10496 then lit163 else lit164)) else (if i < 10688 then (if i < 10624 then lit165 else lit166) else (if i < 10752 then lit167 else lit168)))) else (if i < 11328 then (if i < 11072 then (if i < 10944 then (if i < 10880 then lit169 else lit170) else (if i < 11008 then lit171 else lit172)) else (if i < 11200 then (if i < 11136 then lit173 else lit174) else (if i < 11264 then lit175 else lit176))) else (if i < 11584 then (if i < 11456 then (if i < 11392 then lit177 else lit178) else (if i < 11520 then lit179 else lit180)) else (if i < 11712 then (if i < 11648 then lit181 else lit182) else (if i < 11776 then lit183 else lit184)))))) else (if i < 13824 then (if i < 12800 then (if i < 12288 then (if i < 12032 then (if i < 11904 then lit185 else (if i < 11968 then lit186 else lit187)) else (if i < 12160 then (if i < 12096 then lit188 else lit189) else (if i < 12224 then lit190 else lit191))) else (if i < 12544 then (if i < 12416 then (if i < 12352 then lit192 else lit193) else (if i < 12480 then lit194 else lit195)) else (if i < 12672 then (if i < 12608 then lit196 else lit197) else (if i < 12736 then lit198 else lit199)))) else (if i < 13312 then (if i < 13056 then (if i < 12928 then (if i < 12864 then lit200 else lit201) else (if i < 12992 then lit202 else lit203)) else (if i < 13184 then (if i < 13120 then lit204 else lit205) else (if i < 13248 then lit206 else lit207))) else (if i < 13568 then (if i < 13440 then (if i < 13376 then lit208 else lit209) else (if i < 13504 then lit210 else lit211)) else (if i < 13696 then (if i < 13632 then lit212 else lit213) else (if i < 13760 then lit214 else lit215))))) else (if i < 14784 then (if i < 14272 then (if i < 14016 then (if i < 13888 then lit216 else (if i < 13952 then lit217 else lit218)) else (if i < 14144 then (if i < 14080 then lit219 else lit220) else (if i < 14208 then lit221 else lit222))) else (if i < 14528 then (if i < 14400 then (if i < 14336 then lit223 else lit224) else (if i < 14464 then lit225 else lit226)) else (if i < 14656 then (if i < 14592 then lit227 else lit228) else (if i < 14720 then lit229 else lit230)))) else (if i < 15296 then (if i < 15040 then (if i < 14912 then (if i < 14848 then lit231 else lit232) else (if i < 14976 then lit233 else lit234)) else (if i < 15168 then (if i < 15104 then lit235 else lit236) else (if i < 15232 then lit237 else lit238))) else (if i < 15552 then (if i < 15424 then (if i < 15360 then lit239 else lit240) else (if i < 15488 then lit241 else lit242)) else (if i < 15680 then (if i < 15616 then lit243 else lit244) else (if i < 15744 then lit245 else lit246))))))))).getD (i % 64) 0
def litA : Array Nat := #[0x20024030040041e03b83903c0600a8030e40140007c0320380387a0e81cc0b8750d80043c86e0e01bc3886d,0x140270420d01362584708d118228400eb1d4398550851042ac458831023904b89210e24c538e51c0388718e1,0x2885009f92c24e4889091f232454870fa1d639c9711e2044007d8ed25a4507e91226040c8990f2023f07c0f9,0x32c634c39952ce660bf17c2e25a4ba1852ec594be9602b8610b91612ba5e0b215e2e6588af95a2ee58cad979,0x32a628c3986394708de9b234466cc69883c4790de1bb33a770ed9b332e778e71993c6760d79983b2758ef9dd,0x4848ad0c2053f89351fa30432845022023e27ad1021f42680d009fe3ec7c925a173fa7cd20a0c4107fcf523d,0x50ca113a2684c0a894da9a52c9b93624e54ca914ca944d695140a7e4f294d4827549ea4d3c26d4d29d93ba85,0x57cd95a233d666c9d8fb1a606c09792f15d0b5d6ab596b0d5d96b0e5fabd5a52f45e6b91b535f678d799db3a,0x6a2a40eb1721cc2084006e0a40a80d3776d4a90ae0e40e0061beb760700a0030e202c3800202602800836000,0xd8c69522683d8758c31601f82604b0865205d8b115c2e02c8420742e4578720921281c8410701003887006e,0x4187f8fd1f23e0488800ea1d0c697e1de2c44b8901123f8770ed1d62c03f8731d821c478af15c1f83e8ad0f8,0x5e8a913424e4947c0ed1a2310dc1b23585287b8bb3766d4d79791fe32cbc0f61865207f0ee1723b0758f5184,0x6e4d119e32c64cc90718e1694bc90431c61cb914a358544a41b03786c8ce98d3706f4d79be36a6ec1bc36801,0x4d2774bc8ad14e25c4287b6eececd7a4d1d65dcad8ab0e603c4d88b0f21d47187112620c4080702a01400803,0x67a44c1f83103ededb0a933be5ddb2a3d0969dd368f9696934adb576bedddbe9dd6769a42383904e05c14819,0x6faddd349e32be5048a8ed676935499df23e404739dd3fa44c758e50ea1e4878f91c61ccad8e11021c43786d,0x5b29dd369776cab5d269852e626c45af36e28f4ec8ab10ea4d25b5f4d2775ab897676215beb7714e29449883,0x6fad95afa953f677ced95b6eed5d79a4d67684cbb95f3d6774c29731d68f4ec9015263f47d90d1ca38c7c8e1,0x526d2d9cb1d3d6774ed96349e8f5bdb656c2bccbbad92265ccaf90f6769a5b8b573b2575bba4b6fad7cb895b,0x6968fd09b795b2a55278018ab14db6af37d6d85aca416f6ce5499d94d2775b2b5767692e2bb5f6eedc51eb7d,0x1021cc37851056026309dd08e01dfbb8b70e06d4986d0531641c81902efbc138057e205401c5b00330663cc3,0x1d23845a8a512e21c383955261d669c6573224c41bf912a21439bff1021c631bfb8ceff66ac690de1b667cd1,0x25a434738b30e70155190f1fa29c49b9b6aea4c718758de3e4438fb1ca25e038e11062066dc738133766bcd5,0x1d6bed79aa552e40474b2563a4847fba774ad5c8f90f1ce3f47d8e51c64347c8e19bf02e07c798eb1de06ce1,0x52aa4cca9852b65048a9011cec7cb995f7524b48f9131f63848790d1fb054aec7f81e3e674c7982f20672ce3,0x63ebcccc98b3125e60ebb5766ec5afb5763a61cbb9752c66567596130a5ccaf9712ba56e41c1983721676cef,0x5e6b64ff9f13ba654bcc8d6faddd4999930adc5ab9fb35eedcf69db8465dcf59d991f3ee12c279f324679cf1,0x44287d0b9ef3da77e17bc36fadddb2a153f676682c956e27ad099ff3bb40d1fa3d9370c67dc299270ae7fcfd,0x6eadcdb0b5b6b2ccd5da6b48a8fd1ec3b872d953ab774869a527b716fa92e82ca74832961ac9f93b0ce83d09,0xf32b5b8a3f39c7087586d1f72cdaf1f20eb45db12c74d890e57c45886e3d2506e002dc1af8e06eeb6a8cb7d,0x6be9b4fba4514ec78bb95b58edf5bbb3a4881b4ec8fb6e27da8cc2b486575253704d8cee0ba4b1c0739c7ada,0x16424988ae048cde1a12a44848a1051a423c3e1bb24847c9f9221842b4d69ac3245b87a97d2c45bc971512da,0x12e24c398075e22140c9951f620d878e50e27ec71a7530a43d9ca4b1f229d77aeb3d6bb574ae508e5cc529d9,0x5d64b452cdd63ebc53a9eb2baba559a999aaabcb9cc16dec74adcdb6dac3cfd90f99eb954a9d96725c486a4b,0x1f41db8b1c3d677c3a86ca3200270add3b61e4fdb762e6ce8ad95a6fa929628e36e092dbbc2b1c2cedc7ada,0x92ad7800087004df162b703b346453b5f58e91615c1748656cf906c6ec385bea4b67438036b77494cedc7ada,0x63a1bcb825e906df162a431d67743631c49456838a453b2d91af06d496384000e36fa56dbb3776be0059dada,0x52a93dbe9dd1c6c94a04dd35cb69be15b1c21bc363550da9a12586e1c0d2d62a4a5e4ced6db71986d7dbb801,0xd8d657424f3fe389b2b4a64c6b99cb240dd30cbb91335f1cd342696f8ddc71a956fadc4f524a1c0bc99d801,0x1d61c2818e2546d65789ec2babc1bece12c21b5b89ea4d8c997986e6bc1b19c9eb5b6cec71a681c0df1bb801,0x49e1bda5b262be3f54a86c1c4bc5b886d4d85dc7026d1c658470b5e6f8bcd781ea6fa1b93433b5b6d65bb801,0x1c63f5368f94d2c99a595a6e27a927b39100d6089ce14d82057837d4d07acadadb6bcdf070b590dccedbb801,0x49e57a818f81029b48995a1c6009a526c1f2d793437c5e2bc0a2b7152a7759c86e0ded616d8e16eecedbe801,0x9ba3a51f8f9a0738579af16e09a0ec8e50e2df4eeb393b0001a5b265e0385be33b0d8005363595b61bdaf377,0x5e644e398e96c876037b2752877072a954d29a1933653d6df1362da5b6dd870a6d2b6cec360716b2df5bb800,0xd940cecc776a2ca0b0b0321f20cf51eb1c6929bea4f1c0ba8870716963855206f0da56d363646becec00376,0x9b6dd604b2854ab91429766faa2c8906f6bc1b1369d83d47ad344ad6be9a4700e199ed6d9d86d6c8d2c00376,0x1f6bc870a942ec9a4c2970676c9668b7652b40cb0b7d6f89a20cb711483817235f6bc5ddbb86f0da001a59ea,0x6b05854a0ff0e2ce0af90c1f6cedb8b7c30a39471b3d5d0ce536a692ee5d94ab77694001acb7d0da1bd721ea,0x1f2614bbb3a1ca1e47015b5b61b26ab383badc5529765b484c37b5f99e7adbe359676ddc7086d6fab9000269,0x4d047c389762c6575af4d13b2775b824a2b6391a5b252ee38037b7c676b91b88e13d6ddd34b596beb6c0006d,0x2ace5932e449e38d799dd1c05cc7106f6e01c592b3b2b65ddbba4a5e0dc5a5adb1c2df5341eb6b2d780006d,0x4d25747cb5f1c33b536a4a1f0cecf58e36eedf1789776bcce4ee871496dc56d0e04d0d617237d0da1bcad800,0x3085d8ee8e323cce56db58686d148a86f4d693db8a775d038676ae43d6d11ac9df2b6df03606d4ecdf536800,0x31a3e436a3f6e0d2d7e26832edf1bccff674d7c7c2da308385beadb1c69a4eeb4a64cb9536b776e20003606f,0xe2ba1099d96e2c0839cc169658e63c431c0ce8c234a9c23e4bb06d3ba56cee2696fa384363774dab6daf86f,0x6bed15932953f478c898e33ba3f40b9db9869dcb12690e2dc4ec9eb2bc1e6709df4ec56dbe2db1c21b536b77,0x22a90cb1b7d64cb7c701132c21b4f50715c857d348e16bc44871b3a2ec9d83635f5ca9dd6d95b6e2df136b77,0x6d292cf515a0da9b1a1adda0e9b4ae86c0e2b15722db1c4cfd9d9136bede4bbada0e038d9d3714d2df0adb77,0x4db3b5259af9e6a94401d80e3386479ed676b94c2aa42eed2d362693d67748786c6be9283806d674b6dbb95b,0x21abd4710800e340e70c836ca9b5818e39daba889b4b548d913633b52a43c36adb54a7b43624a0e07adaf95b,0x1cf40dba351672ca438b785b6a9241a6d3b2de5944ad52aced7835f6709a401b4a69644c7135b0da5dc3815b]
def litB : Array Nat := #[0x28a5048c9151d639c718e21342544989210820c350550a81402383f0760e01b02003a0680790e2023e87c8e014e208400760d6138268490740c41802904e0840b1131c21f83d84c0961281982b0480700a0121021841301b,0x3ac62cc51852e8590b115e2ba4888a1132244448790e2044007f8fb1f0358620b61662b04818930c5f4bc9762e4594b195f1aa350618c21822c04e89a1322604a8941125dcb99702b83a4738d110c56c768ec1d02b8568a5,0x49e9352523d4267fcfe9fa3e47bcf61eb3be774ec9d83ac6ccd79a6332650c615429850893120234458881082083bc770e92864e89a12322e430839051e23c0760e82664c8978ea28a504989242304447312521a4187f8fe,0x29a530a314227a4c94aa93520a1d42a774da9a53424f49c9352523d44285d09a0c4127f4fd1f23da7b0f59df3ba770ec9d6398688ce99b31c620c11802f4598a59443786c8d819c3285c0d718b314618ba96828a504d7999,0x5e0b916eaba548a8549a9050a9dd36a6c4d29a129a4e49a9290ba13424809009fe3d672ce41ba3706dcda9a834c67ccd194316624ff9fc3c0768e21bf37c6d0d81ab32c63cc61fb3d4794f09cf3986e4d89ae34e690cf19c,0x5d6b7962ab355ea9150a9952e9d93025f4bc95128a4846883d04ae95cab756d2ba5469712925049c8c90f21c4368690a20b5b2a954aa4a450859072003ee7d4f79ee3d8b6d23a4648890d11a224428550920d4147ecf81ed,0x638c217daf25dab5569ac657cac557a834e098d30a5e4ba95d9cb38664c998eb035eab3553aa1514a254427c4f695526b3b64ac097e2c7588af14c28e4e49c5352524a29419631a5e6bc15daa854aa5d4aa7a4b896d54a8b,0x6c6d85a7346684ce197b2c63cc4182afe5eebc1752e95beb6969abd576de1b8b606b4d1594b13616c1175ae65bcb71622bc566ac9b235067ece59332463ac718ab09610be966acc58eb19b834c696d0d9f3125f8b6d6cabf,0x3e0668ca18a2f45e0ba1662c84b08710c1f83a0550a41080b80e0086f8de1b4b6069ad2d8d2da574aa13423e3f47d8f61a63185d8b11201f42584a0780e81c81d37b6f2dc5b33656a0928c31702c05782837a6eadc1b435f,0x410808fb1dc35c628a013e258450821021d42d84534464cbf17a2de55c9d13626a4bc9412724447c8a90f214408800f81882f05d0b3120224438800fe1802d03c358670bc16d2ba560aa1252104187f8fd1f22c84307d076,0x328630991302083b1b535a664ca9843045fcb99632ba5509d13626a4bc9492824a410809001f63e87b8f11e02784908a1021c8d419e32c64cc09722de5b4ab95226849c7b0883646bcd61a5344674ce1942f45e4bc148212,0x3c46a0bc1666f0dd1ae32e610c117f2fc5ecb99702da5a4ac95829a5309d9352503e4780d318c6e4ca1812de58caf1542964d8978c51746f8cf19932c64cba1722ba55ca98ef1a4330591b035a6a0d31a5346688ce99c31a,0x4fc9812f2504408590a2124044247f8fd1e6395a632e650c51742dc588a994c22841c44c838f16b8cc9893025e8bc1732da548a592720c40040c7d8ed6d0d89a83104d0404758716e8db1b335a684ce18f2fc5f4971050f9,0x1b6354578a113a23c3eb656c6bbd74ae55aea3d44a7f4fa9cd37a172c650498b576aad45a7b43682bcd76a9350e9ed3ca714267f4f199725e48c8a887022de5b4b6169acfd9ea854da77cd997d1c234446b7d6f6d7da5a77,0x47e8850fa193fa7acf29b32fa58caf9452323f424b55682bd577aed5169e4208330420740db455d6a1d3da7142ed6579ae94d693d209d935e5e48a9016d2d8da8b436729d5379732821859fae509ade5a6a8542678c87b71,0x3325f4b496128a4948c9111fe3c47487b6f6d8da8af55deabd45a874f69c52da2142e6bccb9892f259498b696cad35a1b3f67ac9576aeb5d2b9559a854f29bd099ef3ca5dcae9232063edb0b5f6aed2d79a774da58c968fd,0x642c1577aeb566a8d4ba794de97529a3f42e76cba89d6d2d0d87b095f6bd576ae95cab7557a9950a9acffb59672cb58fa954ea7acd79792c6de5b1b5167ecf58e8d1102deda6b0348277c5689549e84cfd9952b6385b0b4b,0x5eea954ba6f4a6885019ef2ea40c76b796d2d3593b1f626b5d57a854b693d1fa173fa7b4ca9892cadedb1b5167ac7582afb5debb575ae95cab6550a994ee9b4f19af2f2dc5b0b4367ec9587961696c0d7aa693fe58cae8e7,0x5baaf55daaf4f29750b9e33c2d4597b21612bc552aa3532a1537a5b4a2da5a1b3f626bd526a3f3fe595a6b4561ec1559a954a690d099ed3be435b7b2764ac7d81adb4ea904bc9156dad8dacb3d4d67ecd79414ee9b5bcad7,0x622ba573abd566a8d50a993f67acad8810de1b4130160092edbfb756d2d4593b1f5b6b5d5da974ee9d536a530700a01381802e0540a00600a0080034567abf572a6b3fefa5b1b4365ac0d7aadd006dbd8eaf155e90cefbed,0x5669dd1ea17426824ff9f13de78cd79a32e6594ad92523e4548990f2063f47c8ed1d638c5b8a712e224438851061d438826000e3d57a6d4d297529a4f49a7f4ec98930a5e4af95d246404738e51260edc2a953be5dcb18e1,0x1122103d0770dca5d34a5d49e9351ea13416824ff9f13da77ccb98730a5d4b192324247c879011f63e4728aa14c2904c896114218400740e5005c9ad93fa7bcee9612223fc7e8e71c62cc4d0921041e03646b5caa8d50a95,0x2423fc748a9136254448850f21de38b4367ac9587b035eabcd75ae95cab7d6ead9542a6d4ca4f49a92d1ea134167fcfd9ef3be65cca9872e65848f8f81c42ac528991161c437ba1676c7d8eafb5aea5534a5d3fa7acc2975,0x2804f09812e2584909192223045c8b11520c414820f01de3b4740e0626ba53fa6d4c297d29a1541a804f99e12624948f1142244408710c2044007f0fc1f43e0760ea1cc389d1b43676b756dac557aa9d4ca5125a44c88903,0x6cac3d84b055e2bad72aa55429e537a6b4ba95528a4b4867fcfd9f13d6784ec9992ec5d4b91622b4494748e59ceeb5b0b5b67ec0d7eaf75aeafd51a9b49e7b4c39712c24c4909031c6ebdb8b5f6b2cf596b275eab7d6cac7,0x2e85c8b81682c8588af15a696d1581ae95beb3563ac557eaa553a9b5269dd36a614be94d25a3f47a7ecf69eb3c6784ef9db3766c8d71a5336660bd9679e2d0d9eb3b65abf57daf55bab6d5eaa5532a5cd796590ed6593b25,0x6b6d65a8b4b68aced9cb275febf57aadf5bab6d50a9752a9dd36a694be93d049fe3e07bcef9bd3766ccce99b2bf3d5deb6d69acfd9eb2563ac2582b035f6bdd78a754d694525a13424778ee1d83625ccb896377ed95b0b43,0x3bd0b5e3b736ded9da8b4b68ad0d9fb3d676ce597b1d5deb6d6caa34d69a127a4e4628ad11a0f3e676e4cbc96f6de5b6b636b6d5da6b2563ec2582afd5eebcd78aa5532a5d4aa5141a80de0b616bed6593b035eaa8549a4b,0x6c6d5da8b4d696d1da1b3f67ace597b2d64ec7d84b055febdd79af15b2b4d662c5588acd592af552a9d4a2855029e531a5549291deabcb6f6dbdb6b5d59aaf55e2b155ca9550a774da97dafb45652b1d29a519470f5e6b79,0x674ccd792d74887b4b390d1d33a655c49882dd9b2b646c0cf599327606b7d271732ba21e0bb796e6d6d9cb2d638c097a2dd4a456c738e204f3765bb7c6f6dd5acaea5d0b6d4d000906bcd789f63b21c28fc4d6c6ced722d9,0x6cad8d99ae85c8b4d2922b3da790ee97125a43c718810eb3ce76c856c8c715d23f45276cc690d1f038a4ec436c4d79611df0df11579aea58a7cc00b3f5aa3e46886e04f3a5bb1131c220c3c8172ce3ac438002e6054f9483,0x180200235f696cb593b1961ebcd792ef5d6b9d732cd58caf15aab3562abd542a654aa6d4ca9752aa5142a704de9b929250496710650506dac9989af15dab894b2724da9b135a694d09792713c070d718fb1d5d2b955da75,0x48684cf89bb316594af941262454869030c21341d82703a06c0ab766327b4ef9af3325e4ba9712ba4447e8d115a05c02b6f532205b6b2163eacd0f9872b64b4738950ea1bc01aaf52a38436839002c7589abb3b621c1491f,0x12a214418750e61c41c81998efedbeb7b6d2d8db0b51632c4584b055eeb9d27a1f3fe77cc29210a330e03b7769acfd81afb5eabbd58a9b48684cf699523e11db2b4b5e6bb534a3f1fa2cda1b21576a5ced95f9a2d7d9db13,0x4929151f9bb30e5c48f90d1de07e79cf1982de5b7b4b626c4576ae9594aed4ca7543e57068d17936c858f2f15d6a5d34a5e9f33a64eb1f4d87dce715f04f42681b3f63a7ccf69851cb415afb3d3b26548989731a29e76881,0x2023e00f817a37425752a33ec5c8b38e50e003d4c18d1ce1c64ec9990ac71892e44d09788990f1c409e6e9df574654418759031fd8715f2b42340ab716963ac4b88193673c558013b65ccb08d10f25dc4595d1c67dcf995c,0x2be3bc424d19870cdbc36158e84c73cdd8fede53b1992f25d5741f232a59c41d1967a938c61632021d50911101f32c710a710276013a684a25c445c9d21e3952e8706caa8d3c95d3f63818f15c1f25cc3c9db3be3e072115,0x91f1ce10b59672c7563ac64fe914fd1f12f25cc878eb658b10f61871f63b1af33d5f49d93a18d2be5708f90c0e0001932df5465c95226c1c47f4f91ea1fb3b5780f96ecd92839f36ca8a4bbb244e2585091eb22657674aa5,0x21910d7e2a93125e4ad8fd5f4a10ee9d80672f5b8345412304402973285c24d976224d2c75a744a23e5811fa902d61a1a6d486664cb9618e2ded3b96325eb7c4ab515e8a652586d0c24c4381eb3face16daa541ad7992afb,0x1f13c639b51698ba56fac75329a8ff1af33243c860951272b5b631d2fb20e829710e546592af55d09dd061972263e51f99812e9392534d2e620276b5854a7b4a2afb5e4d94734852b69b534a436705dc37b27528d0da5a95,0x4126ccb9cdb98f2b60ab5167abc96fa2b23e398388039dad95a1af55d282cb816325e448868fc0e4d35929fa2323a97d9ff2ec5807c870670d814a1ec6b0d2842d0349cb92709fd3da3ac4037064e44c863392ba9a4f595b,0x2e0580af8839f3235b02ec532778cb9016c8b7d51a753b8650bb15d10b305b9a94496834361ff3d83ed92af158e928ec0e50e21c1721125e49dca2b70694c9cc2af32b800e6ea953fa579b2aa5670464fd1ed3ba00a81a12,0x5be9fd3524a3b45d8af8fba3f3fe67c9b6dcbd17223f30a610808715ba9d100941982deda62fa3fa664b9140208b98401d85f87666ec3123edb19c2779f2511b82fb2e136d4a212106d0d519120e09a5ac8036ca1b2709dc,0x4949250915c24a39c384fd64aae92198b30e47c878fd1f51e5b2b435d0a9528a4b48a78cef185202c727ccd56f6dcd99b27548a507e4db5467acad86d52a610b930249cbc889a4f694771368ff21cd61b88fb0f2ce07c0e3,0x3be664a290d1f61d439c997ced797a2f24ee928f911f0e525d92a4b3f478c3ccd18ef095749d92e057c7c0efa06bc4878e367ac9152a842b84391fb3c5c8575781de2b4d61871776beb7d518f98eace43698469677401371,0x9ba9a52ea0c4127f4fd17014822c428836f6ca592af45e294d01ce3886d78c398401f41677a0b24326551ced6b6c7152a683b05dcb90ff0dc7b47c8736ca9391f0e52c01e579a3f3ba05668b755b657256c8f5ea57474973,0x25ede1ad34a52a694ca1849df10da82eb5cca8d4ca292fe4784a4f99071dda6b38606bc0ee8e300d1cd9eaf15d2a51251fd2c43ec7148f6e81ce83cc15d09bcad8e81ca3f0af8e93b8bed570719dac958eaf35b6a903ab39,0x1562a83a86e9db3559fabd49e48c56d0782ad2951a991c4d559c28530c44c424e19b730d728ff14abf5529f03091d55d015686cf50595f1c61b1acb265d09b5219fd1c8ce841ccf6f2ce593adb2c01c5b24836ca3957890c,0x5ccb695d28547e7fcf71ed35e62cc48e11561b9b917900ec411597d2263f5b22f030c0edb9b5f59890cc24ad686cf14b9fa2ba3e43ab025f6de9af3275e2d95a69ec9dadecb008302aa6574adf3fb33cb80e264cb6d340e0,0x2023ec4581b9c3195af31e52aa11371972e4478890ef12620e7cb4364c9ad2592f6e0d159fced6c0c09369ef2c43f647c436f2d8d6fa773da77074a6a87eb74fd8fa1c838e7eb4b648bc13415c69405cc20750e244d7415a,0x548a511fa133b05c8908fc1001d401c8f6749b10b20d3f465c93c155ba848ae0e512735638b4a67ece17daf354a7f4d711e9f2d44f6c196f23e871cc367ac98c3b272e03e40aac52b4b6963a6d2be57a7687399edf5279dc,0xa0738646ac5550a512723f30e61274b3248657263b5f67ab1cff95e5ea3e87c2da4ee82cee18663a57c8f8fb638760b9075a32c09a6b334965d8ad4ed9ab344fe8736e6d296faa43d8bc5be2a33dac9c722a54da764ae985,0x3f478c7247f8a2a592ea5135e47c7d8175be804bb1722be568988fd8e6db193adb52a6ccb85099d23a5bcb4c58e8fcec86c4d89a8fd9dc6f6cfc7e015674bf551a4f3fa656679d81c4d957e1ff2b8d65a68fa9f27b445b43,0xf341e33c316e0db1b2b4a4d45ccb18ff1261d59db094d07b8f696002340e21b4d698ba5251dc2463f26ab335ccb314a9fd3bc5787337747e7649787302a015729ea2eed7cad0e91c4c996fc9b8febf1788713b0614bc8e0,0x224438808eb1c40e240b786c2d099fb275fa9a8ec1762c256c9791f2063f852073a073e66dc4d6c6a6528a173fa40872ce996f0c5b4b326487f0ad1131fa381a1ae75baa95099eb2003f073cfd68a771a22e46769dd259df,0x2ba494808e5a333f5b22e450a865091872e44547e0fb1c412dbe35967abf16d27447e624c317725e48c7e8279bede5a6b285612b641b255469a0800f81d638e7fb65686c98fd91310338d521fa9f6a953b15e6769b0f5985,0x4a693d25a133fc5dcad12f228410750e70ef3b672cdd98ede5a5b435e6ba572a8f50ea15219fd29a4087f0f11ca38813b7b67cba13da4a28a4648a9001da381beb4d6767a8f09972c657cae9411f82062faa51f41ec3a912,0x40265cca97228225040cc3962de5b0afd5e6b7557a0d1cf40d9fb275f684cd79790e738642b454d0770af14d61eb1c42b24218928fe9855d48fcfe1eb2b4ac1a53381fad959daa549e201b834312a7e8aea4b2ee5896d1fb,0x3e47b4bc8fd10205274c776cac39632774a6914c695c2823aa0bb4d638bed791d93b06bc738949f33ce42b7d604a594aa683d843e76c43832255b42974e25c875afc54a7f470a513bad657291285ed859224a2ec7e8f5b4b,0x33a65cc68fd1c220c40ccf9370c612c176c8bfd4b2504867ecae14122a1e5b634067acf1792ea4267c8c615f2ba059b4b38650c096ea3f2e63b475093a32bc1722713b85688fb651d740da6a0d3d93be71b7c6bc44d6d2c5,0x1020c682b1d5d0b7527a3e3ba6b8af90c1f61c80c4f99df3a5adaf24a6760738e09bb33da8b39670939061f221cbccc29612bc574895099b6bc14a0fd1c21e55188367ac728ccad3d877075b283d510daf2ff5e25dd34973,0x678bad74adf52e98d27a4a47e7f0fd9f03dc61c870e0166214420830f20a68ac9d8a6d699eaf150aa1137a6c4a48f90b1852e457c8790c2063ac74c33832bfd752a53d4770ec1842c64343987202cdd5b22f35b45d88f8fd]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (11 * ((x >>> 1) % 32))) % 2048) :: litDecode p q n (x >>> 6)
    else if x % 4 = 1 then ((q >>> (11 * ((x >>> 2) % 64))) % 2048) :: litDecode p q n (x >>> 8)
    else ((x >>> 2) % 2048) :: litDecode p q n (x >>> 13)
def litList (i : Nat) := litDecode (litA.getD (i / 256) 0) (litB.getD (i / 256) 0) 32 (litRead i)
def db (i : Nat) := litList i

/-- Incidence columns and binary digits of the initial clause lengths.
The recovered trace is a search aid. Every antecedent is checked by `W93Rup.run`. -/
def recoveryIndex : Array Nat × Array Nat := Id.run do
  let mut occ := Array.replicate 1315 0
  let mut planes := Array.replicate 6 0
  for i in [:15787] do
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
  recoverHints matrix.1 1315 state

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
def slice7615 : PLift (Slice 7615 7639) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7639 : PLift (Slice 7639 7663) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7663 : PLift (Slice 7663 7687) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7687 : PLift (Slice 7687 7711) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7711 : PLift (Slice 7711 7735) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7735 : PLift (Slice 7735 7759) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7759 : PLift (Slice 7759 7783) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7783 : PLift (Slice 7783 7807) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7807 : PLift (Slice 7807 7831) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7831 : PLift (Slice 7831 7855) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7855 : PLift (Slice 7855 7879) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7879 : PLift (Slice 7879 7903) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7903 : PLift (Slice 7903 7927) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7927 : PLift (Slice 7927 7951) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7951 : PLift (Slice 7951 7975) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7975 : PLift (Slice 7975 7999) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7999 : PLift (Slice 7999 8023) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8023 : PLift (Slice 8023 8047) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8047 : PLift (Slice 8047 8071) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8071 : PLift (Slice 8071 8095) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8095 : PLift (Slice 8095 8119) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8119 : PLift (Slice 8119 8143) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8143 : PLift (Slice 8143 8167) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8167 : PLift (Slice 8167 8191) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8191 : PLift (Slice 8191 8215) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8215 : PLift (Slice 8215 8239) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8239 : PLift (Slice 8239 8263) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8263 : PLift (Slice 8263 8287) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8287 : PLift (Slice 8287 8311) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8311 : PLift (Slice 8311 8335) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8335 : PLift (Slice 8335 8359) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8359 : PLift (Slice 8359 8383) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8383 : PLift (Slice 8383 8407) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8407 : PLift (Slice 8407 8431) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8431 : PLift (Slice 8431 8455) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8455 : PLift (Slice 8455 8479) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8479 : PLift (Slice 8479 8503) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8503 : PLift (Slice 8503 8527) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8527 : PLift (Slice 8527 8551) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8551 : PLift (Slice 8551 8575) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8575 : PLift (Slice 8575 8599) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8599 : PLift (Slice 8599 8623) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8623 : PLift (Slice 8623 8647) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8647 : PLift (Slice 8647 8671) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8671 : PLift (Slice 8671 8695) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8695 : PLift (Slice 8695 8719) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8719 : PLift (Slice 8719 8743) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8743 : PLift (Slice 8743 8767) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8767 : PLift (Slice 8767 8791) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8791 : PLift (Slice 8791 8815) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8815 : PLift (Slice 8815 8839) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8839 : PLift (Slice 8839 8863) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8863 : PLift (Slice 8863 8887) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8887 : PLift (Slice 8887 8911) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8911 : PLift (Slice 8911 8935) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8935 : PLift (Slice 8935 8959) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8959 : PLift (Slice 8959 8983) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8983 : PLift (Slice 8983 9007) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9007 : PLift (Slice 9007 9031) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9031 : PLift (Slice 9031 9055) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9055 : PLift (Slice 9055 9079) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9079 : PLift (Slice 9079 9103) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9103 : PLift (Slice 9103 9127) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9127 : PLift (Slice 9127 9151) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9151 : PLift (Slice 9151 9175) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9175 : PLift (Slice 9175 9199) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9199 : PLift (Slice 9199 9223) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9223 : PLift (Slice 9223 9247) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9247 : PLift (Slice 9247 9271) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9271 : PLift (Slice 9271 9295) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9295 : PLift (Slice 9295 9319) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9319 : PLift (Slice 9319 9343) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9343 : PLift (Slice 9343 9367) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9367 : PLift (Slice 9367 9391) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9391 : PLift (Slice 9391 9415) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9415 : PLift (Slice 9415 9439) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9439 : PLift (Slice 9439 9463) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9463 : PLift (Slice 9463 9487) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9487 : PLift (Slice 9487 9511) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9511 : PLift (Slice 9511 9535) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9535 : PLift (Slice 9535 9559) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9559 : PLift (Slice 9559 9583) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9583 : PLift (Slice 9583 9607) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9607 : PLift (Slice 9607 9631) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9631 : PLift (Slice 9631 9655) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9655 : PLift (Slice 9655 9679) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9679 : PLift (Slice 9679 9703) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9703 : PLift (Slice 9703 9727) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9727 : PLift (Slice 9727 9751) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9751 : PLift (Slice 9751 9775) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9775 : PLift (Slice 9775 9799) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9799 : PLift (Slice 9799 9823) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9823 : PLift (Slice 9823 9847) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9847 : PLift (Slice 9847 9871) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9871 : PLift (Slice 9871 9895) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9895 : PLift (Slice 9895 9919) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9919 : PLift (Slice 9919 9943) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9943 : PLift (Slice 9943 9967) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9967 : PLift (Slice 9967 9991) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice9991 : PLift (Slice 9991 10015) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10015 : PLift (Slice 10015 10039) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10039 : PLift (Slice 10039 10063) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10063 : PLift (Slice 10063 10087) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10087 : PLift (Slice 10087 10111) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10111 : PLift (Slice 10111 10135) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10135 : PLift (Slice 10135 10159) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10159 : PLift (Slice 10159 10183) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10183 : PLift (Slice 10183 10207) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10207 : PLift (Slice 10207 10231) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10231 : PLift (Slice 10231 10255) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10255 : PLift (Slice 10255 10279) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10279 : PLift (Slice 10279 10303) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10303 : PLift (Slice 10303 10327) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10327 : PLift (Slice 10327 10351) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10351 : PLift (Slice 10351 10375) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10375 : PLift (Slice 10375 10399) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10399 : PLift (Slice 10399 10423) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10423 : PLift (Slice 10423 10447) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10447 : PLift (Slice 10447 10471) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10471 : PLift (Slice 10471 10495) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10495 : PLift (Slice 10495 10519) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10519 : PLift (Slice 10519 10543) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10543 : PLift (Slice 10543 10567) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10567 : PLift (Slice 10567 10591) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10591 : PLift (Slice 10591 10615) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10615 : PLift (Slice 10615 10639) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10639 : PLift (Slice 10639 10663) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10663 : PLift (Slice 10663 10687) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10687 : PLift (Slice 10687 10711) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10711 : PLift (Slice 10711 10735) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10735 : PLift (Slice 10735 10759) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10759 : PLift (Slice 10759 10783) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10783 : PLift (Slice 10783 10807) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10807 : PLift (Slice 10807 10831) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10831 : PLift (Slice 10831 10855) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10855 : PLift (Slice 10855 10879) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10879 : PLift (Slice 10879 10903) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10903 : PLift (Slice 10903 10927) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10927 : PLift (Slice 10927 10951) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10951 : PLift (Slice 10951 10975) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10975 : PLift (Slice 10975 10999) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice10999 : PLift (Slice 10999 11023) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11023 : PLift (Slice 11023 11047) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11047 : PLift (Slice 11047 11071) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11071 : PLift (Slice 11071 11095) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11095 : PLift (Slice 11095 11119) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11119 : PLift (Slice 11119 11143) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11143 : PLift (Slice 11143 11167) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11167 : PLift (Slice 11167 11191) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11191 : PLift (Slice 11191 11215) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11215 : PLift (Slice 11215 11239) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11239 : PLift (Slice 11239 11263) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11263 : PLift (Slice 11263 11287) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11287 : PLift (Slice 11287 11311) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11311 : PLift (Slice 11311 11335) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11335 : PLift (Slice 11335 11359) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11359 : PLift (Slice 11359 11383) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11383 : PLift (Slice 11383 11407) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11407 : PLift (Slice 11407 11431) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11431 : PLift (Slice 11431 11455) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11455 : PLift (Slice 11455 11479) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11479 : PLift (Slice 11479 11503) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11503 : PLift (Slice 11503 11527) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11527 : PLift (Slice 11527 11551) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11551 : PLift (Slice 11551 11575) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11575 : PLift (Slice 11575 11599) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11599 : PLift (Slice 11599 11623) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11623 : PLift (Slice 11623 11647) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11647 : PLift (Slice 11647 11671) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11671 : PLift (Slice 11671 11695) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11695 : PLift (Slice 11695 11719) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11719 : PLift (Slice 11719 11743) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11743 : PLift (Slice 11743 11767) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11767 : PLift (Slice 11767 11791) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11791 : PLift (Slice 11791 11815) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11815 : PLift (Slice 11815 11839) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11839 : PLift (Slice 11839 11863) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11863 : PLift (Slice 11863 11887) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11887 : PLift (Slice 11887 11911) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11911 : PLift (Slice 11911 11935) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11935 : PLift (Slice 11935 11959) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11959 : PLift (Slice 11959 11983) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice11983 : PLift (Slice 11983 12007) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12007 : PLift (Slice 12007 12031) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12031 : PLift (Slice 12031 12055) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12055 : PLift (Slice 12055 12079) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12079 : PLift (Slice 12079 12103) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12103 : PLift (Slice 12103 12127) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12127 : PLift (Slice 12127 12151) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12151 : PLift (Slice 12151 12175) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12175 : PLift (Slice 12175 12199) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12199 : PLift (Slice 12199 12223) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12223 : PLift (Slice 12223 12247) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12247 : PLift (Slice 12247 12271) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12271 : PLift (Slice 12271 12295) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12295 : PLift (Slice 12295 12319) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12319 : PLift (Slice 12319 12343) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12343 : PLift (Slice 12343 12367) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12367 : PLift (Slice 12367 12391) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12391 : PLift (Slice 12391 12415) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12415 : PLift (Slice 12415 12439) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12439 : PLift (Slice 12439 12463) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12463 : PLift (Slice 12463 12487) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12487 : PLift (Slice 12487 12511) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12511 : PLift (Slice 12511 12535) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12535 : PLift (Slice 12535 12559) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12559 : PLift (Slice 12559 12583) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12583 : PLift (Slice 12583 12607) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12607 : PLift (Slice 12607 12631) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12631 : PLift (Slice 12631 12655) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12655 : PLift (Slice 12655 12679) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12679 : PLift (Slice 12679 12703) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12703 : PLift (Slice 12703 12727) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12727 : PLift (Slice 12727 12751) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12751 : PLift (Slice 12751 12775) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12775 : PLift (Slice 12775 12799) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12799 : PLift (Slice 12799 12823) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12823 : PLift (Slice 12823 12847) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12847 : PLift (Slice 12847 12871) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12871 : PLift (Slice 12871 12895) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12895 : PLift (Slice 12895 12919) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12919 : PLift (Slice 12919 12943) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12943 : PLift (Slice 12943 12967) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12967 : PLift (Slice 12967 12991) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice12991 : PLift (Slice 12991 13015) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13015 : PLift (Slice 13015 13039) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13039 : PLift (Slice 13039 13063) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13063 : PLift (Slice 13063 13087) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13087 : PLift (Slice 13087 13111) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13111 : PLift (Slice 13111 13135) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13135 : PLift (Slice 13135 13159) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13159 : PLift (Slice 13159 13183) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13183 : PLift (Slice 13183 13207) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13207 : PLift (Slice 13207 13231) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13231 : PLift (Slice 13231 13255) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13255 : PLift (Slice 13255 13279) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13279 : PLift (Slice 13279 13303) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13303 : PLift (Slice 13303 13327) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13327 : PLift (Slice 13327 13351) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13351 : PLift (Slice 13351 13375) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13375 : PLift (Slice 13375 13399) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13399 : PLift (Slice 13399 13423) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13423 : PLift (Slice 13423 13447) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13447 : PLift (Slice 13447 13471) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13471 : PLift (Slice 13471 13495) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13495 : PLift (Slice 13495 13519) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13519 : PLift (Slice 13519 13543) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13543 : PLift (Slice 13543 13567) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13567 : PLift (Slice 13567 13591) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13591 : PLift (Slice 13591 13615) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13615 : PLift (Slice 13615 13639) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13639 : PLift (Slice 13639 13663) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13663 : PLift (Slice 13663 13687) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13687 : PLift (Slice 13687 13711) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13711 : PLift (Slice 13711 13735) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13735 : PLift (Slice 13735 13759) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13759 : PLift (Slice 13759 13783) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13783 : PLift (Slice 13783 13807) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13807 : PLift (Slice 13807 13831) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13831 : PLift (Slice 13831 13855) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13855 : PLift (Slice 13855 13879) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13879 : PLift (Slice 13879 13903) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13903 : PLift (Slice 13903 13927) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13927 : PLift (Slice 13927 13951) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13951 : PLift (Slice 13951 13975) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13975 : PLift (Slice 13975 13999) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice13999 : PLift (Slice 13999 14023) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14023 : PLift (Slice 14023 14047) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14047 : PLift (Slice 14047 14071) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14071 : PLift (Slice 14071 14095) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14095 : PLift (Slice 14095 14119) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14119 : PLift (Slice 14119 14143) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14143 : PLift (Slice 14143 14167) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14167 : PLift (Slice 14167 14191) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14191 : PLift (Slice 14191 14215) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14215 : PLift (Slice 14215 14239) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14239 : PLift (Slice 14239 14263) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14263 : PLift (Slice 14263 14287) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14287 : PLift (Slice 14287 14311) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14311 : PLift (Slice 14311 14335) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14335 : PLift (Slice 14335 14359) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14359 : PLift (Slice 14359 14383) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14383 : PLift (Slice 14383 14407) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14407 : PLift (Slice 14407 14431) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14431 : PLift (Slice 14431 14455) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14455 : PLift (Slice 14455 14479) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14479 : PLift (Slice 14479 14503) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14503 : PLift (Slice 14503 14527) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14527 : PLift (Slice 14527 14551) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14551 : PLift (Slice 14551 14575) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14575 : PLift (Slice 14575 14599) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14599 : PLift (Slice 14599 14623) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14623 : PLift (Slice 14623 14647) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14647 : PLift (Slice 14647 14671) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14671 : PLift (Slice 14671 14695) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14695 : PLift (Slice 14695 14719) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14719 : PLift (Slice 14719 14743) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14743 : PLift (Slice 14743 14767) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14767 : PLift (Slice 14767 14791) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14791 : PLift (Slice 14791 14815) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14815 : PLift (Slice 14815 14839) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14839 : PLift (Slice 14839 14863) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14863 : PLift (Slice 14863 14887) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14887 : PLift (Slice 14887 14911) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14911 : PLift (Slice 14911 14935) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14935 : PLift (Slice 14935 14959) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14959 : PLift (Slice 14959 14983) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice14983 : PLift (Slice 14983 15007) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15007 : PLift (Slice 15007 15031) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15031 : PLift (Slice 15031 15055) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15055 : PLift (Slice 15055 15079) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15079 : PLift (Slice 15079 15103) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15103 : PLift (Slice 15103 15127) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15127 : PLift (Slice 15127 15151) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15151 : PLift (Slice 15151 15175) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15175 : PLift (Slice 15175 15199) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15199 : PLift (Slice 15199 15223) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15223 : PLift (Slice 15223 15247) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15247 : PLift (Slice 15247 15271) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15271 : PLift (Slice 15271 15295) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15295 : PLift (Slice 15295 15319) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15319 : PLift (Slice 15319 15343) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15343 : PLift (Slice 15343 15367) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15367 : PLift (Slice 15367 15391) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15391 : PLift (Slice 15391 15415) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15415 : PLift (Slice 15415 15439) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15439 : PLift (Slice 15439 15463) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15463 : PLift (Slice 15463 15487) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15487 : PLift (Slice 15487 15511) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15511 : PLift (Slice 15511 15535) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15535 : PLift (Slice 15535 15559) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15559 : PLift (Slice 15559 15583) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15583 : PLift (Slice 15583 15607) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15607 : PLift (Slice 15607 15631) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15631 : PLift (Slice 15631 15655) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15655 : PLift (Slice 15655 15679) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15679 : PLift (Slice 15679 15703) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15703 : PLift (Slice 15703 15727) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15727 : PLift (Slice 15727 15751) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15751 : PLift (Slice 15751 15775) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice15775 : PLift (Slice 15775 15787) := ⟨sliceOfCheck (n := 12) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 7615 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 15786) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice7615.down slice7639.down) (joinSlices slice7663.down slice7687.down)) (joinSlices (joinSlices slice7711.down slice7735.down) (joinSlices slice7759.down slice7783.down))) (joinSlices (joinSlices (joinSlices slice7807.down slice7831.down) (joinSlices slice7855.down slice7879.down)) (joinSlices (joinSlices slice7903.down slice7927.down) (joinSlices slice7951.down slice7975.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice7999.down slice8023.down) (joinSlices slice8047.down slice8071.down)) (joinSlices (joinSlices slice8095.down slice8119.down) (joinSlices slice8143.down slice8167.down))) (joinSlices (joinSlices (joinSlices slice8191.down slice8215.down) (joinSlices slice8239.down slice8263.down)) (joinSlices (joinSlices slice8287.down slice8311.down) (joinSlices slice8335.down slice8359.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice8383.down slice8407.down) (joinSlices slice8431.down slice8455.down)) (joinSlices (joinSlices slice8479.down slice8503.down) (joinSlices slice8527.down slice8551.down))) (joinSlices (joinSlices (joinSlices slice8575.down slice8599.down) (joinSlices slice8623.down slice8647.down)) (joinSlices (joinSlices slice8671.down slice8695.down) (joinSlices slice8719.down slice8743.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice8767.down slice8791.down) (joinSlices slice8815.down slice8839.down)) (joinSlices (joinSlices slice8863.down slice8887.down) (joinSlices slice8911.down slice8935.down))) (joinSlices (joinSlices (joinSlices slice8959.down slice8983.down) (joinSlices slice9007.down slice9031.down)) (joinSlices (joinSlices slice9055.down slice9079.down) (joinSlices slice9103.down slice9127.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice9151.down slice9175.down) (joinSlices slice9199.down slice9223.down)) (joinSlices (joinSlices slice9247.down slice9271.down) (joinSlices slice9295.down slice9319.down))) (joinSlices (joinSlices (joinSlices slice9343.down slice9367.down) (joinSlices slice9391.down slice9415.down)) (joinSlices (joinSlices slice9439.down slice9463.down) (joinSlices slice9487.down slice9511.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice9535.down slice9559.down) (joinSlices slice9583.down slice9607.down)) (joinSlices (joinSlices slice9631.down slice9655.down) (joinSlices slice9679.down slice9703.down))) (joinSlices (joinSlices (joinSlices slice9727.down slice9751.down) (joinSlices slice9775.down slice9799.down)) (joinSlices (joinSlices slice9823.down slice9847.down) (joinSlices slice9871.down slice9895.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice9919.down slice9943.down) (joinSlices slice9967.down slice9991.down)) (joinSlices (joinSlices slice10015.down slice10039.down) (joinSlices slice10063.down slice10087.down))) (joinSlices (joinSlices (joinSlices slice10111.down slice10135.down) (joinSlices slice10159.down slice10183.down)) (joinSlices (joinSlices slice10207.down slice10231.down) (joinSlices slice10255.down slice10279.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice10303.down slice10327.down) (joinSlices slice10351.down slice10375.down)) (joinSlices (joinSlices slice10399.down slice10423.down) (joinSlices slice10447.down slice10471.down))) (joinSlices (joinSlices (joinSlices slice10495.down slice10519.down) (joinSlices slice10543.down slice10567.down)) (joinSlices (joinSlices slice10591.down slice10615.down) (joinSlices slice10639.down slice10663.down))))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice10687.down slice10711.down) (joinSlices slice10735.down slice10759.down)) (joinSlices (joinSlices slice10783.down slice10807.down) (joinSlices slice10831.down slice10855.down))) (joinSlices (joinSlices (joinSlices slice10879.down slice10903.down) (joinSlices slice10927.down slice10951.down)) (joinSlices (joinSlices slice10975.down slice10999.down) (joinSlices slice11023.down slice11047.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice11071.down slice11095.down) (joinSlices slice11119.down slice11143.down)) (joinSlices (joinSlices slice11167.down slice11191.down) (joinSlices slice11215.down slice11239.down))) (joinSlices (joinSlices (joinSlices slice11263.down slice11287.down) (joinSlices slice11311.down slice11335.down)) (joinSlices (joinSlices slice11359.down slice11383.down) (joinSlices slice11407.down slice11431.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice11455.down slice11479.down) (joinSlices slice11503.down slice11527.down)) (joinSlices (joinSlices slice11551.down slice11575.down) (joinSlices slice11599.down slice11623.down))) (joinSlices (joinSlices (joinSlices slice11647.down slice11671.down) (joinSlices slice11695.down slice11719.down)) (joinSlices (joinSlices slice11743.down slice11767.down) (joinSlices slice11791.down slice11815.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice11839.down slice11863.down) (joinSlices slice11887.down slice11911.down)) (joinSlices (joinSlices slice11935.down slice11959.down) (joinSlices slice11983.down slice12007.down))) (joinSlices (joinSlices (joinSlices slice12031.down slice12055.down) (joinSlices slice12079.down slice12103.down)) (joinSlices (joinSlices slice12127.down slice12151.down) (joinSlices slice12175.down slice12199.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice12223.down slice12247.down) (joinSlices slice12271.down slice12295.down)) (joinSlices (joinSlices slice12319.down slice12343.down) (joinSlices slice12367.down slice12391.down))) (joinSlices (joinSlices (joinSlices slice12415.down slice12439.down) (joinSlices slice12463.down slice12487.down)) (joinSlices (joinSlices slice12511.down slice12535.down) (joinSlices slice12559.down slice12583.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice12607.down slice12631.down) (joinSlices slice12655.down slice12679.down)) (joinSlices (joinSlices slice12703.down slice12727.down) (joinSlices slice12751.down slice12775.down))) (joinSlices (joinSlices (joinSlices slice12799.down slice12823.down) (joinSlices slice12847.down slice12871.down)) (joinSlices (joinSlices slice12895.down slice12919.down) (joinSlices slice12943.down slice12967.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice12991.down slice13015.down) (joinSlices slice13039.down slice13063.down)) (joinSlices (joinSlices slice13087.down slice13111.down) (joinSlices slice13135.down slice13159.down))) (joinSlices (joinSlices (joinSlices slice13183.down slice13207.down) (joinSlices slice13231.down slice13255.down)) (joinSlices (joinSlices slice13279.down slice13303.down) (joinSlices slice13327.down slice13351.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice13375.down slice13399.down) (joinSlices slice13423.down slice13447.down)) (joinSlices (joinSlices slice13471.down slice13495.down) (joinSlices slice13519.down slice13543.down))) (joinSlices (joinSlices (joinSlices slice13567.down slice13591.down) (joinSlices slice13615.down slice13639.down)) (joinSlices (joinSlices slice13663.down slice13687.down) (joinSlices slice13711.down slice13735.down)))))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice13759.down slice13783.down) (joinSlices slice13807.down slice13831.down)) (joinSlices (joinSlices slice13855.down slice13879.down) (joinSlices slice13903.down slice13927.down))) (joinSlices (joinSlices (joinSlices slice13951.down slice13975.down) (joinSlices slice13999.down slice14023.down)) (joinSlices (joinSlices slice14047.down slice14071.down) (joinSlices slice14095.down slice14119.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice14143.down slice14167.down) (joinSlices slice14191.down slice14215.down)) (joinSlices (joinSlices slice14239.down slice14263.down) (joinSlices slice14287.down slice14311.down))) (joinSlices (joinSlices (joinSlices slice14335.down slice14359.down) (joinSlices slice14383.down slice14407.down)) (joinSlices (joinSlices slice14431.down slice14455.down) (joinSlices slice14479.down slice14503.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice14527.down slice14551.down) (joinSlices slice14575.down slice14599.down)) (joinSlices (joinSlices slice14623.down slice14647.down) (joinSlices slice14671.down slice14695.down))) (joinSlices (joinSlices (joinSlices slice14719.down slice14743.down) (joinSlices slice14767.down slice14791.down)) (joinSlices (joinSlices slice14815.down slice14839.down) (joinSlices slice14863.down slice14887.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice14911.down slice14935.down) (joinSlices slice14959.down slice14983.down)) (joinSlices (joinSlices slice15007.down slice15031.down) (joinSlices slice15055.down slice15079.down))) (joinSlices (joinSlices (joinSlices slice15103.down slice15127.down) (joinSlices slice15151.down slice15175.down)) (joinSlices (joinSlices slice15199.down slice15223.down) (joinSlices slice15247.down slice15271.down)))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice15295.down slice15319.down) (joinSlices slice15343.down slice15367.down)) (joinSlices (joinSlices slice15391.down slice15415.down) (joinSlices slice15439.down slice15463.down))) (joinSlices (joinSlices (joinSlices slice15487.down slice15511.down) (joinSlices slice15535.down slice15559.down)) (joinSlices (joinSlices slice15583.down slice15607.down) (joinSlices slice15631.down slice15655.down)))) (joinSlices (joinSlices (joinSlices slice15679.down slice15703.down) (joinSlices slice15727.down slice15751.down)) slice15775.down)))) i lo (by omega)) 15786 (by decide)
  have he : db 15786 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof
namespace W93Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[18,19,20,21,22,23,24,25,26,28,35,36,37,38,39,41,42,43,44,52,53,54,55,56,57,58,59,60,69,70,71,73,74,75,76,86,87,89,90,92,103,104,105,106,109,121,138,139,154,155,156,157,171,172,291,292,293,294,295,296,297,298,300,301,308,309,310,311,312,313,314,316,317,325,326,327,328,329,330,331,332,333,342,343,344,345,346,348,349,359,360,361,362,364,367,376,377,378,380,381,393,394,395,397,410,411,412,413,427,428,429,461,564,565,566,567,568,569,570,571,572,573,574,575,581,582,583,584,585,586,587,588,589,590,598,599,600,601,602,603,604,605,606,615,616,617,618,619,620,621,632,633,634,635,636,637,639,649,650,651,666,667,668,669,670,683,684,685,686,687,717,718,734,837,838,839,840,841,842,843,844,845,846,847,854,855,856,857,858,859,860,861,862,863,871,872,873,874,875,876,877,879,888,889,890,891,892,893,895,905,906,907,908,909,911,922,923,924,925,926,927,939,940,941,942,943,956,957,959,973,974,975,990,991,1007,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1127,1128,1129,1130,1131,1132,1133,1134,1144,1145,1146,1147,1148,1149,1150,1161,1162,1163,1164,1165,1178,1179,1180,1181,1182,1183,1195,1196,1197,1198,1199,1212,1213,1214,1215,1229,1230,1231,1246,1247,1263,1383,1384,1385,1386,1387,1388,1389,1400,1401,1402,1403,1404,1405,1406,1407,1417,1418,1419,1420,1421,1422,1423,1434,1435,1436,1437,1438,1439,1451,1452,1453,1454,1455,1468,1469,1470,1485,1486,1487,1502,1503,1519,1656,1657,1658,1659,1660,1661,1662,1663,1673,1674,1675,1676,1677,1678,1679,1690,1691,1692,1693,1694,1695,1707,1708,1709,1710,1711,1724,1725,1726,1727,1741,1742,1743,1758,1759,1929,1930,1931,1932,1933,1934,1935,1946,1947,1948,1949,1950,1951,1963,1964,1965,1966,1967,1980,1981,1982,1983,1997,1998,1999,2014,2015,2031,2202,2203,2204,2205,2206,2207,2219,2220,2221,2222,2223,2236,2237,2238,2239,2253,2254,2255,2270,2271,2287,2475,2476,2477,2478,2479,2492,2493,2494,2495,2509,2510,2511,2526,2527,2543,2748,2749,2750,2751,2765,2766,2767,2782,2783,2799,3021,3022,3023,3038,3039,3055,3294,3295,3311,3567,4357,4358,4359,4361,4362,4363,4364,4374,4375,4376,4377,4378,4379,4380,4381,4383,4393,4394,4395,4396,4397,4398,4409,4410,4411,4412,4413,4414,4415,4426,4427,4428,4429,4430,4431,4443,4444,4445,4446,4447,4460,4461,4462,4463,4476,4477,4478,4479,4495,4510,4511,4527,4613,4614,4615,4616,4617,4618,4620,4630,4631,4632,4633,4634,4635,4636,4647,4648,4649,4650,4651,4652,4653,4664,4665,4666,4667,4668,4669,4670,4671,4682,4683,4684,4685,4686,4687,4699,4700,4701,4702,4703,4716,4717,4718,4719,4732,4733,4734,4735,4750,4751,4766,4767,4783,4869,4870,4871,4872,4873,4874,4876,4886,4887,4888,4889,4890,4891,4892,4903,4904,4905,4906,4907,4908,4909,4920,4921,4922,4923,4924,4925,4926,4927,4938,4939,4940,4941,4942,4943,4955,4956,4957,4958,4959,4972,4973,4974,4975,4988,4989,4990,4991,5006,5007,5022,5023,5039,5125,5126,5127,5129,5130,5131,5132,5142,5143,5144,5145,5146,5147,5148,5149,5151,5161,5162,5163,5164,5165,5166,5177,5178,5179,5180,5181,5182,5183,5194,5195,5196,5197,5198,5199,5211,5212,5213,5214,5215,5228,5229,5230,5231,5244,5245,5246,5247,5263,5278,5279,5295]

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

def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),false),((6,7,9),false),((6,8,9),false),((4,5,6),true),((8,10,11),true),((11,12,13),true)]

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
def source6656 : PLift (SourceSlice 6656 6720) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6720 : PLift (SourceSlice 6720 6784) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6784 : PLift (SourceSlice 6784 6848) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6848 : PLift (SourceSlice 6848 6912) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6912 : PLift (SourceSlice 6912 6976) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source6976 : PLift (SourceSlice 6976 7040) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7040 : PLift (SourceSlice 7040 7104) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7104 : PLift (SourceSlice 7104 7168) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7168 : PLift (SourceSlice 7168 7232) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7232 : PLift (SourceSlice 7232 7296) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7296 : PLift (SourceSlice 7296 7360) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7360 : PLift (SourceSlice 7360 7424) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7424 : PLift (SourceSlice 7424 7488) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7488 : PLift (SourceSlice 7488 7552) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source7552 : PLift (SourceSlice 7552 7615) := ⟨sourceChecked (n := 63) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source64.down) (sourceJoin source128.down source192.down)) (sourceJoin (sourceJoin source256.down source320.down) (sourceJoin source384.down source448.down))) (sourceJoin (sourceJoin (sourceJoin source512.down source576.down) (sourceJoin source640.down source704.down)) (sourceJoin (sourceJoin source768.down source832.down) (sourceJoin source896.down source960.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source1024.down source1088.down) (sourceJoin source1152.down source1216.down)) (sourceJoin (sourceJoin source1280.down source1344.down) (sourceJoin source1408.down source1472.down))) (sourceJoin (sourceJoin (sourceJoin source1536.down source1600.down) (sourceJoin source1664.down source1728.down)) (sourceJoin (sourceJoin source1792.down source1856.down) (sourceJoin source1920.down source1984.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source2048.down source2112.down) (sourceJoin source2176.down source2240.down)) (sourceJoin (sourceJoin source2304.down source2368.down) (sourceJoin source2432.down source2496.down))) (sourceJoin (sourceJoin (sourceJoin source2560.down source2624.down) (sourceJoin source2688.down source2752.down)) (sourceJoin (sourceJoin source2816.down source2880.down) (sourceJoin source2944.down source3008.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source3072.down source3136.down) (sourceJoin source3200.down source3264.down)) (sourceJoin (sourceJoin source3328.down source3392.down) (sourceJoin source3456.down source3520.down))) (sourceJoin (sourceJoin (sourceJoin source3584.down source3648.down) (sourceJoin source3712.down source3776.down)) (sourceJoin (sourceJoin source3840.down source3904.down) (sourceJoin source3968.down source4032.down)))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source4096.down source4160.down) (sourceJoin source4224.down source4288.down)) (sourceJoin (sourceJoin source4352.down source4416.down) (sourceJoin source4480.down source4544.down))) (sourceJoin (sourceJoin (sourceJoin source4608.down source4672.down) (sourceJoin source4736.down source4800.down)) (sourceJoin (sourceJoin source4864.down source4928.down) (sourceJoin source4992.down source5056.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source5120.down source5184.down) (sourceJoin source5248.down source5312.down)) (sourceJoin (sourceJoin source5376.down source5440.down) (sourceJoin source5504.down source5568.down))) (sourceJoin (sourceJoin (sourceJoin source5632.down source5696.down) (sourceJoin source5760.down source5824.down)) (sourceJoin (sourceJoin source5888.down source5952.down) (sourceJoin source6016.down source6080.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source6144.down source6208.down) (sourceJoin source6272.down source6336.down)) (sourceJoin (sourceJoin source6400.down source6464.down) (sourceJoin source6528.down source6592.down))) (sourceJoin (sourceJoin (sourceJoin source6656.down source6720.down) (sourceJoin source6784.down source6848.down)) (sourceJoin (sourceJoin source6912.down source6976.down) (sourceJoin source7040.down source7104.down)))) (sourceJoin (sourceJoin (sourceJoin source7168.down source7232.down) (sourceJoin source7296.down source7360.down)) (sourceJoin (sourceJoin source7424.down source7488.down) source7552.down))))) i (Nat.zero_le i) hi)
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

theorem semanticToStep
    (solve : ∀ g : Coloring, Packet g →
      g 6 7 8 = true → g 7 8 9 = false → g 6 7 9 = false → g 6 8 9 = false →
      g 4 5 6 = true → g 8 10 11 = true → g 11 12 13 = true → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch
  obtain ⟨h678, h789, h679, h689, h456⟩ := hbase
  obtain ⟨h8_10_11, h11_12_13⟩ := hbranch
  rcases solve g hp h678 h789 h679 h689 h456 h8_10_11 h11_12_13 with h | h | h | h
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H1 := by
  apply W93Bridge.semanticToStep
  intro h hp h0 h1 h2 h3 h4 h5 h6
  apply W93Geom.finiteOutcome h hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
