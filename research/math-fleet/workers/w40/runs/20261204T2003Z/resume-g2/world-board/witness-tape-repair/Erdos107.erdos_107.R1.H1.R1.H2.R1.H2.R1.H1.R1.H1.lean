import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Finite coloring proof for the indicated Erdős 107 reduction hypothesis. -/
namespace W40Certificate
def CNF.Clause.eval {α : Type} (v : α → Bool) (c : List (α × Bool)) := c.any fun l => v l.1 == l.2
end W40Certificate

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
    W40Certificate.CNF.Clause.eval values clause = true := by
  apply List.any_eq_true.mpr
  exact ⟨(a, bit), hm, by simpa using hv⟩

theorem forced_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hn : W40Certificate.CNF.Clause.eval values clause ≠ true)
    (hm : (a, bit) ∈ clause) : values a = !bit := by
  have hne : values a ≠ bit := fun he => hn (clause_of_literal hm he)
  cases bit <;> cases he : values a <;> simp_all

theorem orientation_forced {h : Coloring} {clause : AtomClause}
    {a b c : W40Coloring.Point} {bit : Bool}
    (hn : W40Certificate.CNF.Clause.eval (atomValue h) clause ≠ true)
    (hm : (color a b c, bit) ∈ clause) : h a b c = !bit := by
  simpa [atomValue, color] using forced_literal hn hm

theorem noABA_clause_sound (values : Atom → Bool) (x y z : Atom) (bit : Bool)
    (hp : values x = values z → values x = values y) :
    W40Certificate.CNF.Clause.eval values [(x, !bit), (y, bit), (z, !bit)] = true := by
  cases hx : values x <;> cases hy : values y <;> cases hz : values z <;>
    cases bit <;> simp_all [W40Certificate.CNF.Clause.eval]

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
    W40Certificate.CNF.Clause.eval (atomValue h) r.clause = true := by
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

/- Reversing the sixteen indices preserves the packet condition and each of the four outcomes. -/
namespace W40Reflection
open W40Coloring

def flip (i : Point) : Point := ⟨15 - i.val, by omega⟩

theorem flip_order {a b : Point} (h : a < b) : flip b < flip a := by
  change 15 - b.val < 15 - a.val
  have h' : a.val < b.val := h
  omega

theorem flip_twice (a : Point) : flip (flip a) = a := by
  apply Fin.ext
  change 15 - (15 - a.val) = a.val
  omega

def mirror (h : Coloring) : Coloring := fun a b c => h (flip c) (flip b) (flip a)

theorem mirror_twice (h : Coloring) : mirror (mirror h) = h := by
  funext a b c
  simp only [mirror, flip_twice]

theorem mirror_packet {h : Coloring} (p : Packet h) : Packet (mirror h) := by
  intro a b c d ab bc cd
  rcases p (flip d) (flip c) (flip b) (flip a) (flip_order cd) (flip_order bc) (flip_order ab)
    with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inr (Or.inr ⟨y.symm, x.symm⟩)
  · exact Or.inr (Or.inl ⟨y.symm, x.symm⟩)
  · exact Or.inl ⟨y.symm, x.symm⟩

theorem outcome_of_mirror {h : Coloring} (o : Outcome (mirror h)) : Outcome h := by
  rcases o with t | t | t | t
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,x,y,z⟩ := t
    exact Or.inl ⟨flip e, flip d, flip c, flip b, flip a,
      flip_order de, flip_order cd, flip_order bc, flip_order ab, z,y,x⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,x,y,z,w⟩ := t
    exact Or.inr (Or.inl ⟨flip f, flip e, flip d, flip c, flip b, flip a,
      flip_order ef, flip_order de, flip_order cd, flip_order bc, flip_order ab, w,z,y,x⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,p,q,r,s⟩ := t
    exact Or.inr (Or.inr (Or.inl ⟨flip b, flip a, flip y, flip x, flip v, flip u,
      flip_order yb, flip_order xy, flip_order ax, flip_order vb, flip_order uv, flip_order au,
      q,p,s,r⟩))
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,p,q,r,s⟩ := t
    exact Or.inr (Or.inr (Or.inr ⟨flip b, flip a, flip x, flip w, flip v, flip u,
      flip_order xb, flip_order ax, flip_order wb, flip_order vw, flip_order uv, flip_order au,
      p,s,r,q⟩))

end W40Reflection


/- A compact Boolean condition certifies that every coloring or its reversal meets a retained leaf. -/
namespace W40Reflection
open W40Coloring

abbrev Triple := Point × Point × Point
abbrev Label := Triple × Bool
abbrev Cube := List Label

def value (h : Coloring) (x : Triple) : Bool := h x.1 x.2.1 x.2.2
def turn (t : Triple) : Triple := (flip t.2.2, flip t.2.1, flip t.1)

def Holds (h : Coloring) (p : Cube) : Prop := ∀ e ∈ p, value h e.1 = e.2

def incompatible (p q : Cube) : Bool :=
  q.any fun e => p.contains (turn e.1, !e.2)

theorem exclude {h : Coloring} {p q : Cube} (hp : Holds h p) (hq : Holds (mirror h) q)
    (disjoint : incompatible p q = true) : False := by
  obtain ⟨⟨t,b⟩, he, hmem⟩ := List.any_eq_true.mp disjoint
  have h1 := hp _ (List.contains_iff_mem.mp hmem)
  have h2 := hq _ he
  change value h (turn t) = !b at h1
  change value h (turn t) = b at h2
  rw [h2] at h1
  cases b <;> contradiction

inductive Plan where
  | leaf (use : Bool)
  | split (pivot : Triple) (pos neg : Plan)

def dropped : Plan → Cube → List Cube
  | .leaf true, _ => []
  | .leaf false, p => [p]
  | .split t a b, p => dropped a ((t,true)::p) ++ dropped b ((t,false)::p)

def Needed (goal : Coloring → Prop) : Plan → Cube → Prop
  | .leaf true, p => ∀ h, Holds h p → goal h
  | .leaf false, _ => True
  | .split t a b, p => Needed goal a ((t,true)::p) ∧ Needed goal b ((t,false)::p)

theorem classify (h : Coloring) (goal : Coloring → Prop) (t : Plan) (p : Cube)
    (proofs : Needed goal t p) (hp : Holds h p) :
    goal h ∨ ∃ q ∈ dropped t p, Holds h q := by
  induction t generalizing p with
  | leaf use =>
    cases use with
    | false => exact Or.inr ⟨p,List.mem_singleton_self _,hp⟩
    | true => exact Or.inl (proofs h hp)
  | split v yes no ihy ihn =>
    have extend (b : Bool) (eq : value h v = b) : Holds h ((v,b)::p) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact eq
      · exact hp e he
    cases hv : value h v with
    | false =>
      rcases ihn _ proofs.2 (extend false hv) with r | ⟨q,hq,tq⟩
      · exact Or.inl r
      · exact Or.inr ⟨q,List.mem_append_right _ hq,tq⟩
    | true =>
      rcases ihy _ proofs.1 (extend true hv) with r | ⟨q,hq,tq⟩
      · exact Or.inl r
      · exact Or.inr ⟨q,List.mem_append_left _ hq,tq⟩

def Target (h : Coloring) : Prop := Packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 = true → h 8 9 10 = true → Outcome h

theorem target_mirror (h : Coloring) (k : Target (mirror h)) : Target h := by
  intro hp h67 h78 hl hr
  exact outcome_of_mirror (k (mirror_packet hp) h78 h67 hr hl)

end W40Reflection

namespace W40Ordinal

/-- All calls have n ≤ 15 and k ≤ 5. -/
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => n
  | 2 => n * (n-1) / 2
  | 3 => n * (n-1) * (n-2) / 6
  | 4 => n * (n-1) * (n-2) * (n-3) / 24
  | 5 => n * (n-1) * (n-2) * (n-3) * (n-4) / 120
  | _ => 0

/-- Unrank a lexicographically ordered k-subset of a consecutive interval.
The first point occupies the least significant nibble. Each recursive call
discards the first point of the interval, so there are at most 16 calls. -/
def combination : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _+1, _, 0, _ => 0
  | n+1, p, k+1, i =>
    let withPoint := chooseSmall n k
    if i < withPoint then
      p + (combination n (p+1) k i <<< 4)
    else combination n (p+1) (k+1) (i-withPoint)

/-- For g interior points, a pair contributes 2+2*C(g,2)+g+C(g,3) rows.
The two tables hold cumulative counts by gap, then by left endpoint. -/
def byGap : Nat :=
  0x96a0738056f040102e10203015c00e2008c0052002d0017000b000500020000
def byLeft : Nat :=
  0x2268226622612256223f221221c0213420521ef61cf31a12161110a2096a0000

def boundary (table i : Nat) : Nat := (table >>> (16*i)) % 65536

def segment (table r : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if r < boundary table (i+1) then i else segment table r f (i+1)

def pairRule (r : Nat) : Nat :=
  let a := segment byLeft r 14 0
  let withinLeft := r - boundary byLeft a
  let gap := segment byGap withinLeft 14 0
  let j := withinLeft - boundary byGap gap
  let b := a + gap + 1
  let pack (tag k interior : Nat) :=
    tag + (a <<< 4) + (interior <<< 8) + (b <<< (4*(k+2)))
  if j < 2 then pack (7+j) 0 0 else
    let t := j-2
    let twoCount := 2 * chooseSmall gap 2
    if t < twoCount then
      pack (4+t%2) 2 (combination gap (a+1) 2 (t/2))
    else if t-twoCount < gap then
      pack 3 1 (a+1+(t-twoCount))
    else pack 6 3 (combination gap (a+1) 3 (t-twoCount-gap))

def unit (a b c : Nat) (positive : Bool) : Nat :=
  9 + (a <<< 4) + (b <<< 8) + (c <<< 12) + (positive.toNat <<< 28)

/-- Row index is zero based. The two booleans are the canonical case split. -/
def ruleAt (first second : Bool) (i : Nat) : Nat :=
  if i < 14560 then
    (combination 16 0 4 (i/8) <<< 4) + (((i%8)/2 + 4*(i%2)) <<< 28)
  else if i < 18928 then 1 + (combination 16 0 5 (i-14560) <<< 4)
  else if i < 26936 then 2 + (combination 16 0 6 (i-18928) <<< 4)
  else if i < 35744 then pairRule (i-26936)
  else match i-35744 with
    | 0 => unit 6 7 8 false
    | 1 => unit 7 8 9 false
    | 2 => unit 5 6 7 true
    | 3 => unit 8 9 10 true
    | 4 => unit 12 13 14 first
    | 5 => if first then unit 10 11 12 second else unit 6 9 11 second
    | _ => 0

end W40Ordinal

namespace W40PairCheck
open W40Reflection W40Coloring W40Rules W40Atoms

def nibble (record i : Nat) := (record >>> (4*i)) % 16
def pt (record i : Nat) : W40Coloring.Point :=
  ⟨(record >>> (4*i)) % 16, Nat.mod_lt _ (by decide)⟩

/-- Nibble 0 selects the rule constructor; nibbles 1–6 are its ordered point
arguments. Nibble 7 encodes the packet slot (low two bits), packet polarity
(bit 2), or the unit polarity (bit 0). -/
def fromRecord (record : Nat) : Option Rule :=
  let a := pt record 1
  let b := pt record 2
  let c := pt record 3
  let d := pt record 4
  let e := pt record 5
  let f := pt record 6
  let flag := nibble record 7
  match nibble record 0 with
  | 0 => some (.packet a b c d ⟨flag % 4, Nat.mod_lt _ (by decide)⟩ (flag.testBit 2))
  | 1 => some (.noTrue5 a b c d e)
  | 2 => some (.noFalse6 a b c d e f)
  | 3 => some (.end3True a b c)
  | 4 => some (.end4True a b c d)
  | 5 => some (.end4False a b c d)
  | 6 => some (.end5False a b c d e)
  | 7 => some (.joined44 a b)
  | 8 => some (.joined35 a b)
  | 9 => some (.unit a b c (flag.testBit 0))
  | _ => none

abbrev Lit := Atom × Bool

def row (i : Nat) : Option (List Lit) := do
  let r ← fromRecord (W40Ordinal.ruleAt true true i)
  if r.Valid fixedUnits then some r.clause else none

def remaining (known c : List Lit) :=
  c.filter (fun p => !(known.any fun k => decide (k = (p.1,!p.2))))

def replay (known : List Lit) : List Nat → Bool
  | [] => false
  | i::is =>
    match row i with
    | none => false
    | some c =>
      match remaining known c with
      | [] => true
      | [p] => replay (p::known) is
      | _ => false

def statement (p : Label) : Lit := (.inl p.1, p.2)
def turned (p : Label) : Lit := (.inl (turn p.1), p.2)

def checked (p q : Cube) (steps : List Nat) : Bool :=
  replay (p.map statement ++ q.map turned) steps

private def Consistent (v : Atom → Bool) (known : List Lit) : Prop :=
  ∀ l ∈ known, v l.1 = l.2

private theorem survivor {v : Atom → Bool} {a c : List Lit} (ha : Consistent v a)
    (hc : ∃ l ∈ c, v l.1 = l.2) : ∃ l ∈ remaining a c, v l.1 = l.2 := by
  obtain ⟨⟨x,b⟩, hg, hv⟩ := hc
  refine ⟨(x,b),List.mem_filter.mpr ⟨hg, ?_⟩,hv⟩
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  obtain ⟨k,hk,hval⟩ := List.any_eq_true.mp he
  have kr : k = (x,!b) := of_decide_eq_true hval
  subst k
  have hx := ha _ hk
  change v x = !b at hx
  rw [hv] at hx
  cases b <;> contradiction

private theorem replay_sound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (steps : List Nat) (known : List Lit)
    (hs : Consistent (atomValue h) known) (ok : replay known steps = true) : False := by
  induction steps generalizing known with
  | nil => simp [replay] at ok
  | cons i is ih =>
    cases he : row i with
    | none => simp [replay,he] at ok
    | some c =>
      have modeled : ∃ l ∈ c, atomValue h l.1 = l.2 := by
        unfold row at he
        cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
        | none => simp [hr] at he
        | some r =>
          by_cases hv : r.Valid fixedUnits
          · simp [hr,hv] at he
            subst c
            obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
            exact ⟨l,hl,eq_of_beq hv⟩
          · simp [hr,hv] at he
      obtain ⟨l,hm,hv⟩ := survivor hs modeled
      cases hc : remaining known c with
      | nil => rw [hc] at hm; cases hm
      | cons p ps =>
        cases ps with
        | nil =>
          rw [hc,List.mem_singleton] at hm
          subst l
          apply ih (p::known)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | prev
            · exact hv
            · exact hs x prev
          · simpa [replay,he,hc] using ok
        | cons t ts => simp [replay,he,hc] at ok

theorem outcome {p q : Cube} {steps : List Nat} (ok : checked p q steps = true)
    (h : Coloring) (hp : Packet h) (hu : UnitsHold h fixedUnits)
    (hx : Holds h p) (hy : Holds (mirror h) q) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply replay_sound hp hn hu steps _ _ ok
  intro l hl
  rcases List.mem_append.mp hl with l | l
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
    exact hx e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
    exact hy e he

end W40PairCheck
namespace W40PairData
open W40Reflection W40Coloring W40Rules
def leafWords : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0x1cded5e0049138,1,1,1,1,1,1,1,0x1cde34df7bf138,1,1,0x1cde34db7bd359,1,1,1,1,1,1,1,1,0x39bdabc00977bd138,1,1,1,0x39bdabc80915e1138,0x39bdabc00977be469,0x39bdabc00977be468,1,1,1,1,1,1,1,0x39bc69bef7804b39a,1,1,0x39bc69bef78049359,1,1,0x737b579012ef7af7b136,1,1,0x737b579012ef7de2a027,1,0x737b579012ef7de2868f,0x737b579012ef7de2868e,1,1,1,1,0x737b578012ef7a27224d,1,1,0x737b5790122bc77bd57e,1,1,0x737b5790122bc77be247,0x737b5790122bc77be246,1,1,1,1,1,1,1,0x7378d36def809048c46a,1,1,0x7378d36def809626c469,0x7378d36def809626c468,1,0x7378d36def4d6004b79a,1,1,0x7378d36def4d6004848d,1,1,1,1,1,0xe6f6af2025def5ef08d0247,0xe6f6af2025def5ef08d0246,0xe6f6af2025defbc5404d159,1,0xe6f6af2025def5ef08d2d17,1,1,1,0xe6f6af002489ccd5f7be247,0xe6f6af002489ccd5f7be246,1,1,1,0xe6f6af002489ccd5af36f14,0xe6f6af002489ccd5af34f15,0xe6f6af002489ccd5af34f14,1,1,1,1,1,1,1,1,1,1,0xe6f1a6dbdf012091ef34d57,1,1,0xe6f1a6dbdf012091ef37136,0xe6f1a6fbdf89cde69e29357,0xe6f1a6fbdf89cde69e29356,0xe6f1a6fbdf89cde69e2b157,1,0xe6f1a6dbdf012c4de6f2d57,1,1,1,1,0xe6f1a6dbdf01209188d6f34,0xe6f1a6fbde012ce6c8d37bd,0xe6f1a6fbde012ce6c8d37bc,0xe6f1a6dbde9ac0096f3737b,1,0xe6f1a6fbde012ce6c8d0247,0xe6f1a6fbde012ce6c8d0246,0xe6f1a6fbde0124d61a70ad3,0xe6f1a6fbde0124d61a70ad2,1,0xe6f1a6dbde9ac0090919136,0x1cded5e404bbdebdec4dde2b379,1,1,0xe6f1a6fbde0124d61a72f14,0x1cded5e404bbdebdec4dde28469,0x1cded5e404bbdebdec4dde28468,0x1cded5e404bbdf78a809a2b0269,0x1cded5e404bbdf78a809a2b0268,1,0x1cded5e00491399abef79e2d178,1,1,0x1cded5e404bbdebde11a5a2caf1,0x1cded5e404bbdebde11a5a2caf0,1,1,1,1,1,0x1cded5e00491399ab5e6de2a246,1,0x1cded5e4048af1def55fef7b136,0x1cded5e4048af1def55fef78f15,1,1,0x1cded5e4048af089cab48494f14,0x1cded5e4048af089cab484968ad,1,0x1cded5e4048af089cab4ef7b37b,1,1,1,1,1,0x1cded5e4048af089cab4ef79bdf,1,0x1cde34df7bf139bcddef404a68b,0x1cde34df7bf139bcddef404a68a,0x1cde34db7be024123de6e26e46d,1,0x1cde34db7be024123de69aacd35,1,1,0x1cde34df7bf139bcddef4048248,0x1cde34df7bf139bcd3c562ad159,1,1,0x1cde34db7be02589bcde5aac468,1,1,0x1cde34db7be02589bcde15e1357,0x1cde34db7be02589bcde15e1356,0x1cde34db7be02412311ade6a6d3,0x1cde34db7be02412311ade6a6d2,0x1cde34db7bd358012de6e6f4f15,0x1cde34db7bd358012de6e6f4f14,1,0x1cde34db7bd358012123226e8f0,1,0x39bdabc80977bd7bd89bbc566f0468,0x1cde34df7bc0249ac34e5e2a469,0x1cde34df7bc0249ac34e5e2a468,0x39bdabc0092273357def3c5a2f2d37,1,0x39bdabc0092273357def3c5da6a247,0x39bdabc0092273357def3c5da6a246,0x39bdabc0092273357def3c5da6935b,0x39bdabc0092273357def3c5da6935a,0x39bdabc00977bd1391264d5c8d3179,1,1,0x39bdabc00977bd1391264d5c8d068a,1,0x39bdabc00977bd1391264d588d2f14,0x39bdabc00977bd1391264d588d0f15,0x39bdabc00977bd1391264d588d0f14,0x39bdabc0092273356bcdbc5448e68b,0x39bdabc0092273356bcdbc5448e68a,0x39bdabc80915e3bdeabfdef1e28247,0x39bdabc80915e3bdeabfdef1e28246,0x39bdabc80915e11395690929e2bbdf,0x39bdabc80915e11395690929e2bbde,0x39bdabc80915e3bdeabfdef626eb15,0x39bdabc80915e3bdeabfdef626eb14,0x39bdabc80915e1139569092d159bdf,0x39bdabc80915e1139569092d159bde,1,0x39bc69bef7e27379bbde0091e2e246,0x39bdabc80915e1139569def66f4247,0x39bdabc80915e1139569def66f4246,0x39bc69bef7e27379bbde0091e2cf15,1,1,1,0x39bc69bef7e27379bbde0095e2c247,1,0x39bdabc80915e1139569def37bcf15,0x39bdabc80915e1139569def37bcf14,1,1,0x39bc69b6f7c048247bcd3559a688f1,0x39bc69b6f7c048247bcd3559a688f0,0x39bc69bef7e27379bbde809049359b,0x39bc69bef7e27379bbde809049359a,0x39bc69b6f7c04b1379bcb5588d337d,0x39bc69b6f7c04b1379bcb5588d337c,0x39bc69b6f7c04b1379bc2bc55e79df,0x39bc69b6f7c04b1379bc2bc55e79de,0x39bc69bef7e27379a78ac55a2b0247,0x39bc69bef7e27379a78ac55a2b0246,0x39bc69b6f7c04b1379bc2bc55e4469,0x39bc69b6f7c04b1379bc2bc55e4468,0x39bc69b6f7a6b002424644dd1e2d35,0x39bc69b6f7a6b002424644dd1e2d34,0x737b579012ef7af7b13778acde08d2d15,0x737b579012ef7af7b13778acde08d2d14,0x737b57801244e66afbde78b45e5a6c247,0x737b57801244e66afbde78b45e5a6c246,0x737b578012ef7a27224c9ab91a0d16247,1,0x737b578012ef7a27224c9ab91a62f135b,0x737b578012ef7a27224c9ab91a62f135a,0x737b578012ef7a27224c9ab11a5e2b157,0x737b578012ef7a27224c9ab11a5e2b156,1,0x7378d37defc4e6f377bc0123c5c48f156,0x7378d37defc4e6f377bc012bc5c8d2249,1,0x7378d37defc4e6f377bc0123c59e28d35,0x7378d37defc4e6f377bc0123c59e28d34,0x7378d37defc4e6f377bc012bc5c8d0247,0x7378d37defc4e6f377bc012bc5c8d0246,0x7378d37defc4e6f377bc012bc5848c6ad,1,1,0x7378d36def809048f79b89b91b15e0ad2,0x7378d36def809048f79b89b91b15e2269,1,0xe6f6af0025def44e44993572341a2c48c8cf,0xe6f6af0025def44e44993572341a2c48c8ce,0xe6f1a6fbdf89cde6ef7802478b891e2af17b,0xe6f1a6fbdf89cde6ef7802478b891e2af17a,0xe6f1a6fbdf89cde6ef7802578b91a44919df,0xe6f1a6fbdf89cde6ef7802578b91a44919de,0xe6f1a6dbdf012091ef371372362bc15a77bd,0xe6f1a6dbdf012091ef371372362bc15a77bc,0xe6f1a6fbdf89cde6ef7802578b0918d58027,0xe6f1a6fbdf89cde6ef7802578b0918d58026,0xe6f1a6dbdf012091ef371372362bc44d0249,0xe6f1a6dbdf012091ef371372362bc44d0248]

def fields (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 2^width :: fields width n (w >>> width)

def unpack (width w : Nat) := fields width (w.log2 / width) w

def label (wire : Nat) : W40Reflection.Label :=
  let point (x : Nat) : W40Coloring.Point := ⟨x%16,Nat.mod_lt _ (by decide)⟩
  ((point (wire >>> 9), point (wire >>> 5), point (wire >>> 1)), wire.testBit 0)

def cube (node : Nat) : W40Reflection.Cube :=
  (unpack 13 ((leafWords[node]?).getD 1)).map label

def left (entry : Nat) := entry % 512
def right (entry : Nat) := (entry >>> 9) % 512
end W40PairData

namespace W40ProgramSearch
open W40PairCheck
inductive Plan where
  | leaf
  | split (pivot : Lit) (yes no : Plan)
end W40ProgramSearch
namespace W40NumericSearch
open W40Atoms W40Rules W40Coloring

def tripleRank (a b c : Nat) :=
  560 - (16-a)*(15-a)*(14-a)/6 + ((15-a)*(14-a)/2 - (16-b)*(15-b)/2) + (c-b-1)

def pairRank (a b : Nat) := a*(31-a)/2+(b-a-1)

def aux (a b slot : Nat) := 560+4*pairRank a b+slot

def dense : Atom → Nat
  | .inl (a,b,c) => tripleRank a.val b.val c.val
  | .inr (k,a,b) => aux a.val b.val (match k.val with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 3 | _ => 0)

end W40NumericSearch

namespace W40FullPairs
open W40Coloring W40Rules W40Atoms W40Reflection W40PairData

private def point (n : Nat) : W40Coloring.Point := ⟨n%16,Nat.mod_lt _ (by decide)⟩

def pivotAtom (v : Nat) : Atom :=
  if v < 560 then
    let p := W40Ordinal.combination 16 0 3 v
    color (point p) (point (p>>>4)) (point (p>>>8))
  else
    let x := v-560
    let p := W40Ordinal.combination 16 0 2 (x/4)
    let k : Fin 12 := match x%4 with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 4
    auxiliary k (point p) (point (p>>>4))

def keyPages : Array Nat := #[0x3783cdc0f3683cc80f3003cb40f2b83c8a0f2103c6e0f1a03c620f1383c460f0d03c1e0f,0x5403d4e0f4f83d3c0f4d83d2e0f4b03d2a0f4903d220f4783d1c0f4603d140f4483d100f,0x6d83db20f6b03daa0f6a03da40f6803d9e0f6703d9a0f6583d920f6403d5c0f5603d560f,0x8303e0a0f8203e060f8103de60f7903dd40f7383dca0f7203dc60f7003dbe0f6e83db80f,0x2a05c84171e85c78171d05c6e171885c52171405c46170d05c2e178683e180f8583e140f,0x4b85d2c174905d1a174505d12174405d04174005cfe173f05cc8173105cc2172b85caa17,0x6d85db2176b05d9a176485d90176285d88176085d7c175b85d6c174f85d3c174c85d3017,0x8805e1a178605e16178505e0a178205e02178005dfe177e85df8177d85df4176e85db817,0x34868b41a28868921a22868681a13868341a9285e48179085e40178e85e38178b05e2a17,0x55869501a538694a1a4d8692a1a488691e1a470690e1a40068fe1a3f068de1a37068da1a,0x71069c21a6a869a81a69869a01a678699c1a658698e1a630697c1a5e869681a57069581a,0x8386a061a81069fe1a7c869f01a79869e41a76069d61a74869ce1a73069ca1a72069c61a,0x5708d58235588d00233f88cfc233e88cf4233788cdc233688cd0232408c4e238986a241a,0x8788dfc237c88df0237b88dec237608dd4237308dc4236f88d7c235e88d74235c08d6823,0x2289c84271b89c68271889c4e279388e4c239188e44238f88e3c238d08e32238988e2423,0x4b89d2c274a89d22274789d1c274609d14274489d10273789cda273209cc0272d09cae27,0x6e89db6276b09daa276a09da4276809d96276489d5c275609d56275389d3e274f09d3627,0x1e0a07428148a050288589e14278409e0c278189e04277989dd4277389dca277209dc027,0x7e8a1f8287d8a1f428780a18a28620a182285b8a132284c0a10428310a0aa282a0a07a28,0x400a4fe293f0a4c4292a8a4a8291e8a478291d0a45229908a240288a0a22028808a20028,0x288c49231808a600297f0a5fa297e0a5f6297d0a58a29620a582295f0a532294c0a50429,0x630c57c315e8c56831570c55831558c54a31438c500313f8c4fc31378c4dc31368c4d231,0x370d0da342d0d08a341a0d22631890c5fe317c8c5f031760c5d631748c5cc31710c58e31,0x680d19e34670d19634570d15834558d15034538d14a344d8d12a34488d11e34470d0de34,0x340dc9037838d20634810d1e634790d1d634738d1ca34720d1c634708d1aa346a0d1a634,0x6f0dd7c375d0dd70375a0dd5c37560dd5637400dcfe373f0dcfa373d0dcde37370dcda37,0x8f8de3c378d0de3237898de2437878ddfc377c8ddf0377b8ddec37760ddd437730ddc437,0x5b0e9323a4c0e9043a400e8fe3a3f0e8c43a2a8e8a83a1e8e8783a1d0ea4c37918de4437,0x2a8f0a83c1e8f0783c900ea283a880ea023a800e9fc3a7e0e9f63a7d0e9e03a608e97c3a,0x7f0f1f63c7d0f1e03c628f1883c608f17c3c5b0f1323c4c0f1043c400f0fe3c3f0f0c43c,0x5f0f56c3d4c8f5303d410f5003d3f8f4fc3d310f4aa3d2a0f47a3d908f2403c8a0f2203c,0x37908dc4236908d0422410a423d900f6283d880f5fc3d7d8f5f43d780f58a3d620f5823d,0x73109c4426f9097c425e90974425c10968425710958425590900423f908fc423e908f442,0x9190a44428f90a3c428d10a32428990a244287909fc427c909f0427b909ec4276109d442,0x679159c45659155c45561155045539153645489151e4547114dc452d1148a459390a4c42,0x32120c04883116064581115e44575115ce4572915c84571915bc456a915a84569115a045,0x4492510492b9261a488612216488512210488292208486e121ac48669213e484f1212448,0x4c951305441150c4542a950a8546494590514694514514494510512b9459049461251449,0x9095240548b1522a5488152025480151fa547e151f6547d1518a546215182545b9516c54,0x7d955f455629558855609557c554c95530554115500553f954fc5531154aa55929524854,0x5615d56575295d0e574015cfe573f15cde573715cda573495e025580155fe557e955f855,0x8995e24577f95df2577c15dd8577595dd2577315dc4576395d8c575f15d7a575a15d5c57,0x659695c5a56169565a541694e5a52969365a4a969225a479691c5a37968dc5a36968b45a,0x8396a065a81169e65a79169ce5a72969c85a71969c25a6a969a85a69969a05a679699c5a,0x5f185746140184fe613f184f46175181cc6071181686057181586055980de6037180d060,0x7d989f4627818982625f1896c624c98930624118900623f988fc6231189fc617b985ec61,0x5e99170645a1915c645619156643e990da643419242628a18a20628098a00627f189fa62,0x491a24e649199244648f9923c648d192326489992246487991d86475191cc6471191bc64,0x869a21868859a21468829a208686e9a1b8686d9a1b2686b1a19a684f9a13c684b9a12c68,0x491b5226d479b51c6d451b5126d441b4de6d371b4da6d649a59069461a51469449a51069,0x6d9b5ac6d6a9b5a86d691b5a06d671b5966d649b5906d571b5566d4f9b5366d4b1b52a6d,0x371ba1a6d861b6166d851b60c6d829b6086d819b6046d799b5e46d751b5ce6d719b5be6d,0x669b9966e649b9906e541b94e6e4d9b92e6e4a9b9246e489b91e6e471b9186e451b8de6e,0x379be0c6e819ba046e729b9c86e701b9be6e6e9b9b86e6c9b9aa6e6a1b9a46e681b99e6e,0x679bd9a6f659bd926f641bd5c6f559bd366f4b9bd2a6f491bd226f479bd1c6f461bd146f,0x831be066f811bde66f791bdd46f739bdc66f6f9bdba6f6e1bdb26f6a9bda86f691bda06f,0x829f6087d6d9f5ac7d4f9f53c7d4b1f5247d8e9ea387a6e9e9b87a6c9e99a7a4b9e9247a,0x5b9f96c7e4c9f9307e4b9f9247e469f9147e411f9007e3f9f8fc7e869f6187d859f6147d,0x921fa3a7e8e1fa2c7e8a9f9fe7e6e9f9b87e6c9f99a7e649f9907e629f9887e609f97c7e,0x629fd887f609fd7c7f5b9fd6c7f4c9fd307f4b9fd247f469fd147f411fd007f3f9fe4a7e,0x452010480402024a7f921fe3a7f8e1fe2c7f8a9fdfe7f6e9fdb87f6c9fd9a7f649fd907f,0x7e201ba806e201b28066a0192806420182805f2016e805b20132804c2012e80492011a80,0x60a097c825ba096c824ca0930824120a4a80922023a808e2022c808aa0202807fa01fa80,0x92a0a488290a0a40828b20a2a828820a028280209fe827ea09f8827da09f48262a098882,0x74a21cc88712218e8863221688857221588855a214a8864a1d908746a1d148744a1d1087,0x73225c48963a258c895ea25688957225588955a254a8989a2224887ca21f08876221d688,0x73229c48a63a298c8a5f2297a8a5a2295c8a56229568a52a2a268989225d88975a25d289,0x5f235d68c73231c48c5a2315c8c56231568c89a2a248a7fa29f28a7c229d88a75a29d28a,0x67239968e57239588e55a39508e53a394a8e4da392a8e48a391e8e47239fe8d63a358c8d,0x4aa3d228f47a3e0e8e81239e68e79239d68e73a39ca8e72239c68e70a39a68e682399e8e,0x7223dc68f70a3daa8f6a23da08f67a3d9c8f65a3d5c8f5623d568f5423d4e8f52a3d368f,0x65a45589155a45509153a454a914da452a9148a460e8f81a3de68f7923dd68f73a3dca8f,0x81a46049179a45e49175a45ce9172a45c89171a45c2916aa45a89169a45a09167a459c91,0x8f24a349289a4a249287a49fc927ca49f0927ba49ec9276249bc925f24974925c24a0e91,0x71a55aa956a255a695682559e9567255969557255589555a554a954da552a959324a3e92,0x75259cc9671259bc965c259689657259589655a5a0e9581a56049579a55e49575a55ce95,0x5d25d68975725d589755a5e46969125a3e968f25a329689a5a249687a59f2967c259d896,0x7ea61f6987d261e09860a617c985b26132984c261fc977ba5dec977525dcc977125d7c97,0x80265fc997ea65f6997d265e09960a657c995b265329990a62289888262029880261fc98,0x6a26da49b6826d9e9b6726d969b5726d589b55a6d509b53a6d369b90a662899882660299,0x6f2797a9e5c279689e57279589e8326de69b7926dd49b72a6dc89b71a6dc09b6fa6daa9b,0x5a27d5c9f5627d569f93a7a469e9127a3e9e8f27a349e8ca7a1e9e76279d49e73279c49e,0x64a9590a593a7e469f9127e3e9f8f27e349f8ca7e269f8927e1e9f7527dcc9f5ea7d709f,0x6f29daaa76a29da4a76829d9ea76729d96a75729d58a75429d4ea781a9604a56729596a5,0x6a2a1a4a8682a19ea8672a196a8542a20ca781a9e04a77929dd4a773a9dcaa77229dc6a7,0x6b2adaaab6a2ada0ab65aad92ab572ad58ab55aae0ca881aa204a872aa1c8a86f2a1aaa8,0x6a2b1a0ac65ab192ac572b158ac85aae14ab842ae0cab81aade6ab752adceab6eaadb6ab,0x682b992ae572ba16ac852b210ac832b206ac79ab1d4ac73ab1caac722b1c0ac6b2b1aaac,0x6b2d192b485aba14ae842ba0cae79ab9d4ae73ab9caae722b9c0ae6eab9b6ae6b2b9a4ae,0x802d9feb67ead9f8b67dad9f4b662ad988b65f2d96eb65b2da16b4852d210b46ead1b6b4,0x8b2de20b7802ddfeb77eaddf8b77daddf4b762add88b75f2dd6eb792ada48b68b2da20b6,0x8eaea38ba6eae9b8ba6cae99aba86ae218b885ae214b882ae208b86dae1acb892ade48b7,0x6eaf9b8be6caf99abe64af990be60af97cbe86af618bd85af614bd6daf5acbd64af590bd,0x7e305f6c17d3058ac16230582c192afa48be8eafa38be8b2fa2abe80af9febe7eaf9f8be,0x903122cc48ab1220c480b1200c47eb11f8c47db11f4c462b1188c480b0600c17fb05fac1,0x9231642c5903162cc58ab1620c580b1600c57eb15f8c57db15f4c562b164ac49231242c4,0x75b25d2c973325c4c989b2224c87fb21f2c87c321d8c874b2192c76431d92c66431a4ac5,0x75b2dcecb72b2dc8cb71b2dc2cb6832d9ecb6732d96cb89b2624c97fb25f2c97c325d8c9,0x72339c2ce6ab39a8ce69b39a0ce67b399cce7f335eecd7b3360ecb81b2e04cb79b2de4cb,0x683420ecf81b3e04cf72b3dc8cf70b3daacf6a33da6cf6833d9ecf83b3a06ce81339cace,0x6fb49aad26a349a4d283341e6d079341d4d072b41c8d071b41c0d06fb41aad06a341a4d0,0x72b51c8d471b51c0d46fb51aad46a35206d38134e0cd279b49e4d275349cad272349c0d2,0x76359d4d671359bed68335606d581355cad572355c6d570355bed56ab560cd481b5204d4,0x7f365eed97b3664ed69335a46d69135a3ed68f35a34d68cb5a26d68935a1ed67cb59f0d6,0x7b37246db9136e3edb8f36e32db89b6e24db87b6df2db7c36dd8db7536dccdb7136dbedb,0x8537e0cdf6fb7e0ade82379cade72379c0de7f375eedd7b375d4dd73375c4dd7f371eedc,0x81b8dcae37238e16e28538a10e281b8604e183381e4e075381cee071b821adf8637e16df,0x8339606e581395e4e575395cee572b960ce481b9204e479391d4e473b91cae4723920ce3,0x863b216ec853b20aec823b204eb85baa14ea843aa0cea79ba9d4ea81b9de6e77539dcee7,0x86be218f885be214f882be208f88ebde38f78ebda38f6833ce04f379bce0cf2813ca1aec,0x903ea2cfa8abea20fa80bea00fa7ebe9f8fa7dbe9f4fa86be618f985be614f982be608f9,0x7e3f24afb923ee42fb903ee2cfb8abee20fb80bee00fb7ebedf8fb7dbee4afa923ea42fa,0x8abf620fd80bf600fd7fbf5fafd923f242fc903f22cfc8abf220fc80bf200fc7fbf1fafc,0x8ac02210080c02010092bfe48ff8b3fe2aff80bfdfeff8ebfa38fe92bf642fd903f62cfd,0x934123f048f412350489c12250487c12070381c0a050280c064b00924024300904022d00,0x9142a3f0a8f42a350a8cc2a270a8942a1f0a8341a4d058fc163d058d4162705894161f05,0x894321f0c93c2e4d0b91c2e450b8fc2e3d0b8d42e330b89c2e250b87c2e4f0a9342a470a,0x9045a2d1693c364d0d8fc363d0d8d436270d894361f0d93c324d0c8fc323d0c8d432270c,0x24b2592c92492492c864321924824320904824b169245a4316]
def record (i : Nat) := (((keyPages[i/16]?).getD 0) >>> (18*(i%16))) % 262144
end W40FullPairs
namespace W40GuardedRows
abbrev index := W40NumericSearch.dense
abbrev decode := W40FullPairs.pivotAtom
def given (p q : W40Reflection.Cube) := p.map W40PairCheck.statement ++ q.map W40PairCheck.turned
end W40GuardedRows

namespace W40GuardedRows
open W40Atoms W40Coloring

def ordered : Atom → Bool
  | .inl (a,b,c) => decide (a<b ∧ b<c)
  | .inr (k,a,b) => decide (a<b ∧ (k=1 ∨ k=2 ∨ k=3 ∨ k=4))

private def testTriples (a : Fin 16) : Bool :=
  (List.finRange 16).all fun b => (List.finRange 16).all fun c =>
    decide (a < b → b < c → decode (index (.inl (a,b,c))) = .inl (a,b,c))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem allTriples : ∀ a : Fin 16, testTriples a = true := by decide +kernel

private def testPairs (k : Fin 12) : Bool :=
  (List.finRange 16).all fun a => (List.finRange 16).all fun b =>
    decide (a < b → decode (index (.inr (k,a,b))) = .inr (k,a,b))

private theorem pair1 : testPairs 1 = true := by decide +kernel
private theorem pair2 : testPairs 2 = true := by decide +kernel
private theorem pair3 : testPairs 3 = true := by decide +kernel
private theorem pair4 : testPairs 4 = true := by decide +kernel

theorem inverse {a : Atom} (ok : ordered a = true) : decode (index a) = a := by
  rcases a with ⟨a,b,c⟩|⟨k,a,b⟩
  · obtain ⟨ab,bc⟩ := of_decide_eq_true ok
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (allTriples a) b (List.mem_finRange _)) c (List.mem_finRange _))) ab bc
  · obtain ⟨ab,tag⟩ := of_decide_eq_true ok
    have tested : testPairs k = true := by
      rcases tag with rfl | rfl | rfl | rfl
      · exact pair1
      · exact pair2
      · exact pair3
      · exact pair4
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp tested a (List.mem_finRange _)) b (List.mem_finRange _))) ab

end W40GuardedRows

namespace W40MaskTrie

/-- A positive key `k+1` selects its side by `k % 2` and recurses on `k / 2`. -/
inductive Trie where
  | empty
  | node (value : Nat) (left right : Trie)

def Trie.value : Trie → Nat
  | .empty => 0
  | .node v _ _ => v

def Trie.left : Trie → Trie
  | .empty => .empty
  | .node _ t _ => t

def Trie.right : Trie → Trie
  | .empty => .empty
  | .node _ _ t => t

def get : Trie → Nat → Nat
  | .empty, _ => 0
  | .node val _ _, 0 => val
  | .node _ left right, k+1 =>
    if k%2 = 0 then get left (k/2) else get right (k/2)

/-- Only the path to the requested key is rebuilt. The fuel never limits a public operation. -/
def alterAux (f : Nat → Nat) : Nat → Trie → Nat → Trie
  | 0, t, _ => t
  | _+1, t, 0 => .node (f t.value) t.left t.right
  | n+1, t, k+1 =>
    if k%2 = 0 then .node t.value (alterAux f n t.left (k/2)) t.right
    else .node t.value t.left (alterAux f n t.right (k/2))

def alter (t : Trie) (key : Nat) (f : Nat → Nat) : Trie := alterAux f (key+1) t key
def set (t : Trie) (key value : Nat) : Trie := alter t key (fun _ => value)
def add (t : Trie) (key bits : Nat) : Trie := if bits = 0 then t else alter t key (fun old => old ||| bits)

private theorem get_zero (t : Trie) : get t 0 = t.value := by cases t <;> rfl

private theorem get_succ (t : Trie) (i : Nat) :
    get t (i+1) = if i%2 = 0 then get t.left (i/2) else get t.right (i/2) := by
  cases t with
  | empty => simp [get, Trie.left, Trie.right]
  | node _ _ _ => rfl

private theorem same {f : Nat → Nat} (n : Nat) (t : Trie) (k : Nat) (h : k < n) :
    get (alterAux f n t k) k = f (get t k) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [alterAux,get_zero,Trie.value]
    | succ k =>
      rw [get_succ t]
      by_cases even : k%2 = 0
      · simp only [alterAux,even,if_true,get]
        exact ih t.left (k/2) (by omega)
      · simp only [alterAux,even,if_false,get]
        exact ih t.right (k/2) (by omega)

private theorem other {f : Nat → Nat} (n : Nat) (t : Trie) (k q : Nat) (ne : q ≠ k) :
    get (alterAux f n t k) q = get t q := by
  induction n generalizing t k q with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      cases q with
      | zero => contradiction
      | succ q => simp only [alterAux,get,get_succ t]
    | succ k =>
      cases q with
      | zero =>
        by_cases e : k%2 = 0 <;> simp [alterAux,e,get_zero,Trie.value]
      | succ q =>
        rw [get_succ t]
        by_cases a : k%2 = 0 <;> by_cases b : q%2 = 0 <;> simp only [alterAux,a,b,if_true,if_false,get]
        · exact ih t.left _ _ (by omega)
        · exact ih t.right _ _ (by omega)

theorem get_alter (t : Trie) (k q : Nat) (f : Nat → Nat) :
    get (alter t k f) q = if q = k then f (get t q) else get t q := by
  by_cases eq : q = k
  · subst q
    simpa [alter] using same (f:=f) (k+1) t k (Nat.lt_succ_self _)
  · simpa [alter,eq] using other (f:=f) (k+1) t k q eq

theorem get_set (t : Trie) (k q v : Nat) :
    get (set t k v) q = if q = k then v else get t q := get_alter _ _ _ _

theorem get_add (t : Trie) (k q bits : Nat) :
    get (add t k bits) q = if q = k then get t q ||| bits else get t q := by
  by_cases zero : bits = 0
  · simp [add,zero]
  · simp [add,zero,get_alter]

abbrev Lit := Nat × Bool
def key (l : Lit) := 2*l.1+l.2.toNat

theorem key_injective {p q : Lit} (e : key p = key q) : p = q := by
  obtain ⟨p,x⟩ := p
  obtain ⟨q,y⟩ := q
  cases x <;> cases y <;> simp [key] at e ⊢ <;> omega

def Good (v : Nat → Bool) (world : Nat) (t : Trie) : Prop :=
  ∀ l : Lit, (get t (key l)).testBit world = true → v l.1 = l.2

theorem empty_good (v : Nat → Bool) (world : Nat) : Good v world .empty := by
  intro l bit
  simp [get] at bit

theorem add_good {v : Nat → Bool} {world bits : Nat} {t : Trie} {l : Lit}
    (hg : Good v world t) (ok : bits.testBit world = true → v l.1 = l.2) :
    Good v world (add t (key l) bits) := by
  intro q hq
  rw [get_add] at hq
  by_cases sameKey : key q = key l
  · have eq := key_injective sameKey
    subst q
    simp only [if_true, Nat.testBit_or, Bool.or_eq_true] at hq
    exact hq.elim (hg l) ok
  · exact hg q (by simpa [sameKey] using hq)

end W40MaskTrie

namespace W40PackedBoard
abbrev Lit := Nat × Bool
structure Board where
  width : Nat
  bits : W40MaskTrie.Trie

abbrev key := W40MaskTrie.key
def neg (l : Lit) : Lit := (l.1,!l.2)
def col (b : Board) (l : Lit) := W40MaskTrie.get b.bits (key l)
def put (b : Board) (l : Lit) (rows : Nat) : Board :=
  if rows=0 then b else
  if rows &&& col b l = rows then b else
    ⟨b.width,W40MaskTrie.add b.bits (key l) rows⟩

def Good (v : Nat → Bool) (world : Nat) (b : Board) : Prop := W40MaskTrie.Good v world b.bits

theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (ok : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  unfold put
  split
  next => exact hg
  next =>
    split
    next => exact hg
    next => exact W40MaskTrie.add_good hg ok

def modelsClause (v : Nat → Bool) (c : List Lit) := ∃ l ∈ c, v l.1 = l.2

def intersectFalse (old : Board) (rowMask : Nat) : List Lit → Nat
  | [] => rowMask
  | l :: tail => col old (neg l) &&& intersectFalse old rowMask tail

theorem all_false {v : Nat → Bool} {r u : Nat} {a : Board} (hg : Good v r a)
    (cs : List Lit) (hb : (intersectFalse a u cs).testBit r = true) :
    ∀ l ∈ cs, v l.1 ≠ l.2 := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [intersectFalse, Nat.testBit_and, Bool.and_eq_true] at hb
    intro l hl
    rcases List.mem_cons.mp hl with h | h
    · subst l
      have hx := hg (neg x) hb.1
      rcases x with ⟨i,b⟩
      cases b <;> simp_all [neg]
    · exact ih hb.2 l h

def visit (snapshot : Board) (rowMask : Nat) : List Lit → List Lit → Board → Board
  | _, [], state => state
  | seen, x :: xs, state =>
    let mask := intersectFalse snapshot rowMask (seen ++ xs)
    visit snapshot rowMask (x :: seen) xs (put state x mask)

theorem visit_good {v : Nat → Bool} {r u : Nat} {snapshot : Board}
    (hg : Good v r snapshot) (seen xs : List Lit) (state : Board)
    (hs : Good v r state) (hc : modelsClause v (seen ++ xs)) :
    Good v r (visit snapshot u seen xs state) := by
  induction xs generalizing seen state with
  | nil => exact hs
  | cons x xs ih =>
    have someLit := hc
    obtain ⟨l, hl, hv⟩ := someLit
    have hm : l = x ∨ l ∈ seen ++ xs := by simpa [List.mem_append, or_left_comm, or_assoc] using hl
    apply ih (x :: seen)
    · apply put_good hs
      intro hb
      rcases hm with h | h
      · simpa [← h] using hv
      · exact False.elim (all_false hg _ hb l h hv)
    · refine ⟨l, ?_, hv⟩
      simpa [List.mem_append, or_left_comm, or_assoc] using hl

def sweep (cs : List (List Lit)) (u : Nat) (state : Board) : Board :=
  cs.foldl (fun a c => visit a u [] c a) state

theorem sweep_good {v : Nat → Bool} {r u : Nat} (cs : List (List Lit)) (a : Board)
    (hg : Good v r a) (hf : ∀ c ∈ cs, modelsClause v c) : Good v r (sweep cs u a) := by
  induction cs generalizing a with
  | nil => exact hg
  | cons c cs ih =>
    exact ih _ (visit_good (u := u) hg [] c a hg (hf c (by simp))) (fun d hd => hf d (by simp [hd]))

def conflict (a : Board) (i : Nat) := col a (i, false) &&& col a (i,true)

theorem conflict_clear {v : Nat → Bool} {r : Nat} {a : Board} (hg : Good v r a)
    (i : Nat) : (conflict a i).testBit r = false := by
  cases he : (conflict a i).testBit r with
  | false => rfl
  | true =>
    simp only [conflict, Nat.testBit_and, Bool.and_eq_true] at he
    have h0 := hg (i,false) he.1
    have h1 := hg (i,true) he.2
    simp_all

end W40PackedBoard


namespace W40PackedBoard

inductive Tree where
  | leaf
  | split (k : Nat) (yes no : Tree)

def Tree.count : Tree → Nat
  | .leaf => 1
  | .split _ y n => y.count + n.count

def Tree.row (v : Nat → Bool) : Tree → Nat
  | .leaf => 0
  | .split k y n => if v k then y.row v else y.count + n.row v

theorem Tree.row_lt (t : Tree) (v : Nat → Bool) : t.row v < t.count := by
  induction t with
  | leaf => exact Nat.zero_lt_succ 0
  | split k y n hy hn => cases h : v k <;> simp [row, count, h] <;> omega

def interval (base width : Nat) := (2^width-1) <<< base

theorem interval_bit {base width r : Nat} :
    (interval base width).testBit r = true ↔ base ≤ r ∧ r < base+width := by
  simp only [interval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

def Tree.fill : Tree → Nat → Board → Board
  | .leaf, _, a => a
  | .split k y n, base, a =>
    let state := n.fill (base+y.count) (y.fill base a)
    put (put state (k,true) (interval base y.count)) (k,false) (interval (base+y.count) n.count)

def Allowed (v : Nat → Bool) (t : Tree) (base r : Nat) : Prop :=
  r < base ∨ base+t.count ≤ r ∨ r = base+t.row v

theorem Tree.fill_good (t : Tree) (v : Nat → Bool) (base r : Nat) (a : Board)
    (hg : Good v r a) (ha : Allowed v t base r) : Good v r (t.fill base a) := by
  induction t generalizing base a with
  | leaf => exact hg
  | split k y n iy inn =>
    have hy := y.row_lt v
    have hn := n.row_lt v
    have hl : Allowed v y base r := by
      cases he : v k <;> simp only [Allowed, Tree.count, Tree.row, he, Bool.false_eq_true,
        if_false, if_true] at * <;> omega
    have hr : Allowed v n (base+y.count) r := by
      cases he : v k <;> simp only [Allowed, Tree.count, Tree.row, he, Bool.false_eq_true,
        if_false, if_true] at * <;> omega
    have h1 := iy base a hg hl
    have h2 := inn (base+y.count) (y.fill base a) h1 hr
    have yesOK : (interval base y.count).testBit r = true → v k = true := by
      intro hb
      have hi := interval_bit.mp hb
      cases he : v k with
      | true => rfl
      | false =>
        simp [Allowed, Tree.count, Tree.row, he] at ha
        omega
    have noOK : (interval (base+y.count) n.count).testBit r = true → v k = false := by
      intro hb
      have hi := interval_bit.mp hb
      cases he : v k with
      | false => rfl
      | true =>
        simp [Allowed, Tree.count, Tree.row, he] at ha
        omega
    exact put_good (put_good h2 yesOK) noOK

def seed (t : Tree) (_variables : Nat) := t.fill 0 ⟨t.count,.empty⟩

theorem seed_good (t : Tree) (nvars : Nat) (v : Nat → Bool) :
    Good v (t.row v) (seed t nvars) := by
  apply Tree.fill_good
  · exact W40MaskTrie.empty_good _ _
  · exact Or.inr (Or.inr (by simp))

end W40PackedBoard


namespace W40PackedBoard

def run (cs : List (List Lit)) (u : Nat) : Nat → Board → Board
  | 0, a => a
  | n+1, a => run cs u n (sweep cs u a)

theorem run_good {v : Nat → Bool} {row u : Nat} (cs : List (List Lit)) (n : Nat)
    (a : Board) (hg : Good v row a) (hf : ∀ c ∈ cs, modelsClause v c) :
    Good v row (run cs u n a) := by
  induction n generalizing a with
  | zero => exact hg
  | succ n ih => exact ih _ (sweep_good cs a hg hf)

def conflicts (a : Board) : Nat → Nat
  | 0 => 0
  | n+1 => conflicts a n ||| conflict a n

theorem conflicts_clear {v : Nat → Bool} {row : Nat} {a : Board} (hg : Good v row a)
    (n : Nat) : (conflicts a n).testBit row = false := by
  induction n with
  | zero => simp [conflicts]
  | succ n ih => simp [conflicts, ih, conflict_clear hg]

/-- Simultaneous unit propagation for every path in the certificate tree. -/
def check (t : Tree) (cs : List (List Lit)) (nvars rounds : Nat) : Bool :=
  let u := 2^t.count-1
  (conflicts (run cs u rounds (seed t nvars)) nvars &&& u) == u

theorem check_sound (t : Tree) (cs : List (List Lit)) (nvars rounds : Nat)
    (verified : check t cs nvars rounds = true) (v : Nat → Bool)
    (hf : ∀ c ∈ cs, modelsClause v c) : False := by
  let u := 2^t.count-1
  let a := run cs u rounds (seed t nvars)
  have hg : Good v (t.row v) a := run_good cs rounds _ (seed_good t nvars v) hf
  have h0 := conflicts_clear hg nvars
  have h1 : u.testBit (t.row v) = true := by simpa [u] using t.row_lt v
  have he : (conflicts a nvars &&& u) = u := by
    simpa only [check, a, u, beq_iff_eq] using verified
  have hbit := congrArg (fun s : Nat => s.testBit (t.row v)) he
  simp [Nat.testBit_and, h0, h1] at hbit

end W40PackedBoard


namespace W40SharedWorlds
open W40PackedBoard

structure Region where
  tree : Tree
  units : List Lit

def holds (v : Nat → Bool) (c : Region) := ∀ l ∈ c.units, v l.1 = l.2

def size : List Region → Nat
  | [] => 0
  | c::cs => c.tree.count + size cs

def Fits (v : Nat → Bool) (c : Region) (start row : Nat) :=
  row < start ∨ start+c.tree.count ≤ row ∨ (row=start+c.tree.row v ∧ holds v c)

def AllFit (v : Nat → Bool) (row : Nat) : Nat → List Region → Prop
  | _,[] => True
  | start,c::cs => Fits v c start row ∧ AllFit v row (start+c.tree.count) cs

private theorem before (v : Nat → Bool) (cs : List Region) {row start : Nat} (h : row < start) :
    AllFit v row start cs := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih => exact ⟨Or.inl h,ih (by omega)⟩

private theorem after (v : Nat → Bool) (cs : List Region) {row start : Nat} (h : start+size cs ≤ row) :
    AllFit v row start cs := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih =>
    simp only [size] at h
    exact ⟨Or.inr (Or.inl (by omega)),ih (by omega)⟩

theorem select_world {v : Nat → Bool} {c : Region} (cs : List Region) (hc : c ∈ cs)
    (ok : holds v c) (start : Nat) :
    ∃ row, start ≤ row ∧ row < start+size cs ∧ AllFit v row start cs := by
  induction cs generalizing start with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | contained
    · have bound := c.tree.row_lt v
      refine ⟨start+c.tree.row v, by omega, by simp only [size]; omega, ?_⟩
      exact ⟨Or.inr (Or.inr ⟨rfl,ok⟩),before v ds (by omega)⟩
    · obtain ⟨row,lo,hi,fit⟩ := ih contained (start+d.tree.count)
      exact ⟨row,by omega,by simp only [size]; omega,Or.inr (Or.inl lo),fit⟩

def addUnits (bits : Nat) : List Lit → Board → Board
  | [],b => b
  | l::ls,b => addUnits bits ls (put b l bits)

theorem units_good (ls : List Lit) {v : Nat → Bool} {row bits : Nat} {b : Board}
    (good : Good v row b) (legal : ∀ l ∈ ls, bits.testBit row = true → v l.1 = l.2) :
    Good v row (addUnits bits ls b) := by
  induction ls generalizing b with
  | nil => exact good
  | cons l ls ih =>
    apply ih (put_good good (legal l (List.mem_cons_self ..)))
    exact fun k hk => legal k (List.mem_cons_of_mem _ hk)

def populate : List Region → Nat → Board → Board
  | [],_,b => b
  | c::cs,base,b =>
    let initial := c.tree.fill base b
    populate cs (base+c.tree.count) (addUnits (interval base c.tree.count) c.units initial)

theorem populate_good (cs : List Region) (v : Nat → Bool) (row base : Nat) (b : Board)
    (hg : Good v row b) (legal : AllFit v row base cs) : Good v row (populate cs base b) := by
  induction cs generalizing base b with
  | nil => exact hg
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := legal
    have treeOK : Allowed v c.tree base row := by
      rcases head with h|h|⟨hw,_⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hw)
    apply ih _ _ _ tail
    apply units_good _ (c.tree.fill_good v base row b hg treeOK)
    intro l hl included
    obtain ⟨lo,hi⟩ := interval_bit.mp included
    rcases head with h|h|⟨_,hh⟩
    · omega
    · omega
    · exact hh l hl

def check (cs : List Region) (rows : List (List Lit)) (nvars rounds : Nat) : Bool :=
  let width := size cs
  let mask := 2^width-1
  let b := run rows mask rounds (populate cs 0 ⟨width,.empty⟩)
  (conflicts b nvars &&& mask) == mask

theorem impossible (cs : List Region) (rows : List (List Lit)) (nvars rounds : Nat)
    (ok : check cs rows nvars rounds = true) {v : Nat → Bool} (modeled : ∀ c ∈ rows, modelsClause v c)
    (region : Region) (mem : region ∈ cs) (assign : holds v region) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world cs mem assign 0
  let mask := 2^(size cs)-1
  let b := run rows mask rounds (populate cs 0 ⟨size cs,.empty⟩)
  have empty : Good v r ⟨size cs,.empty⟩ := W40MaskTrie.empty_good _ _
  have good : Good v r b := run_good rows rounds _ (populate_good cs v r 0 _ empty legal) modeled
  have hit : mask.testBit r = true := by simpa [mask] using hi
  have eq : (conflicts b nvars &&& mask) = mask := by simpa only [check,b,mask,beq_iff_eq] using ok
  have bit := congrArg (fun x : Nat => x.testBit r) eq
  simp [Nat.testBit_and,conflicts_clear good nvars,hit] at bit

end W40SharedWorlds
namespace W40SharedGeometry
open W40Coloring W40Rules W40Reflection W40PairCheck W40PairData W40GuardedRows W40PackedBoard W40SharedWorlds
def fallback : List W40PackedBoard.Lit := [(0,false),(0,true)]

theorem fallback_ok (v : Nat → Bool) : modelsClause v fallback := by
  cases h : v 0
  · exact ⟨(0,false),by simp [fallback],h⟩
  · exact ⟨(0,true),by simp [fallback],h⟩

def project (ls : List W40PairCheck.Lit) : List W40PackedBoard.Lit :=
  if ls.all (fun x => ordered x.1) then ls.map (fun x => (index x.1,x.2)) else fallback

theorem project_ok {h : Coloring} {ls : List W40PairCheck.Lit}
    (hc : ∃ l ∈ ls, atomValue h l.1 = l.2) : modelsClause (fun n => atomValue h (decode n)) (project ls) := by
  unfold project
  split
  next ok =>
    obtain ⟨l,hl,hv⟩ := hc
    refine ⟨(index l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    change atomValue h (decode (index l.1))=l.2
    rw [inverse (List.all_eq_true.mp ok l hl)]
    exact hv
  next => exact fallback_ok _

def rule (i : Nat) := match row i with | some ls => project ls | none => fallback
theorem rule_ok {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h fixedUnits)
    (i : Nat) : modelsClause (fun n => atomValue h (decode n)) (rule i) := by
  unfold rule row
  cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
  | none => exact fallback_ok _
  | some r =>
    by_cases hv : r.Valid fixedUnits
    · change modelsClause _ (match (if r.Valid fixedUnits then some r.clause else none) with | some ls => project ls | none => fallback)
      rw [if_pos hv]
      apply project_ok
      obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
      exact ⟨l,hl,eq_of_beq hv⟩
    · change modelsClause _ (match (if r.Valid fixedUnits then some r.clause else none) with | some ls => project ls | none => fallback)
      rw [if_neg hv]
      exact fallback_ok _


def region (p q : Cube) (t : Tree) : Region :=
  ⟨t,((given p q).filter (fun l => ordered l.1)).map (fun l => (index l.1,l.2))⟩

theorem compatible {h : Coloring} {p q : Cube} (t : Tree) (hp : Holds h p) (hq : Holds (mirror h) q) :
    holds (fun n => atomValue h (decode n)) (region p q t) := by
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨belongs,ord⟩ := List.mem_filter.mp hk
  change atomValue h (decode (index k.1)) = k.2
  rw [inverse ord]
  rcases List.mem_append.mp belongs with a | b
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
    exact hp x hx
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp b
    exact hq x hx

theorem target {p q : Cube} {t : Tree} (regions : List Region) (ids : List Nat) (vars rounds : Nat)
    (in_group : region p q t ∈ regions) (ok : W40SharedWorlds.check regions (ids.map rule) vars rounds = true)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro hn
  apply W40SharedWorlds.impossible regions (ids.map rule) vars rounds ok _ _ in_group (compatible t hp hq)
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact rule_ok pk hn (fixedUnits_hold c1 c2 c3 c4) i
end W40SharedGeometry
namespace W40Joint
open W40PackedBoard W40PairData W40FullPairs W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection
private def tape0 : Array Nat := #[2,2,2,2,2,0x222d4837,2,2,0x81b1106e555,2,2,2,2,0x871d,0x222d41af20dc451,2,2,2,2,2,0x8657154432b8aa27f90eb2449,0x81a91544449,2,2]
private def tape1 : Array Nat := #[0x2106a1b5,2,2,2,2,2,2,0x8759,2,0x801af1a291e445a8b3e1a92288cae47701a932b8c543ac8352555,2,2,2,0x20aa231a889a41a9ddc328873a875,2,0x88b51e3422487f916841a0995cf1a22d432b9e340ea319,2,2,0x20d1422d48a21a91e343ac8c4403525a33fc81ad1fe4622837,0x206a431107591fe4622837,0x20c4441b8eb27f9,2,2,2]
private def tape2 : Array Nat := #[2,2,0x81d641b13ba955c0c54f1a835,0x8475,2,0x82618b022d086c47590eb2657,0x8837,0x208b5168436218a81a932b91dc555,0x208f277b089e635,0x823d8b02879,0x8759,2,0x8837106e449,2,2,0x20ff2837,2,2,2,2,2,2,2,0x843ba0dc1a90346960c8b910267fb06a4ca61de50ee114a77941a95441ad]
private def tape3 : Array Nat := #[2,0x218d4449,2,0x8229435243288fa77508f6835,2,0x2223441b8ef67f921c43de98d4705,0x80d68622635,2,2,0x8877,2,0x820dd022635,2,2,2,2,2,0x8035a3c0994c8773fc8c541d748b90d0c35a21d4ca66350eba0ff63aea0dd0ee449,0x8635,0x20ca6635043b98d4ff2449,2,0x2000543b88a52c291ec111a0054089dd4002a1c4835,0x8835,2]
private def tape4 : Array Nat := #[0x2156443b8ab2561055b41b8837408887710ee2ce9d74ff6341,2,0x87ad106e87708773bc8c541e0c813130c8b921dceba21dcca6635,0x2035a3c0994c315062a77902ada1dc1dec4c322e483543b862e3450d68ca6635,0x8315,0x83fc83bca0dd0ee194c8b921dc62a31d106e204c837087741b955467510ee21dceba7fb18a84529fe4ca6635,2,2,0x8031c86a490668d43a823a9a3d06a59d,0x8161489277b20d4555,0x21e0c7a71dd441b90ea779,0x21e047fb223487720d4635,2,0x2106a877035a06da75d1fec036d3c19cdc7fb40091341fec89a8b93298835044d41a9de50ee1a9,2,0x2114a777,2,2,0x8329865321dcef23150106a65343b9de462a7f90877329841aa1dc35a635062a083543b86b4c6a4c1,0x2062a4098ff61ddc986651,2,0x881321dc635,0x80c74ab6877,0x2045da04435223a845c9944aa67fb114a11d4ff6801]
private def tape5 : Array Nat := #[2,0x2156c43a914443b83627fb04510d8875d06c40d88eb28771144ff6229506a341,0x21fec2294f02835,0x20ef67fb0c620324ef64a5106a20d494a877,0x88771172775075d3fd883743b8ca2311,0x88770f4e43b86b4835087711ed06e311,0x2077b229478d26295644528c7487503620ab24c50c750ea775,0x217043410ff2449034131a88927590eb2319,2,2,2,2,0x8343045d3bc81e50ec9dd418d4ca23ba86924790ef2835,0x8315106a21dc7fb194c68263503bda1dceba449,0x831a8892835,0x218d431a9c74229506a449,2,2,0x220d4449,0x8899,2,0x8835,0x8835,0x20e8a835]
private def tape6 : Array Nat := #[0x8835,0x20002835,0x8835,0x8835,0x203153ac8c72835,0x8835,2,2,2,2,0x80ef618d990514a873,2,0x2063a0e8a18b98e4aaa835,2,2,0x81d140012268d041a0906a639,2,2,2,0x8835,0x8835,2,2,2]
private def tape7 : Array Nat := #[0x825891441a08636657,2,2,0x2114c2299904320968436d,2,2,0x8835,0x8581058506a4caa47b,0x80caa0c5cb3e4511a083a2874531c967c8f2735,2,0x8899,2,2,0x2098a098a0c8234918a831531c8d0caaa1954892835,2,0x20e8a835,2,2,0x20ef2651,2,0x80048cae899,2,2,0x8835]
private def tape8 : Array Nat := #[0x81a1906a639,2,2,0x218d4759075922b4b3a655,0x21d641ad07fb3bd8eb22cf859f1dd489a837,2,0x8837,2,2,2,0x8837106e44d,0x220dc759,0x8235046a835,2,0x8555089a655,2,0x841b9554655,0x86531d6443c83ba994ceb27f90eb221e423a9d64ff21a9,0x8063a3ac967c8ad41b99542aa855541a8caa479,2,0x200092ae8f1a20f041e837,2,2,0x85550b3e655]
private def tape9 : Array Nat := #[2,0x2106e3ac9fe41d6506e655,0x87f9106e555,0x823b9ddc11dceee653,0x208373289fe41d6506e6550e3a20dcff2551,0x87591fe4835,0x2214445a906e44d0456a0dc89a791,0x220dc0d1c75941b822d4aba41b9fe4896655,0x2106e7f9,2,2,2,0x2116a655116a3c8906e551,0x822d4caa20dcaa27f9,2,2,2,2,2,2,2,2,2,2]
private def tape10 : Array Nat := #[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
private def tape11 : Array Nat := #[2,2,0x2112a27096fc349,0x2112a27096fc349,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
private def tape12 : Array Nat := #[2,2,0x201d903b222ca0d4116506a36d3fe9ee488d,2,2,2,2,0x2068d1954ca26350e5231922341ce447d04a539c865104529e348fa4a523d955488d31a8c5431a8446967462a3289de411d43bc9ca4b3a167418c87752ce98e425284a51dd4ef22aa994462a71d,2,0x806366910c54ef659d0ef6229447504752be83da69106a427e9c74b3e167c0d48b3e475346859f1a3511a835,0x81dec89234115541a4994c0f881a182cf8d1c89257d38e83a483e24490e121a4868a2249c74ca6835,0x82529c7488d04fd0eea88d252886538e888d00054468d147753288d04240862a219511a3bf906a55103bc92a400a12940d144a925281cf494a1ad031939e801477f2ab9dec6821dec3bd8c54aa283d,2,2,0x203152518764631,0x2035280f11f43a6954c57d,2,0x211e488d01a918c98d401b51b898dc68a0c6400a4468639000a8372234aaa34109020d481b500141a918a8346914431506a506a446954431a8318801a38e8c6a3711a08319801a81111d41a92a8a0f4865,2,0x81a087840d043c27b9068200503c2449000a0f091e45a311d400882248014efa4468551155c00143ba001477d2234aae3152ac831d0efa018f914a77f2a88265063a77f079509a723077400a6352234cae34b0002912477504468014c6a5551a581a09db488d01dd4468014475111a18c831d18d488d2aa8d2d06a78d,2,2,0x2106a06e61af41e883d1c740d6911a6352a895544468e3a1de507a0d1a080f3839cf4eea22343baa0dc89e20dd0ca111a4510d69c743bc835a83d18d438e873d41e863931a8e74aa2653,0x216742ce907a80d0bb2035247b44683bd91ec86538e82279dece5216140d4873d0ab20e74e7a3412c08eca0d891ed07a635]
private def tape13 : Array Nat := #[0x80d6a0f423a88010b0a6392aa871d41e9de420f4ef21c741cf4b0283d06b4aaa635,0x204469c24aaa6310e3a22341a91c74aaa1c7ce166350c62705,2,0x20c6c00241c74636446a0d400582294c6e8390c6c88d41a8c548b2779000a18d8ef2651,2,0x20635228846a08d4c72835,0x20016261a234002d00271d0c7201c84c3062a77918ea0f41ad,0x8446846a08d400d4248e42835,0x800ec01283722341de473a01ca0f4865,2,2,0x888d089a1b9844d005841a83d,0x217640090ff2865001241ea0342194e3a0c74e5206bc18e87291069cf507a635106a000780ec016837036d27e8c548f20c5511a001a18aa00427e83152eca0d46390c7220d50ca88d2aa818a9de43bc862a39d002507a031538e818a9de507a479086538e877941e9554c6a653,2,2,2,2,2,2,0x2089e88d00124469c74168c2d18c7489e113c5a13be841a83d,2,2,0x20ca2203489e57d10e221dc80d1a09674229c1ad1fe48710f4a6310ab23fe868210e27fb043888994069fec6823fe955458122795f503a77d,0x2101a57905d906e231106e20d4a0d418c506a18c43b22ec95fd03a71d04811c34eb2062a57f41a903e22688b2551]
private def tape14 : Array Nat := #[0x206b421c4cf221c4438a29c7f9212498636d0453967c6da0d69ddc0db4e3a130d092839,2,2,0x87a7,0x20b3a81d,2,2,0x887103dd9ba4f4e55720341eec6de7f911d4226800a114e7350f4e3fc913435a311080d43888a706b48710d1462a0c54ff2226820344069fec8a205a54068ff681d2ce8c44afa551,2,0x844d,2,2,0x818d507620ec8ea0ef218d477923ca0ed14a631,0x832883fda03503a03153fda034aa259d,2,0x216740c728a540880d141a9068a0d4801514a63918a80028d1c1a38c5443a914a8112cf888d111a000a1a38c6514a315212431e800518a96750e2311031c9cd410263151068e72004a29487101964e0a20d062e382916408342aa802400588b231544685550cb28a5382909287140e9dd440e80090834afa16140058659106902643a8c54eee6511a288710811111a0250967d14a7a53829dd435204a145290220e0e4a12cf86a50e2315114a1554002914e2aaa1c4705087738287052ab855543885554248d1ceea34108710c6477715543520e6a000a59f452a0448711c1443b88113bb8ab220450e23471a0994422a9134622553,2,0x881d,2,0x2106a0c7434909827fb2a8a07421c4ff6101a001ce3a09828a506325613fd8d041a48ff60d247fb002954503a315,0x21554635,2,0x87fb10e220ec7fb203487132883fd9674aa281d,0x20ca210721304ff64069674aa281d]
private def tape15 : Array Nat := #[0x2107681d,0x87fb001418c894a343,0x80ff200691d423a8d3514a0675318a2950e271d,0x8845,0x8845094a129508a44f,0x877513f441589fa899,0x838e90e2725,0x208a639d,0x81b1,2,0x21944194cef2845,0x2108a311,2,0x2094231504261ba91d4871,0x221644a5,0x847508ea845,2,0x83bc8352475035206a508a06a442286c489e4a5,2,0x847508ea845,0x8873094a44d,0x881d,2,0x8845]
private def tape16 : Array Nat := #[2,0x81a90b021de508a44f,0x221c4779,0x823aa0745d908ea2eca11444f,0x83bca11406a41b103520d881b12ce9de494a44f,0x844f,0x2113c0479433a29463142c83410727452960489e899,2,0x83410475113c682835,2,0x887110e25d90bb28a5,0x8845,0x870b20342a88c6270d,0x85d908353ad8afe1a9038786a4ef284503524a510e244f,0x20e921d2517218dcca63410ca674d,0x81b88f1a895083b3c69d24402883b077741d9d34e92653,2,0x206551b8a204839,2,2,2,0x2107620ec89a749,0x220ec74d,0x88391072235]
private def tape17 : Array Nat := #[2,2,2,0x845d9564345032991e50767fd,2,0x201bb908241c862e117620d38e9944eee4c1,0x20d2411346de321031ea0ece9278d,2,2,0x21076749068a1d24f1a41c845c956441d9d248f63298d0474d,2,0x83c68d143a68eee83b,2,0x847b0e9a6530ca6775,0x820ecf1a1ddcca6555117622546713bb83c68dc4aaa5bd0f1a0dcc78d0088e9222ec7773299072551,0x2063a78d112a2254c7a20147491d34ca6551,0x844d0371226a2e419cc45d90b278d0f1a10b278d1ba8c7419748071e346ea0dd517244d1d34eee83b,0x222a4345068a68d063a42e81e106bf1a58eca1ef43c234719c43389e343a482d086b444a800a0088d2c68e4493bba0ec74d,0x21076775,2,2,0x8347,0x82d491d410725a1107255131a88ea765,0x21dd441c8b8220e45bd10722e09ef4001c3ba000e1dd0b7e0ee804507623c8c548ee635]
private def tape18 : Array Nat := #[0x863920e4475,0x83a6a0ec6530e9a551,0x81d3434541d9544651,0x881111fc23f967472108fa432a29443288653bc913484d081116748fa11f4865426847d212514a16741a91c241c2c3858b0259d06a4e5263510ca394a29445286c4e420c6a3d4836218d514a72906a489a705,0x833a913418d4e428a5023a8c6a84d226884d19d46352aa9ff4213502204529ca4aaa72105572294635394913484d2194c62705,0x20b020db4e3e6350f4e3768aaa06a2875319819644528d4468a2aa9c24c6a705,2,0x200120024ca2229435a21348390c54ffa062a7fd18c91640c4c7fd18c80059e046530c5c1ad0c648b25dd,2,0x83829ffc44d,0x831d026518e8265229509271d04ca839,2,0x21a448a50c64129509a707,2,2,0x8475063a65107290c64b3a167462a167432c86322ce8c54c6a43283948c54ca2721098218d43152144fca13048652294ca2849,2,0x221343189c1443282538c6a84d063521348f23150012240862a129d09a33a8c6a4329554ffa20448a50c643ff8c541c2423c8319094a709328955c4328009035a557394a29462a42698c4e0a31d,0x8328914a213472122945511a19c74033a8c64e425511a19ca47650aa2839,2,2,0x2203422496942b085512aa8b4e1204224955c5a7406a1d42aa82ab902665940680f090ee31510ee0f098c4167501a0ac60b3e57d43a893a63118a9e9c9461d9,0x80c7d14e229c4ca2d08c54229c01244d,2]
private def tape19 : Array Nat := #[0x819dc84d078463518a8170c6da6910c548a52134aa27fd0b86449,2,0x84491554192488d26080f40c7c394818f8efe7212248d04f220c7c114a31f0c54e4213298d4aaa71d04491554e3a84d0aaa1e4455538e909a865,2,0x811d4f1a74d03a6800922c8e6a5d9229489a432800250760d689864591c8509a71d055d41c8e9a107a06a4e9a839226914a581,2,2,0x8317000a651076418b80048014ca20ca618b8024e3a194471d0eca0e48a5,2,0x88a50839226914a31d114a71d,0x8229463a107a63d22950724c1,0x883911348a500048db4839226914a31d114a71d,0x20efa721,2,2,2,0x20c84839001641c9134226a2943fc914a71d114a20d,0x81d3465106b507a11ec1164642001247b116462a5d908b20c540123bf98d426184c11dfcc6a84d38ea1d42ec8c6a18d50ca8a5,0x2114a721114a68d,0x82c288a543b9fe410ea3190028d1c22481ed27e914a653,0x20002916ccaa20f474d000a65541c9df41a34772000a34141e8e9a555107a5510aaa8a5,2,2,0x22294063e00542688fa3fc995400123a69e348b28390b123fc84c5452858941c91340c7c00a4278ff222950ca71d]
private def tape20 : Array Nat := #[2,2,2,2,2,2,0x8371,2,2,2,2,2,2,2,0x211d40c6462a1554ff2651048106da31518c83193289c840e3a39d260907218d462a0d22635073a71d0319115a18c98f48a531a8c54fca109a32a98d4047d3c692b432c9e4438e8c64c6a315229431e8063e63d33a91fc62a18c9f9cca2849,2,2,0x20c5422944529a34039114a084d1b6877434d43a8c54b3a7f9,0x80028b0a18d444906321a91a3914a229444913f4ca67f9,0x8653,2,2,2,2]
private def tape21 : Array Nat := #[0x81e106964469124000a23c8d2cca255500053fc81fe4892002877400143ba8a532b8229511a6570f0831500052ac80052248005452879122341e44ca22294479018b91e4ff24c10028d34aaa5a11a59e341a5808494469fe400a34b3c691d4044900282248014f2234b42688a50784865114a22943c243298d484d034f11d484d08a53c884ca1e450ca6352aa88651e447211a08d2cab271d,2,2,0x857d0d1441a8452a0d468a22643768d1501e7f9,0x88351dec1dd418d4eee63120f513280f,2,0x880f,2,2,0x220d42e085c1432804329734f027ff0074ca67a520f513280f,2,2,2,0x8345229477b068a80f,0x823d8ef61a9,2,0x2229480f,2,2,2,2,2,0x832a82c086a4ef247b,2]
private def tape22 : Array Nat := #[0x88990203cca68a541a9134635,2,0x204469e9513280f,2,2,2,2,2,2,2,0x20aa68a5,0x21132553,2,2,0x2114a551,2,0x88350aa680f,2,0x21a9406a4b02228821a406c48a53949e643525811144d4a395,0x8721,0x203621e643cc86c40be20d88e748a67230e3a7a53958d4a555,0x2114a21a47a50f4a551390955428490ca114a1a924e84529c84ef6775,2,0x213f4705]
private def tape23 : Array Nat := #[2,0x8875,0x215ec6a521a403626a52c28af221346a50d4a0d89ba494e729068a06a5395914489e581,2,0x8479,0x2094a39499643948f4a1ca47a52288e6a145439a8c943548dd26590d486a51214aaa311,2,0x81a486773c881dd463655732b8451043299dc69219dc5a318d9e44219431b3d387750c64aae657452889a31d,2,0x20f4a084f0f321b122999640d69e9489e1a900d89e9435a311,0x2160439487a52c086221a9,0x845308ea394863d114514e88d,0x21dd45550d4a0be21b13748009114a6a51214aaa729018f929c6a51ca82f89e640eca5f1252a1a43909a94e5607210d8a294eee1ddd0920d4a4528005032706c4f4a2294d4a4a539586b4aaa581,0x85d9,0x80029a9400297c420346a9394913435283950d040d880d896450d2212442486c4e466a5084f32a865539080d9a29486501b11ca825286f514a7293529e6435288811a4914489e581,2,0x82f882cea29400a5d90362114a6a51a483560d4a00053cc869265522886a489e659000a0d581ab32c8345113cac2479,0x200ed817c400e47b1a4a294d4a4511cd423c81a091e4fda06c46a51cd43528e6a1bd39484791ca4cb244d03529e648a2581,0x2039aa294d4a17c4bb223c9c844348e526590f32581,0x8228835231103626e9,0x206a435283626e9,2,0x220448a5102242681b14528d4445288a51a2890a062a036218a95fc77f1a883152c083948c541ca462a1b11dfc5813bd88654268d240c5418a960c7293bc8721432a29431938e98d4109a6750e5238f8b023450cea86531a8426832aa13468a58123c81c8509a4528d4443a8315062a84d3be886545288652c08109a31523d9e3423ca1dc23d8f1a2c090ee34538f98d4ff2777,2]
private def tape24 : Array Nat := #[0x21dd443a81e5000a7792294eea1dd000a10ea1dd03ba84d3fc8eea452a12400f43621a8914a03be7910d241a4a2948f603510d24caa87541c803d2294eea581,2,2,0x206821db03b688d05a10ed8f4a22940d8876c0ac23d486c43b67793ba85610d0433a8682721076473a01db3fc87f92d080ed914a7e53baa0fc0d8914a01c748aa446a2bc2194e3a7752d4914a6750ed8e7509278d03b603b683d078d1ce81b1085311650ea84941f82c4a1d40ec8e94e3a3493fc80077400a1b13bc9e04b4a076469206c473a03b23490e748a54249f94eea06c41dd00d88cee2ac8b4e39d0cee2d3839d38ea124f2278d1e94b3a451,2,0x87f906c431d04550d895543710f2206c4076ccb23d2862a0d883d381b8915c1b8876ccb247905c123c863a1b14259e4473a08240ab64c50e3a26286c406c498a7751ca867706c47751314f220e3a3baa14400e4eea79118e9954aae78d073a1dd40d89de41dd4f52209039504c10ac6158c00a1b10ec9dd431d3cc9954aae721,2,2,0x206c40c54191432518a800542686c435a0c5514a78d031a9704f1a36d08a519140d6914a4533c681a90c6a21d48a50d49e346da455,2,2,2,2,0x2213c18e9dd406b4efa1dfc8654278eea319,2,2,0x2036242488b27fb0875114a585390872122943849c14ff6579,0x80d0cf1e1a4a0f43be86ac18a83154268865452884d2ab80db507a3433c781a28c4477d0155462a155444684269674426a23462210ca31145299550761ab3bb9e346924a50e524268865114a2294d4a229493a0e428a54328d2c1e9c8a52194ff21fe4efa114a86531b9ddc4078d4a3bb9ca435271d,0x81e0c6821c8450124ea1d40a0272124e9dd43baa2941e0d14a24e824e849d4529404362779,2,0x8064a12445280c90192452a2e500201923c6a2747e53c998d4213d10208a54409e4cc6a835,0x84008aa21f94f266350c6a0c911021ce44c508813c99544c6a835,2,0x21c7410020c938e967410b20c938e871d228822ece3a0c93f39e4c31e8aa20f1a55118f4f266350e92835]
private def tape25 : Array Nat := #[2,2,2,2,2,2,2,2,0x21c9445c844c98d4eea4c110727fd044c9d2510222e418d48994568db4eea315113612b4e9212b4e4a11d441c9d24446888d31ea26422e511a19d48fe22348b918c83192164216463247f018c9d24216463233a91fcc6a88144d8c54eee651,2,2,0x2035221641a931ca2043a4a26422048990d491d459f,0x80c6a65939296143be9ce43a4a264555,2,2,2,0x211d47ad,0x81a48e92653,0x22204223422b45552a98d1462a803,2,0x21c940029aa408ad1a28d251062ac88ad1684686069642e8aae71d41f9ddc44188ad244848922b507e475062a220cb4203152d19d245bd41f81e3469274908921d2515a2234220ce92349111a1d246925593bba0fc2ac86920b7a85b0c6477741f9d44aae63d10ba456848923a8eea22b40c54eea83f0456968caa223a910241f8d24e3e653,0x855108ad40e8bb200148b2449,0x2194c0d24aaa107e89d018e8c5513a5bd03a7a2740de513a1a49ddd07e2ac955cc7a1dd43493298e925a1,0x841f91d42de883f16f513a227444e8692777107e559089d41f883f2ac8784aae63d083f23a994c749]
private def tape26 : Array Nat := #[0x20aba44c98d400290b644c9944777,0x83bba0041a083414009574000a89d400889d1c7444ea00435a651,2,0x83aea27483901a2a27511a655113a71d,0x82c484568b127490f1a89d42ca0044568f1e883,0x2190488311068ad117222b51063152274775,0x208d411a98d408d4f1a839046a899,0x20c7c859,0x86730e9220fcb1275d,0x211060d4806a4eee1ddcb1288142d9d24216ce921d2435288d,0x883911021069e340044aba041200941e841a0834f1a899,0x83ba862e63500ca64c118a98d46ea0e4a18a93042074401994c62a77507ad06e220d020d40e88013299dd431738e98d510231d,2,2,0x80c6a65318a9dd41e3483d0cea3c6907a89d194c62a4c1,0x20eee3a48986651,2,2,0x820d216c3c6907a1ddc883110685944da2e420fc00922b467531e831d3c6a274190863a22640024f1e45c99c513e227d07a19d50b63a49106589,2,2,0x80ffa40f930489a72508a21144e4a59d,2,0x871d]
private def tape27 : Array Nat := #[2,0x8635,0x855b0eaa44d0eaa59d,0x8635,0x2154438391d423a8aa244d,2,2,2,2,0x21554651,0x83ba8e4a1c9423c8ca60ca672538e87252a891dcaaa59d,2,0x87fd18d41dd48ee31a8aa265301a9035a44932987fd23a8c6a311062259d,0x83770eee2234ca6579,2,0x80d49674555,0x80c74eea392831b1c94ab281d0c6a18d4eaa0c6c65304791c94ca271d0ca639286533aa95448ee555,2,0x21d543aa8e4a775,2,2,0x800904ca32a913c5a1,0x206867550c643aa8e4a1c9463271d,0x22234725]
private def tape28 : Array Nat := #[0x80da9c7418dce4a0ca23a48188a284caa0c6431144d9c74af2849,2,2,2,2,0x81e4435a32b9092651,0x8657035a835,0x864112fa2c68aa2154464141b878d0c8283721c436e3110aa218985510c4d132849,2,2,0x2042586a24590ca28a54388ff2631,0x2226442c818a9de457901b12194af284d16051327e5,0x211d406d4f225810b02849,0x819388f265111d423c8475329865319295e4581,0x8849,0x81ad,0x82588d040d6907a00da2589124ff204328eea18991440368f227f90d687f918d8c74f1a655,0x201b4657,2,0x2229418f506e5a1,0x8424911a581,2,0x20414a234e3a11d471d4528446847539295e4392a2650921b5,0x865711e45810b02849]
private def tape29 : Array Nat := #[2,2,0x22124109a7590f221b519540da84528ca20a144ca124f1a581,0x2114a7a5047d39281ce914a01428a7424a235132871,0x8725,2,2,2,0x81ad059f1b6835a4269c840d6884d1b6888d1c7459d1bca0e40de835a1a34c7a635059d1c74721426835a06b40d69c84130cffa0de48650e744c3440835a0ffa0440969c8872618ffa80d4258db41ad035a84d390967d0760eea63d037a8390c7a41c86b4c6a7fb,0x834683523a691021d3435a1c844408e74e3a555,0x84409c84167cd1a20e4eee39d,0x8639068206a43411cf4982477,2,2,0x20e4223da0a4088f3a68d04ffa3908073a7232ce9ff48a20e427f91a298d43bf87210c622134e428292aa994c1b1,0x873d0ab61a481b50d491ec1b1,0x8881023d910259d3c691443450f1a44086a41a29d3406a4e9a6530ca61b1,0x884d03fd9ea48812278e42635,0x8086441a59d20e431f020d176509a7210e0e07052d2883510218f86312134e42775,0x220e441c98d40f1e83931a8c7c721220418d463e18c4e42775,0x20eee5910aba0824c7a8810ffa77901329ff509271d00092ae82c895742c2882410498f4e9a839,0x831a82350f1a00d41c9102849,0x21c84219c57d38e8c74219cafa15f463e03f297950ce2bea23431f106831f390982477903771c741ffc9860c5c442843299d43173fe9ea4e3a88d0319000944695f437518a9c848f2653088d0e4a4468c649860c7c62e06ee18b80dd441a88d0c7c31738e93040dcc1b981e10dcc88d39295e462a01bb8cb600b44688341068c7c18f8c5ce3a06e620d0c7c3173909fe4ca2777,0x883910723210b120024589240841a78d]
private def tape30 : Array Nat := #[0x821906da020d18a80245d94269c84031511a98c410ca204009063142780058c6631505890b12881318818c8440802c5892be98c462a84f23c9c84ca6775,0x20f5677d031f2ee9c8408ea21931882f291d401df443231941091d401686504326333d5863e17644750e0a18f90923fe9774e426530bca4328efa0ca677d23b863e18ec82103153bf99440048ca24590ca231f111a23a84268c7618f994cbba10ca124e42777,0x2016744ca6772d180994cb62d28ff688d05a10b42219441c88a65a12d299dd11a3c8995507e0e524329144eea315000902d299dd07e5891dd462a44d,2,2,2,2,0x21c84705,2,2,0x20c54849,2,0x211dc721045923b9774705084d22c8aaa45298d4865,0x840083c2341229423a95448650aa2721,2,2,0x2109a452835a551,2,2,0x884d109a0d68aaa15543da341084d1b881e12aa98d40f6847507b500208ea2ae83526913909544865,2,2,2,2]
private def tape31 : Array Nat := #[2,0x800508ae5010a021b10a028810a02661,2,2,2,2,2,0x8315,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0x2140433a83520c945010cea1a94269544813,0x200141df1c7403ba657002a12488d01b10d240d24b0a47b424911a2234f1a581]
private def tape32 : Array Nat := #[2,0x20fd43bc80051de4e7a83d000286c4efa260a234001439d39e91d431c911a71d03ca0c548ee22344469134e3a557,2,2,0x839d0b420ed81ce876cb4a83d156441e8caa111a039d0eca14507a34939a816a509683f22340d0473a5a12ce914422883b271d,2,0x208a244698d43bd877f2c0911a44d111a71d063a002888d035a00381ad3bfa0f4c72000e18ea0f42c09df462a18d42234c6a451058103ca2c086b48a21dfc25298dc0d680050e523bf9294c6e37102269604efa06e21b131c9144ef683d23a8035a3baa03cd1a00148a2475037a3469134188889a88d0c54e3a1a9,2,0x840780ee8d1a77f0c5473d0005000a4c100f284c300280053c6868218e9604e7a3153be86c507a01b1036265523ca0f4003863a3150f7268d062288d0f724512aa8e3a1a9,0x80d8a234002a0f477b0d1a0c5507a001473d2234ef6111a77520f4e3a311,2,2,2,2,2,2,2,2,0x2223480d116436d02be80d6914a36f0dcc71d4069c84c62579,0x20896112c35a88d02aa86ac06bc3564491134efe83d0692036a3410d488493bf911a4a70356035677d31c880d44680d59de43bc86b40d6877931a91e488d253994c044d41e98d494a475,0x827e9c7488d,0x83bc91e444682aa8c7288d3b2823c955488d27e907a71d,0x88650986635,0x821944550456a194b421b10f4e43c91448f2555]
private def tape33 : Array Nat := #[2,2,2,2,0x21cf43b28f4a072931c88651b686a4aa20d0445c9decaae88d,2,0x8651,2,0x206920389de4881,2,2,2,2,0x8635,2,2,2,0x88651e94319086518c954418c8e3a06321a904328c644511888e3a219471f0b3a3190d49124ef6557,2,0x80d4914422a84c50d881a9228990426180dc515a47908f276532888ea311,0x81e9ceca58100de4e7e3ac9ca421944a51bc96044569ded11a311,0x8002800150ca631446807ea007394a234c721d9,2,2]
private def tape34 : Array Nat := #[0x88ad063a1b11172062a8ad06c473a5c10362156511a223486502ad9dfd0ca2090432845c9dec98a79110ca55b0ab22094468e74caa557,2,0x81a2967c2cf86c40d1462a21ec06c48aa67509ca19dc0273a19436211f4cee8b52ce99546824510d4886510ca345102a1a923c9dec1304ef2555,0x845c83f50eca2344328ac265302c28ac265300287ea00de911a5871fa9ca468244d0585394839499d45850b0a0051fa845c88a60de8fd443296048810e7489e22e41b101db0d899d41ce88b906c4114473a6750eda204ef6635,0x80e5273f1d6511a5d90035a7291a8a2340e750ca4a51d64b3e115a0caa3152c083d3a2b458123ca194ef6635,0x80d693042618c7223b86a25d9,0x206a444686a216743520c6489a4fd,0x20801068250944682cf8952142511a72900d0c4fd19285510d04c7288d2aa8341254994ce16631,2,2,0x200142618eb236d0982379,2,2,2,2,2,0x81b10362729,0x81b78af20dbc44906e21b69134c627f9,0x88650aa2729,0x82ab9c940d687294468156435a1a907250d4a194aa67f9,2,0x8400888d06b4e0a709,2,2]
private def tape35 : Array Nat := #[0x844d0ff2635037a100244f08ee22786f4c62341,0x847506750cea86518a833a900243286b48ea7b9,0x880107b90b823dca194e0a0015002315069a0d350ca475,0x88b9,2,0x888d00d69544111a1ad1b898e4ff2631,2,2,2,0x87290f761b6885d3fd800522346330de4e521a9,2,0x88b9,2,0x20de41ad18e403ce6310d691340d686f288d06da318837a311111a345,2,0x2001439d003150d891fc4164469cb435a311,0x21a948b9,0x8035a44d1ca4afa3829a9411348fa8010f7231508011b688b94328e0a475,0x2219406ccd4a085f45d86cc451113462a70511d4801,0x8219457d1a083410637446800522340479446a03c8aa57f1a09ca4ffa068210ca4068d0517288d00050e562aca234ffa1ce960489e7f9,0x21c2c33ba19445c81a906750d49ca443284a12849124ff2311,0x2117206a40d4a00419d50ca1284a120f7288d3829124ff231101ad06da453223486545c8e0a551,0x22194705000501ad22aa234c6201ad3dda19443288650d69c1489a1a9,2]
private def tape36 : Array Nat := #[0x880d,0x206ac729,0x8551077b2a8850939486a41ded0ca557,2,2,0x8005162488d,2,2,2,2,2,0x8779,0x20c72729,0x2035a63506a406d435a0d4865306b45532aa81ad22342aa86a4c6a7290e5244d,0x85a503948014b4a581,0x21124865,2,2,0x2223422e511a45108a2699,0x2031e96a48ea45310ca18e443288652d48c72475229800518e4ef288d,0x822996740de480f1b6911a311,0x206b41554ef63948412311,2,0x21ca42aa818b9554e5277b04a54328e5221947293bd88651ca4aaa88d]
private def tape37 : Array Nat := #[2,2,0x202ce8ef60ec9ca432e81e7130cb3e44d31c88f21dec3171cf400150ca2194ef61dece521ca409864a71ca51721dd22698e511a651,0x8351047922698e477910ca39e88650351394872918a9134c7288d,0x840691dc35106a289d,0x8729,0x22234341101a70b,0x2101a88d,0x847908f67410e8259d,0x2073a779,0x20741156481f1ce88951d048a259d,0x2074108a6114ce8247907411888db41b69e0435259d039d3a09de4345,0x800288a239d01dd3a0912a3110e821d04362557,0x81d0473a779,2,2,0x819cc02286c4b120f0647b098683f2cfa274749,0x2130471d,0x822e5002749,0x889d1d2441e883f44e8ca61304e924790f72589,0x841f8d148b90e92117241e9d2500206b474944e86a463d,0x8803,0x222e441f956411543211ee513a1b1078d3dc833982ad811436283f44e9144749,0x871d]
private def tape38 : Array Nat := #[0x889d1002749,0x883f0f063ba8c4438e9d240d6823c86c40c8c36223c8c4513a63d,0x2197483d11443dc8cba1ee507a1b10f720c540c8c36223ca0fd13a311,0x207b903621ddcce65a941fa274749,2,0x8315,2,0x205d92104e3a345,0x20e3a0e3a1c75082779224a034551,0x8555,0x880d,0x220f42279c74063338e86f489a341,2,2,2,0x204a518aa034551,2,0x20c5432998d440e8c66081f0db4c7a65318a9c745d9,0x2068e1c750822104d1a06a40d1a5d9210468a0d49c7462a80d,0x20001469222484491a2994ce3a57d,0x8779,0x20341081d3469544c6271d,0x2081f0d0436280d,0x20e3a84105d938e88410d48db458106da4209a3421044209c744208c5501a311]
private def tape39 : Array Nat := #[0x81b10caa557,0x2073a59f041271d,0x85d9,0x20d0c349068678f,0x831504a54068d04551,2,2,2,2,2,0x872d,0x802eca1e459d3969c3c68a81d,0x81a886b4212432986e658509fa1a8a0e40dcc6531dc8351426a204c62579,0x203521ad01ad220c62a551,0x222042204b0a47b08750ee909a849,0x821e489a22c831e88af18e489a88141d898281d08ea341,2,0x2035281d089a635,0x2023a9544e5a555,2,2,0x20bb273521e41b780050c650f265901404e5a4a11b6884908b236d06da7352ec994c0cb247b396967418a8001431932c8c54e5a6350aaa1554e5a055540e83879cd4e5a0e6e4a71944348a12470d43c8db4b3e475,0x839a8e5a1a90e5a34901a91cd50f21a4443c9cd468a59f068a70d0d1a2cf868d06920d4a1e4140468a0e6a8490e6a345346967ce5a475,0x8585000a19651021df4e7287508923be83190d48e6a34704408c64352555000a1a38892041c91023491a39df49fa653]
private def tape40 : Array Nat := #[0x20dcc7a71e04116a0dcc03a9e9c77d28092750ea883,0x21124396843c969503a0d2206f4879115a4fd39a9cb4b3e551,0x2076c39d212421246921e94b3a451,2,0x2001472d031540e8aaa0aaa08f655539686c4c6a311,0x20b3a81d,2,0x211dc34b08ea1a5a204002910200141a5a204aaa635,2,0x863107cb1a4507236d11020c44188a20c22b98f48a611341a9114c6da81d0e6a428915a21448ad226839a87640eca2b40eca1451061a44428915a1a4435238105db22b41fd86a470222b4d228831b6862259f,2,2,2,2,0x844a908257d,0x2210418c406a4c628410d695fc420912c551,2,2,0x81b110822aa9c74420884118a84208d048ea44d,2,2,2,2,2]
private def tape41 : Array Nat := #[0x840e8c6671d020746de80138e8c546350c625d9,2,0x2108222580d69a348412a889fa631,2,0x81ad1082035a2bfa1043520afe1a944a913458106330c5423aa10435a311,2,0x20e74420841271d,0x8315,0x21082210462a551,2,0x2210432510822bf8d140d481a9420912c21041a3834742091d468d2be834695f4352551,2,0x203191a08c54551,2,2,2,2,2,2,0x20692799,2,0x810ba32aa16447918a8c6431a862a4a9,0x21e44741,0x80c646ee85103193b3915a1b6994c317]
private def tape42 : Array Nat := #[2,2,2,2,2,2,0x21d045851e44039,2,2,2,0x85511d042a88e8231500762a885510aa274118a9e443a087911a487911d0422547413c88d24892557,0x81d04aae3150aa2094a5513a083a0929462a779,2,2,2,2,0x80ab6338a2ec83d0d6994410022234400956c35a200517259d32892945bd075d15642aca294068212c514a8812ce9294ca222044529294167c6513bc91020c7245296746512529564f22835,0x208a203a889a655109a22940750452835e44d3c99144caa8350ef603a801d494a55500753bc803a95547790da9eec89532b87910f221ad25484a9226a0e441e80ea20f489a849,0x8657106a849,0x206bc83d107a1a90caa044a8e827392638f2a07506ac32a9554b42168515a839107244d0d2208a255505512aa86acef622682d080752ab83567413c980d59e4d12a835,2,2,2,2]
private def tape43 : Array Nat := #[2,2,2,0x80c6418c801488d3bc9dd40aaa7791b88282888d001468a77905050014ef25553ba8d0400283da3ba954400143451ddc682651,0x8083cc6a7e9082931a913418d506a106a5530735083c55318a8dc40dc441a06e6432841e3452ce98d4af2777057f0aae20f23d820d3fc859f0b3e7f920d410ca23d8834b123a68107820f31c96743ba91ec8353fc8c5415fc7f93ba954cc6e01fecc6a3713ba9c7489a653,2,2,0x8861088d252907207840e521ed23c8c543f49dd41fa4eea0fd277518e9294e3a55104469294839062a71d11a831508d4c7201a69a941e5063a82b3ac831910ca4490028a0a3f48ef6341088d2528415911a20ac88d002800541c8d04e3e0692111a7a52528446862a34938f831541c955438f84a504b1252800a41c9c7cab23413bd9ddcaa6651,2,0x883505d920e506a451,0x2111a3b2888d18c8e3a41c818e911a77920e43bc9c7431932882194ef2651031b9de4632328a1e4eea59d,0x8829088d252907207a53ba894a86138e95442a98ef2651,0x20014002a0e488d088d430800518a831541c9ddc41c84a54468d040c548613fc8005156468271d,0x83188d3487121941ff50ce4469072069a88d07f91a6a194e3a475,2,2,2,2,2,0x220d432890260ca2409956506a553,0x80d48b3a80d02408a0a80d27e8d140d48902871062a1a3a26c0d4890283504a138282d2a26d01a2184005155c4308ca27f9050532988610014aaa87120d40028aae383a26c3fd8101a8a121c513270707f9000e4069c1513255720d4ca64098d14682553,0x82ce86a473521c421c4e0e3288c6a553,2,2]
private def tape44 : Array Nat := #[0x82aa871f055738e8d2cb4678d,2,0x8835,0x80d0506a559,0x8835,2,0x201a081a93489e34b027e5,2,2,0x21f943a4844d2ab85811954fca801,0x84468c6a4750446909218c98d4aaa6511a443ba863220f5092063e7e5083d3498aaa20f46320c94ff27773288c54835063242488493bb869107933bb9944c6a1ddc63506910c64b3a0c7c3c98632777063284932898f462a71d,0x841e81634b1284b0834f1a837,0x883d16742234400955c626449,0x21d2416746220d4954406b4b3e3a4871d1944fca078d18a955c7e50fca775074944684750eee3151d24aae10064a504c11006653252818d911e6913bb8caa5573f29c74626449,0x80ec258106a4f1a7e5,0x20ce247b1d643ac8d221a9023d9944ab27f9,0x2107e8490559223c68e41e84c532a85594249e3441e8fca062a86510e221c4d221a4507a0d244790d0462a7e51dd4f1a555062a026291d4c6a38e809024792569e4462a78d252826291d478f0c6400125a33c68e3a0ef4ca631520f509255108653c6878d1a4907a0ec23bb9e34414874d10e241e883f129476121c46921b88d1ceee7913f29124749,0x20caa7e5,0x20e9241e81a29e341d8494a001474d06e23473bb9e44fca449,0x838e83193288eea555,0x818c8e92551,0x8167ceee78d107e2284f1a33a9624749008b241f8d2459f21c45593bba2842629954f1a7e5,0x201cad0ce759203d07a2ae82ae9f950e22124e3a41a9564101a0029a3511a20d4ff2343,0x20803252909271d]
private def tape45 : Array Nat := #[0x201a90d8914e0c82555229c73a635,0x20779194c73a641,2,0x2020446da4539304ca6155c65118cc8110c6611dd0224c1392834111e48130ef239d31aa2641b1,0x218d408a6779229c73a881,2,0x20aaa88102ad9dec89e635,2,0x220d48a521c4849083518a820d20d486122c8116506a11648351068c5514a2184835031941aa294aae11650e200120024e0a45915f422c845908b242486594528834e0a8713ba8446a1c411648a51a29ddcca2553,0x81bb863244695e42044afe0c7c204cafe20d31a80c7c20d105257b45298d4fd206e26350c6a0c6a3150865106831706e231d31a976514a57908651069544eee71d10ca1078b3e41a82c5841e7790c7c8a71fe4eea2234319021942bf9fe4432883caf218ba23514a041aa194082910695e45dd3c09fec1d3cff64774528c74c6e71d111a18c88a720d4c6e10ca3172ec9ddcaa6653,0x20b4a65521d404ca8a511f5102835168432a8b42775,0x887508610d4a7fb2cf839d00d89dec55b3bb955cca21944328a2950ea1a9,0x82ab828e9dec24e955d07a829,0x888d194444686260c44ca2861,0x2229403e514a835,2,0x203c2252863a21d4219c3150824eb24a503c27e93bca29403152aa8784ef60aae77b07fd3ac87593c6a0d494a777,0x20c643fd8ca24a5,0x8229462a8750b3e581,0x81a903620d442ac86a4b02555,0x219441a885590d4859d1dec0d488b22ce80d49564ef639d0d44ca2581,2,0x211341ca4252913435a41a877743aa1cc1a9,0x80ef20f90f4a6590d69fe43fc83d29fe463a655]
private def tape46 : Array Nat := #[2,2,2,0x20d74811223410523f49c1435a7fb0ff6581,0x2036607fd0d48e743512c081ff473a3952ce81b101a891e4cf606d455b0ab678d0d49604ef6579,0x20774414862e338818b9de47520d881b122948613f4808b27e92618ef603950229fa494a23e88612c0a1d4b3e651,0x82ac80029ca46827f90ab20ab28a50028ff644f,2,0x211f41ce967432c811e48fa39508f201144791fa9294ab600e543622f092950c28a5156cb0277b,0x8453960408f61b13bd888d2ec83ffa234b027a5,2,0x20e528291fe43d287293fc994c32986a4194c63244d,2,2,0x836d,2,0x2094231509423fe88ea7f905a5203462a871,2,0x80d3c8aa23a87a711dcff688d,0x87a7,2,2,2,0x87fb0ff6551]
private def tape47 : Array Nat := #[2,2,0x2105683510ca00288aa20d46da88d0781318820ac9868a51e9c6da7fb,0x82c080e1506a5810d49e9420d514a082941a88354469e94b0231108a72c08f4a7fb,0x8432800a639023ba04423a960514a31106220001502645731893043113f49fec31c90ca451,0x210ca7e906b483507e9098686509861ad1c1511a7fb,2,0x877908f2653,0x863121c40028c627f9,2,0x210ea77b11e4653,0x841a8bb28a5,0x81c2506a1ca4bb28a5,0x2057f1e94ff66510446a004b3e1c14ff6551,0x8383906a130c77b06a40d4a29c0d4a0d46da7a507050d484c101ad38382619c1cb4a40086a4f4e7fb,2,0x81ad07592d08aa6749,2,0x80dc4b424790eb223c86e274904329d641ddd1367492ab907a655,2,2,2,2,2]
private def tape48 : Array Nat := #[0x88650d0419d43430d6831941e83ba86a433a8c6cf1a655,0x20caa59d,0x8899,0x222944530ca25a10c820c5464122986412d09d241e3cb4236d035a63d,0x2107a45103bb914cca6749,0x2045322a994c4c50e4a749,2,0x81a49954479,0x21d243a4859f1d24362655,0x8641,0x204793ac9d2455503ac96243c78ce23ac8d243ac914c59f0d683ac9144e92655,0x84791c9423c83412278e92635,0x847d,2,2,2,0x8899229468d,2,0x8057945ca2143928c64e3a31d002420e51722608117200b094a6753d4a144e3a653,2,2,0x217741e108a21df412950a24511a89c74459,0x210a25551a4470503ff8dbc1c1c7ff1b79774f52315,0x83488e9a42883489ffce0a0ffe36f074d1ffc6de5dd18a8ca27a9]
private def tape49 : Array Nat := #[0x87650c6444281df502288518c9c7418e818e9c9ce3a22b5172651,0x88b91a44651094a221d17222e4c6a551,0x81ad22ec5dd167444d,0x2001422ecd22112400a811,0x83d59ffc45c86910d0494a0d0400292041a09a44ffe315,0x80d1cffe4a50bba221cffe8b9,2,2,0x20aa2315,0x210ca1a28d0474d110a000a865204468221946510d04cb27ff04439ffc1d34e0a4088d141a29944cea44903451d343a69a44e0e1a44ffe1022691442874d21d43488e9a42898c41d343521a450227ff18a835a551,2,2,0x81d6514a0eb28a5155c62a77b20d4859,2,2,0x218c4351,0x221cc06b40d698d436a0d487591944aaa226865143a8ee42a88e9e22690ea859,2,2,2,2,0x842d885b40888a21a9,0x8216c1ce50b681111448ea20a462a1b1,2]
private def tape50 : Array Nat := #[2,0x21dec87500d89ded132114a77943b8077945288a541aa165132829226955442c80eb665b1a49e0cef611d4ca61dec2288ef68592278d04163469232c81a09dec89e635,0x217641de4bb28a51604479,0x88351d24871106a0de507a8a503553a490e218e43bd8e1247745286a25d9,2,0x206f25510bc22ab857d44688b238598c422c85530aa688f2044875385901a4fd09fa651,0x222942224bb20739444a1d4222489a835212439c84449ce48a52269a34114e7391b6a16c352475,2,2,2,2,2,2,2,2,2,0x81b8837303b24591774881087d08b237143ca0e509278d,0x2045d88bb11767bd3529e950920811352a124ca62a882a89ca4e3a5550ffe2124cea1d9432b85c1195463284907653ff832a8c646534249544aaa875,0x8212411d46534249ff4aa287510ea691,0x86a50d4a002a124352909203df97c48b93b286328493d28d2418c81a48c6517271d03dc8caa3b286327ff001434b0784cea018e917255f33b84493ff87ff0ffe44900296842ac807846320029ff4caa078c65533a8d25092875,0x2109204fd4089d94d4a68d,2,2,0x216948490d04240868238e9d9416850920c545a13b2a1d41204005424841c8c7a84943a954410a20f08b428752d2907216a4c6a4750b4a001423aa194d22000518a9694aa6721]
private def tape51 : Array Nat := #[0x88650006a124f1a2e0803ba00518a84ca65907991fec3fca12465532880039e347f9087510921dd3c69ee447918a9c8c8ee635,0x219543298c6a18d50ca0e526510e521cd49fa4790d4a24087291a346a542491d4aa2555,0x201ed1a28ca6077448107b458503da2c2a2e4167ce6a3471a195f4329886503da196432c80142248cb21ed3288d043298078473b22e4ef66533be86531a18d1c692639,2,2,2,0x85551df40e52765212ce6a212c7352ec91d439487a523d909263501d94b4233a91ecb020b4647b1d95096875,0x87290eca1b989860048f4a47b0f4a849012941b98f1e8b923d955cffa875,0x2212471d0691004876532a8009425a1d442480c74f1a765063e004a12d0ea475,2,0x83469d943b29a9423d811722ec9d94cb623d91dd0922d0955c1d9458100243b299543b2835a475041d9d9441c8d261a92d08cea47b00d4968c8f63b2a12caae875,0x86510ab21e94ff2635,0x85d9,0x222e431f11d41dfc8ee21919640864e520864e9a84900720ccd45d98ec43218f831d063b043245918e9ca439a818e443272922c91dd096653,0x20b1232b80058f321069e446572ce832ba194e3a1974839083410680106863e65533ca0ec3dc99dcb3a2653c8968d0ea315,2,2,0x831511d4319077b18e994418c839498dc21949021ce8c64b3a10ca59d06320c64b3a63518a87293289c84260862a0c540c6462a8a53f288652294ca2849,2,2,0x20d044a50c7a07848654529c8c102245292048ea43298dc42681e1390868a10921e11c8514a651,2,2,0x880d181a21d4c0d0d480d49c2501a315023a86a423a83527a501204b3a475229435280d3d495f419846e21c2501a32c865b02ac87a50d49c8412748a50d4996462a0892127435265108928a52ab95f42ab8cb60f7a452831524e9c241ea4ac6158514a24e955c0d49e94afa114c2c2996c1124aae57d1a0a03cc62553]
private def tape52 : Array Nat := #[2,2,0x204492a98352721,2,0x2114a3c891245550892432914a08921124e422652194f2204ca6352194aaa71d,2,2,2,2,0x8414a044865179440890ca0c5480d101e18a9052cbd10520c548b2811394994c407880f2194ca657d,2,2,2,2,0x86a507792d2a29c44d,2,2,2,2,2,2,2,2,2]
private def tape53 : Array Nat := #[0x210726510db419542204f4a34532896042ec883932a88391a291ec06c40d8a0e467906a247932a86791954221c8813c6867b41c869206c40d8a0e478d22991ec6821a9,2,0x8881,0x201ad32c83523ca889a839086532c9e34112435a0d0c1a18cb688d06b50720d04f1a319088d0cb21ad41c8f1a075,2,2,0x21e4464507ad0d8864518a81b122a883d01bc8c4431531c968cf2245309924408f2236d,0x22204440914c345,2,0x219e4440a054001462e3d681d9483918b86b4cae034686b502a18a995d102555,2,0x2018a91ec35a451,2,2,2,2,2,2,2,2,2,2,0x8867220444092b42529c84256911a03f292b462a88d2205076390871d062a4a512b438e841c831544083153a68c6c94a7931c84aaa777,2]
private def tape54 : Array Nat := #[2,2,2,0x88650efa22c8b1216243b216241d91a281e10d1c88d17640ec9164176445941c9624eee451,0x22204865110243292b4319095a1a084a718c9f9418c894a721041c888f3fc8692111a1a28cb2002929c63274d055b107631b252883912946920ab683b111e2ac82ada23507631b0d24001c1f94ab60028c6c6928812569e4c6820c64e42777,2,2,0x212045a1090238e9d34000a73d078471d23a886531c81e104813c698f4c6a55108ea0014aa6721,0x818aa13431e818a83153a69c8c8ee63516f4083d18a91dce9a839,0x2109a7210e42555,0x21df4169511a343068600141ed2cf8d141a198ec065b0f688651a180cb65850f695f4b3e34544684468d1434331d907a84d,0x8228835257d00051a081a9000a1a3912509e721,2,2,2,2,2,0x831922343bb88ea6351a4418f4319252877d0c7a3190efa4ad3bb8c540efe3193bb84894408c6a07e540f8eee18f431e91e4c6a59d18a83ba84753bc80c64ef277518a8c74e4271d,2,2,2,0x220e43a688392af80051d34078494a55f44095643908ab200140029c845593fe9c740c6400a25284a542680051a3471d2234ffa00053a69574ff2343,0x820f4e4a22c84469c94ff67fd03189ffc1a791d511a07253ff869e47543281a79ffc318a2043ff98f4e4271d,2]
private def tape55 : Array Nat := #[2,0x84811d34000a73d078471d23a886531c81e10014001490263d31a954431e88ea721,0x87750eea63d10ca03194329f943153baa1340068b8209948ee062a3a691dcc7a635,0x2213439082134e9a72120e4c6255110722134e42475,0x84269554390800a10ca47920e418e484d3a69c84c62551107209022cf8c74240a134e42475,0x207ff38888810d48c540d4868a06a47214268002967c0c54b3a1a911442d3859d0d498cc08292ce86a4c6601ed32d8eec4511a2a134ffe57d11060ffe19dc0052aa859d0d495f42ab83520aaa155d09a3410aaa345084d18a86a49420d040b4e3431a3865b128459d0d480050d1c89284f3ff9c84c62553,2,2,2,0x82d08168435a2288d046361e94cae31d,0x80d486d409ca3d2849d4149ca435a57d06820d0435a0d041ad3fc994c3948ca644d,0x201a90d887292be8b3a226903a34107f92204f4a1974035a65d0e7e3133fe9c1c06b4cba226a204c62116a7f90ff231140e873f116a3fda20432e865d0cba7f910ca22d47fb40e8a123412cf913c1102318967c31884790865116a881318967ce523250d49544aaa653,2,0x874d,2,2,2,2,0x20b121134892749045c80d698f4e921a93dc9554107644d2248aaa2de92b445c86713a4895a113c113c74d1a29d2445c8f7a3a4895a1a91dd48921d24aaa78d,2,0x82c49d240e948390d88420863d18883dc8c4c35a83b035a74923c86a42c4883b100e06b4c7a10761ad3a491e435278d,0x8210431141d8e921a90b12201c35278d,2,0x203623a511e445c913a0d89e3422e4eee22e41b12ad863a5570aae0c5431d155d0727fd]
private def tape56 : Array Nat := #[2,0x80d8a16c2288005160489a455,2,0x858901ee50760d691e4b1267704792c4a10431f835a11e4b1274908a6001406c5086003a0ecce60014e921d24f7a114474903623a51a086a44038e923a687bd19dcb1220ec1d248a21d24100a005229913c6823a691ec35278d,0x211ec77d022e44510ed99d489e635,0x2201c7491d343de8cee589,2,2,2,0x83f29d3403623f292951021e441b12bd8d1415ed1021a38e12721,0x81a49d341b5,2,0x84c5195c0d24e9a319,2,2,2,2,0x831d063a6a91de4433895a18e82194ab64ad354831d15642568e74fca84d,0x2000e10ce11027f52c486ccb3a74d06922c4879103953c8977cb3a06c40d9962459d1ce9f9426080053f2858308651ca8b027e52529134098274d11020d88440836259d425913c7f2384873a721,2,2,2,2,2]
private def tape57 : Array Nat := #[2,2,0x20d1a10ea72118e507677d,0x2117218ece9e166a74f2a99e9439a91341dca1241d34c72875,0x2130c20f4ff2725,0x834706bd1ce868a1fe44c30e3e88d1dfc8a6839109a0b023908de4efe68d0e52346868d0b06160c212cd262c196944530d49dfd076071f41d96040e7484d109a8b944286a4442883b220509a45343a8d4a8a5,2,2,2,2,2,2,0x22234394884d06f277f3909a341dfd0ea21d4c728a5,0x88a5,0x208b9452909a1c84037a8393948b0a16151728a51bc88a53fd8260907a4528d4468a70b,0x203130d48581114c71d2234efa875062268d04529c84390a1d4b021144114d0ea3468de4efa83b,2,2,2,2,0x221d42234775452831c8ffe4a104fd3fc9ddd0ea631,0x83a68c943bb864a1ddc07493949d3d0961e948493bb8c9514a639,0x80ec8324098645298c4ffe455063d40682034c6286545287ff0b3d10ce1db03b26313ffa2948ae721,2]
private def tape58 : Array Nat := #[0x2114e7a5114a77d02194c728a722882194c627e508a73188014086531ca29c4538014c6218c50727770ec870f1de40ed83ca43298f40028c7a000543280fe400e72931e87643be9de514a6310c62001422980de98f4e5247531c863d0c7a5a54539ddce4288d,2,2,2,2,2,2,2,0x8414901a63904529ca409428814069ffd11a2294ff2631,0x2129483d109a076c902170484d3ba9c84169d0ca169ce0a18f47052134e427ff080d06f43888764e0a1c14b4a00147753fe81ca41d91d34e423829dd405a73188014318a0442074e0a1d9037a4328c6280f3909ffd0ea8a5,0x87ff063100280028fe443a91d4e420014240a034ffe1d910ea129428488ea22887640ee81bd063f076d0960ee801c8a23829c842848451076c0ed86f48ea7ff3ba967c04750ec86f4eea8a5,2,2,2,2,2,0x80d481a91d250ba36d10ba22e46da78d06da1e3436d45c914c74d,2,2,2,2,2,0x871d,0x878d035274d]
private def tape59 : Array Nat := #[2,2,2,2,2,2,0x83d486b4479,2,2,0x221343d59ffc0d683949eac1ca4f5621346e21ad38e872101ad41c88390d8806b473a78d0774e9a7773fe81ad167c000539086b4b3e06b4f5671d01ad3d59ca41ce800050d691449028393bb839f38e9ff4626479,0x80c4509a0982645000a00143468b4284d1154c7a1b99ff435a4530352114cf1a36d,2,2,2,2,2,2,0x20319216400a88100014e3a1c7441a6512be82c295f4005020d31aa165102345,0x865110b218a8ca27291c742ec85d932883288e3a77942ca20422c88590c54635047918a8b0a3829c740c542be823c98c457d18a9784446844695fc00a18d462a85938ea204ca6775,0x8063285932898d42c29c741a28315328865142ca20418c903e18d418a83152c28e0a71d0116457f1a298c400a02bf91e4c6267518a863542ca204ca6775,2,0x20dc4859041a6510ca257d,0x8063e26523fa2043929dd43ba96843bc8b4222044408994cae835,0x202c29c7468a0dc400250b23454408ca257d]
private def tape60 : Array Nat := #[0x87790002a16494a0ffa0053bca204775,0x2000a739,0x8775,0x201e141e911a7f9,0x20e3a44090b23150d5218a818a9ce4e3a04a5090231938e818e400518c9c9462a77944081204315282a204eea59d031938e842c8c6510220e4328819443289ce442c8c6462a8393bb9de4194462a0c64e4a21642408ca277907591944ef21c9442c9dece3a3150ef21e13bba204b3a635,2,0x81a912048591c7424090b218aa20403150d49ce4e3a048118c800706390d4800a31918a9c9510259d,0x20d040d4800516143470f6a20477b01a193f40d4a204e3a1c7468a835069222043da069271d13f506a653,2,2,0x2077f0c6255525096941964aaa15fc2bf8c542d383c20784cb26311e9c9461d9,0x20efa653024e9eacca631902ab9414b3e34107f901a92828c54240914485904810c54a0a59d44095441ea418c83451a0994401a09414ca2319440967462a635,2,0x220e41414682881031c9c7438e86a462a2408505090218a9145102551018c86a4e3a44098d4000d001462a8812a88c6a859,0x20e7271d031918aa20418c890277506321de5102859103a0c6462a20e40c640d0462a8393bb9de4ca20c54328862a18c9c9442c86513bc83289de43bd877b1a09c7462a0f09ddd102635,0x2062a859031918a840e9944682635,0x886d03ba43698dc002885931ba2044408d0415446862529fec777,0x8315018c4632315062a85938ea2041a0818c8d0439283430c6400387251a1834318c8ca271d18a9dd5102635,2,2,2,2,2,2]
private def tape61 : Array Nat := #[2,2,0x87f90851077d3c890a21d93f29dd4081d042ca0743b67e71d296a41d2a2343a499dd10239d111a0ec88510d2444084594288e74fca07912d2a204b3a451,2,0x83bf877f03621d283a480050d886b41d441b142d80053f2956cefe35480053c8960459f42881ad155c10b63d683d5800523c86b43b2000a062a23c83152c4801d0a21ad3c89604ffa2004002894a7fd0ffa8ad2aba204eee1a9,0x81ce967c2234efe1dfc1ce888d3bf86b4c7a0851207c88d3be8e74001400144165a72508c44b3e881,0x20e4a2350000a5a5392915423a8c44d1a1c9425286220053ff914c2c0806c4b4a5810d482529ffc207d1028ad2298db41006455227863111d41c14002913cf5a4513928881088322891d4ffa0e0440f889a41ca20c200c352207d15a063a80310061a92269ffc6da59f,0x81ad042d8c7435a88d0e041b6885910b2188914c739022986a4d7236d0c5507677710b210b277520e489a59f,2,2,0x2207421650721ddd1027f90e3a2165102581,2,2,2,2,2,2,0x88ad11d422b4e72039da1248b257d18a90a2631,2,0x8115a739318a14c45690a2044b280a14cc62553,2,2,2,0x87c921442090e5a635]
private def tape62 : Array Nat := #[0x208ea853,0x8347115a27288ea1a2a14c27290a2553,2,0x808ea10964753489ce4c6285301a925080c6a44b1a3831a912c2258d1d15a5dd0c6a45686a50a6553,2,2,0x8207515a3829a4442499d4207515a382914485118f445688ad0e0a6910d4862236d,2,0x2115a553,0x8553,0x20e3a1294881063a10a239d106831d0c6a1ad3bb910671d40e8c5444083bba2041ffd00244195540c74ca22aa98d44008884e3a110671d11020ea22ab92948813be83a892948813288401806ea20d2ada00469131a85d93bba14407250dd500285131a82529964ca25570c6a88338ea07462a371,2,2,2,2,2,2,0x841e907205853ad8b42106a0e489a16247750ff238e83fc86ea83913282650b4a65944082652164eea1c9485916843ba8b4267532a913cf1a875,2,2,2,2,0x8779204c40988133bc8c32885,2]
private def tape63 : Array Nat := #[2,2,2,2,0x218ec22050b220e462a110220e462a31d9204aa2779,2,0x8739055d40983b69cecc723410d2231c9dec4098ef6551,0x203b284d0f220c72475427884f18a81cec31a8c5c3b2791213c692343,0x203c207850ba08590f090ba73941c8b423490e721684692475,0x21a3421343aea294d1a3411dec551,0x222944528d1a31501e31d7509a1d743ae9a3514a1d749023411dec1b35022551,2,0x2033a9294d22240a134777,2,2,2,2,2,0x20986551032098d4aa2777,2,2,0x834b10e2115c78d2d0a13418e8be2062e7914269dd40c5c84f1de4eea71d,0x20859438909a551088d094a71d084f18a842688d50e26352a88c82777,0x20ff6110a10b60051a19ffc000a89d08591dc913a3414409fec4089ddcc6a559]
private def tape64 : Array Nat := #[0x86930cea71d071d1d7494a7f907720cea6910eba348929509a8710eba34887f9114a85942788b234306cd42688b255110222044d4a1544aba777,2,2,0x881d081d41e9ddc635,0x2200483908833d69f940aaa81d41e9ddc635,0x801c80146510fd25510fd200053f4a19496219444b1069e3208aa63289fa4896315,0x822c8408877600706320039fa4eb24a5,0x8258865112c50ca19042588258a184039328954cfd24a5,0x204751944c6a481,0x80390fd28610c5c59d,0x8001c6823151fe41a541dd83bb07763fc929455b3f48d0462a759,0x83bb,0x2176420a4b4234102ec8d04b0278d,0x833891ec1a91d6406752ad91ecca27f9,0x206960d2cfd255b03151a68d0c219c433956c2ad80147930ab688d1a58001462e791000523ca234686835015842b099d511a341000a32890ea2194e3a5553c8800150ce44686820d0506e43881e10c820ee911a34686511a083288d043c200050d04aaa4a541b9c7ceb2635008f288d1a1a0d4ca238e8d2cb4678d,0x8559,0x887105d901b9878507a77b22883ac9e348b2835,0x8559155475902ab83c69ded06a38e9944ab21de44328ef638e99443288c64eb27f9,0x83fc841e920465508ea3fca0dce3e635,0x833a833b8b4a655227899416a4cee226832a913cf228750009168442204ca77911f4f1a835,0x82ac83ac9294aba835000a4468d1a343,0x8459,2,0x87f901a9041486ac22947811a983568373fc9ddc89e78d]
private def tape65 : Array Nat := #[0x8725,0x201cea2348a53baa0dc41a91344468e4a849,0x8229420448292ada23507e837,0x2048116143513c683c88d4506e1a90f0206a41a99e0514a44f089e849,0x8426913c00053bd858d38e9d642c68d4489e39d0e4a226a124653,0x2223439480aba75920f46a6229488d38ea0dcab21c9455942482ae9d6489a581,0x208fa0eb234103ac8d0455d0d49fe4cae06826570e9a06a514a229415841a88d041a0a29435247932ba1cd13278d,2,2,2,2,2,0x868d,0x8221c3713d4865b40798e4407a2041ce488145c88b900488b910c901a4750cb618d843220a4414a20432d9ee422047b945c871132d8c6cbca000491651020024ffa10c806de7fd31e831e8db510257d23b865300123174079c1ce16631,0x2020d3be8e9a1df4432208463e7290117220d3fe8f56477117222e4c7a21906421068c7d11a653,0x2219443280120e525a50ef28652278b42315,0x881d,2,2,2,0x840ea16c631,0x8631,2,2]
private def tape66 : Array Nat := #[2,0x219443289cc459d0ab25550aaa19442ac955503a705,0x2114a88d0ff67a507fb3d28afa5510194421ccca2875196ce12386a234afa0aaa06ac2aa994c5513aca2340aaa70b3ac87592a890227f938398c480d,2,2,0x81e9d03a00054529fecc621a9,2,2,0x8631,0x221641bac8a532c9fec2284216c43886b514a7093fd91d4408832d9c250b62be870d1a8842c8d441a881a891d465942d9fece0e631,0x21c34036206c4ca28110167cdd681d081f37586c406c481f44686828750d680d2c80d3288d04e1685b2be9092216c32881a6a294651226868642c9fece0e631,0x82034452909270d3fd8014002a18445081b1216c8492be857d38482ab82ab913c362089e55742d956c42c9fece0e631,0x8707,0x20ff6707,0x20bba4528afa85910b66311fe422341ad01ad42481ad035a8493848386870d0d69c247a54528450a0347090e1285b2124afa7fb382842d91540005452a23435a113c37942c9fecc621a9,2,2,0x80d48d22117222988b9114c3621a9446a294849,0x843298f41dfc219400531e96a48ea453,0x200c5513e5812aa8784452868d06b47bb20f4aaa4a5,2,0x847906da4a51df4000a47b036203820050d4886500140028d148f64a54528229c8a2114e229c8a21b10d481a93dd9294b02635,2,2]
private def tape67 : Array Nat := #[2,2,2,0x84a5,2,0x2117241c8739221d13208b9443a234d1a8a5,0x88990432a235132631,0x222641dfc7ea88d,0x2089943384773dc9ff4351018a8afa36f44c8ffe1ffc6a21bc98c40432a23514a475318862a80d,0x822e470d407845c8e1a80f1a4a294452a12444d,0x220f447518c4226907a111a44d20f4aaa57d117223a910211d4f7200d8886545ca234f76227c8212aa907a0fd4555088d1554e52176510244d38595f4c6280f,0x211d4631107a073d446913483d2aa95f422ec7b9045c88b900281db40e881d39ea23455520f513a110e1cf4ca23f5039e9944e5244d38595f4c6280f,0x81eec434a0050ca1b1223c432911e5d9,0x85d91072037906b4e52839107239498f4c6211dc4469c34bb21cf426197651328a5,0x83450d1a709039e800a88d346907a176411723792ec8d1a1a922695f4440868a01ad44e9a343453dc87b9088d3dc8db422e411340029cf511a68d0d485d9089a0014d1a1a94409c2cafa80f,2,0x870900d69a3512227e822e4eee27ea23501e1eec4fd3849764346a2040d484fd22c84fd0c4501e13f40d14c62311384844693f419444fd0d68035244699449fa1ad39ca03c111a8833dd83dd93f4036218e493a12751727bb13f511a2234cbe1a29ddcc627092ec954c0bb2319954ce1283d,0x8725,0x886503b2005,0x810486c43a1,0x218d45810219c1ad425a2942c0914a66698d4c6280d,0x81b106ac1a5834b0028007000e34b32a8b0206c40028b0a78d000722c86962c2914489e1e3468a0caa18e8d542289614356739,2,0x20ab21ca42bf80146828a50002a19514a22950922ac913c0d048f2899]
private def tape68 : Array Nat := #[0x872901ad394994c1a90392994c63244d,0x2101a2ce9544651,0x2229480f1304063345286b501a1e04b521a9,2,0x21dfc3ad,0x20dd458103512c09ffc6668b0280d,2,2,0x220e439d,2,2,2,2,2,2,0x82c48d1410920d4445941e9144195d11a424884922c96150728a5,0x8446888d2ab994489d09520cae4a9111a18e955c195d11a44a8c64ca2849078d111a3193289c84779,0x2109241e9dfc3be877d424884941e9c9441e8424a0f4902635,0x807846922ac8559002834915643ca831d1e5c0052ad83c288d0b420c7400522e511a7910e7a22e47b900147bd44681baa2343c278d069202629e54eca000a88d2ada29494a1294001494a156c3c28a53c69c8509e341,0x20d1a31500029a3c84b39ea0f41a343469d9494a000a84b0e7a34890963bc956507a1de509a341,0x207764468e428a50e421b540daa0d3d07a4754329c8514a725,0x82a99c44035a0072a9868e15443e21c442ce83e2207468e3bc95f42bf81f131a954cca68a5,2,0x800149026390c72849000518e509283d1092212445c85a1424920511a0e7e8491a0954c2d091d4002831e98d4aa21a0a13422743c231a844e878431e90ca23aa0f425298d4f5a721]
private def tape69 : Array Nat := #[0x80c54e52721001a32a800d0caa63941e841e995441e883d23c8c5478d062a73d062e1e64315062e78d41e9c842d081dd18aa1348ee635,0x88a5,0x827e801dd03ba1ed1a3517257d08b93468d1d11a3431124c768a5068e0014002868e3432aa914a83d,0x2109223a95f441e88ea01a9346a2341a3888d34691d4afa71d033c8d04c6a0e7a4fd00051cf468255538e8e12553,0x847501a941e834695f48ea71d034513f441e8005000a6391a09554e3a553,2,2,2,2,2,2,2,0x2001477b,0x212940ffa2652608865129ce4a88d0c72063943293f511a31a994c432833b970443c955425388ad19d513222b44329c944a52aa9c74c6a77b,0x21de41a3511a89908831c95132865031d031d393a20c23a9c7d132635,0x8113a223c4a721944328c64e4a7fd1a09c742e086921564cee001444943c83c219d443c83ca8994cea4a511722194cea156494e7fd38e8432956501a77b,0x20784879,2,2,0x800515442408aa2002a2b445688ea71d10ca22b41e144c8005115a18aa264aa6721,0x221941a6818ca2748ea4a718d4432887910ca0c74aa25c110ca099c86508f2132a2648792529c74c6a77b0ef673d,0x218e477b086518d511a219431c84fd446839e8481219463289d23a9544ca604754329544ef6729,0x82194b3e73d113a1ed1d3439e859f44e8315062a6532274b0a3430194ce7a57d1a2845c83ba3bb12042ce8d1c2234446967468e585203468677900050e6a1dec219477b2c29cfc2c28014b3e89d006b41dfc72945c96143bb13f477b446967d13a1ed2be81ed2034ca61a18779003a653044908650784b3e03bb45c967c00a88d3bc84328eec80d3298d0468e639,0x2088132d9e9443c8012475086410ca074220422e511a6ed0dc444691d501e7f90f721ee4636446840e996432c8c6400247a5446857918d8579440903a5e5382870d10c84468002511a1b695f48ee00e52043272945ca2340091b695f4c72002431c845c80120c84e5222e400931d8db511a57d18b97641b78865000922c8db4afa001200245e52be8db462e8814079c1ce16631]
private def tape70 : Array Nat := #[2,0x8432800907292194d4a44f168462a8a5,2,0x8196cab265103bd19dc7ff2ad855b0d491ec345,0x88991132226488d2c098d444c8e5277b,0x20c743be822ec41a01c8eb25d918ea234226498606461b6955433c8315116463944c930d11a653,0x21944328823a911a2234106835a315328930463a729,0x84510679113463a11350f208b94468c84087b0caa679190a2344ca89938e9dec20d,0x811e4ff688d0c620c62479103a8793fd88810eb281d2be95e41cf903a3fd881d103a7fb23a847540a8392845c8e7481d3228e52865103a26080e741b135297846312074e4a7fb2bc8d4422045e11a890f2581,0x21fec44088793fd913c40e8432801481d0d881a9c00a3be839d0d243d280029e9472a1b106821a4a1941d943d9d6c1ce890a81d2c082619102002877443d960489a651,0x821943ba6332074111a45900148810eb281d117232e8d043ca57d0432903a34123c9fec33a903a21e4ff6000a88d1a08881158481d1fecb0244f103a39d,2,2,0x221ec43d86c4432836215842b08014e5201b14329c950f2705,0x211343fe86b41bc8d1422688231a2881d022e435a8232c28823440837a44d0d14d327fb03ac81bd22ecffa88d0ffa36d08b92074aba1bc845c86f41614aba4109a643793fe9134ff208b93468d4468a70b,2,2,2,2,0x839f800e1cfcab21e04f1a1e341a0859d2279cf42c28caa2278b1234922896041c9436223d80d895e4efa32a808f63be913cf1a4510d14b0a1ab,0x847f001c881000a3c6a0e4001c35220e441d81a90d691e48fa11e477d0efa08fa4c11e45076076c1624bb626083b63490176498258918a80142cfa0ec35211f510206c420e435258923c9604f1a451,0x21df423d8efa11ec7211df439099645893fc913432d889e196c1a48cb65850223c1b12299fecf52440913c2c48cb201b1229996489e1ce9c847ea635,0x823d836f107247b0e74446976472142480ff67a9424a234b02883,2]
private def tape71 : Array Nat := #[2,2,0x201a28de4111a44d0d4a134113502211342608d146f24269ffd0ea0de406a46f244d45288751889ea406334099ea484d1bc914a59d,2,2,2,2,0x20dec86508bb0de435259f18c44538425822e46f62a886ac8493948c4431e83790d4a29cc6280d,0x88b9101a1a2909a0b0a8b9203c3454529a641134390a1341c3481d440889d45d839088813bc8de404c34409c846f289d226a2940afa69103949c846f28a52269ff501a077d0afa82345288a526081a8a294ffa348a03468a70b,0x8394960444e89861ca4e428650986008a3a48e540053948434886922e44592618005394a0450ca80d00050f725610d885610ac21b1414800286c4986001501a000a6ed130c0d8901a39d0dda261873a561252880f22741b1077207652b1876d13e227c3623cc81b14069c844c300054069ca50ca45310ca03a4930c3ba22e411f51724c10ee489d40886c4130d13a2274252a044409930c729406a194e4244d00e74f22811045c873a8113c8930510a22987212268885102223e83621304f220014e424531134bba849,2,0x2086506c48a21d94cae1a90362432913443281b10ffe1ff43624530d4a1241ff50923451092212468a47d,0x221944530eca65711f40d887ff06c48a6849,0x210ca1ff489a849,0x81a908a20d492840d441a91a08325057d0d48d043627290e5244d,0x2068a036222c810524a91a095f468e70d394a234707,2,2,0x20b1206a61b10d481a902ae86c435258941c91f41a88ff203de83b29e9469247b3fc8d043fc8d44352045306822298d5435247d07490d4a34b01de8d2ceca7fb0d4a124219468a42483410d484328d1411ec35101a499848f60d8a2e4b121a93fc995d07678d,0x81d903b277d0e522c391341a08e5206f489e06f4efa6350212473a11721b1390913c77d0d7a0d89fecc6a659,0x85810f4a117239d43a8b0247905dd3949c8445c8f4a2c0858123d90ea08653949cd462a84b,2,2,2]
private def tape72 : Array Nat := #[2,0x2008b21bd1fc8e9a8a52aa8116509a06bd1584459002a04473545295548ee631,0x20bba35108ee212474d1a89df40d44efa84d,0x2095232d888d408a034406a20415548a5045c8aae57d00d988b24a90d1c68265b4529c2511a1124036887545281a0a294aaa22c80a12555406a2944529164ffe88d0341116514a7f91964e0e631,2,2,2,0x81ad0db422986da7fd,2,2,0x2219411250ca22c8686112445928481ad3d380d68d050ea252967c849,0x200141fe800a725,0x822ece4a1d9063a0ed8f5a451,0x87ad22344a5111a695,0x818e8e921dd0c540252801463342e8c7a3a4a034d2210ba3a49674622475,2,0x2195c0d890ba0824cae4c1072a4c510ba31d,0x2064a1ad12843d380c94afa7a50d58d0444d,2,2,2,2,0x8226910222b418e8ffe8812298e041e3515a31e81a922b46da08ad02088af06f21ad31e86da78d44088ad18f445688af06b4c7a31108aa1bc845683711ffcc7a1ad3bb8481115a63d01ad31e8de40de48ad032522b43793fe98f435a777188a2048a6635,0x81ad063a85910b21144229a1648aa131c22986a46da115a56508ea0ee914c78103110d698f41ae4ffa36d0c55076777]
private def tape73 : Array Nat := #[0x21134070244f22b4b02883089a7ff,2,0x2037a33a8fd4167477b0ed81dec3b659d0d88ab285902cf801503a00112ce9c94b02775,0x80bb239d3fe8e3a3bd9144392871d11748a21d90efa0efa1b11e9439d22883b2775,0x83fc87f934a8b3e7250d2a835106a4a5,0x2000a37103be07421dd1b8837142c98e442ea0d400280051b8885918e40de98c442c88591088c54b3e775,0x80eca164216435a311,0x842e8e541ca9294082498265701b101c83953c693142528c743d2803ca45c89826e932a86c44161c9494a775,0x20c5c7390103a45126083b24a518b86c43bc8e5a06c4eea71d,0x20e3a0eca0e438e81ce961441c9c7477b0ed9144775,0x21c744a5,0x80028c72001506a77703ca10b21e51b8a0e4084462a0c5507259f,0x871d,0x84c10e720c7431713044a50d88775130440e98dce3a311,2,2,0x20774553,0x2035270d15f488302ab95f4c62553,2,0x88810d1c00501ed31a954c0b3111443da0451328801c5552a98c5468a803,2,0x20c747770d2444081a58d34e3a48901f51a487741a48168436d3c6a004c7a000e47b09023bb88810ee80ee8d24c7a220c0051dd463d23d9e3462a6350883000a3150e3e0f2288303d78b463711a691064892408ca612b40d24f2238f847b2569a3462a78d2aa863d0883256844192b4ab21a3c88300146921106129412b48830014f2263d1a49c7c1a4995438f8caa2569564f1a5571a08315155418c84ad32a8d04eea553,0x2122418a85571a0954c07840051a44256955c68268d,2]
private def tape74 : Array Nat := #[2,0x81dd02ae8cea3413a498d422c8e92651022c800a4491a08e92777,0x211643a4845900283c2859100201e12af9d2494a653080310026352ae8d0c2ac86861294400994c559085911d4aa210b20455002a1648ea6b94008d0ce9271d02528784005116455d1a09ddc2248651107a22483c24a50d0ce9206867492ae883d1d243a495748b27f9,2,2,2,2,2,2,0x84418d041fe4aae08f21d24ffa83b0d240c651020ff2883071f000a65318a843c87f93299c7d1061a08d24c6a791069204c5440a0ecffa107288306ea0c0d3fca0e51064a53c8955cefe155c2ab9e440028f223299dfceea8ad,0x20d1a11643b697640051a092940eda06d2ec800a078400522c9124551,2,2,0x2110a4a51ff48b50ca2000a341000a7490459440994477725280d0d16a045900148921124e923413bb9294ffa635,0x202ab9dd4efa341,2,2,0x21fec41c99ec33d91342269ce411350761134ff602268d24b42881044d42e9e343c681e3510233c8d24fd206792cf9e347e93c8956cf2e89d,2,2,0x2022a863600299d5102349034118a8319085d1a08c5418a868234b44083433c68089234b3c89e34220478d1a59fa4ab6797,2,0x81ad06ee035a3c999e4f2e89d,0x810e27953c68e7267906821e34ab603c69fa4ab67973c8a2741e4513a349]
private def tape75 : Array Nat := #[0x804c34389e54f1a1314cf619ece7234b034933a81a08c548810d4e1a19e341e44f1a11021fecf1a34b3f4956cf2e89d,0x201ad43887fb00d68ff66793f49e5d13a791,2,0x20eee2110eee1068c7447d0063e26523fa20514a3ba8b4271d083d2d0841a0eea0eea7fb2d296343ca87751a94ff644f2134f1a8750012089e5a14408881223514a229441a0317452a0e411fcb521de514a2d0913cf22835,2,2,0x818a955c3410aa22ab8d241a491242a8862a0c5c00a0f081e1085b069a77733a8d2c1124ef60f0a0d41a5878d42c878d11648920052aba2040d043ac8eee1ddc00a44907850b271d,2,0x200050d14e7216148b2449,0x21ea48370c741ea43d4868644b06a20c74343225844b3c6a0dc98a31508960ab23fd912d06e1fa43f4912ceea791,0x20349034795648aa427873941c869265906960d2d0725552d0a0d43fc83c211541e103c20abe22348924551a585610f362e182b18ab67bd22a83f5915d09e85d3c6955c0f0996cb42875,0x20014000e000e8a5022da1c400e1fa514a7fb3c89e348a2837,0x83839c2c115a1c1481f3859ea43d48de40c448ea0e5a59d022b9cb4cb6779072d1de503a31131886b51021a9103a037938588ad031123aa14421444288c448ea7090d6a204352849,2,0x8709,0x2035263519442aa83451554e5a0e5a3493288d040d583150b3a1a2800518a86ace5a551,0x2000a2b08d042528e0a2a8a0343828aa272d,2,0x8651094a03ba8812a88d0c110a0ee954468672d,0x839687ab18a86824a10b8a000518a9cb4e0e551,2,2,0x807848ee78d08ea839000d000e23c9e543c6170c79538e871d23aa0dc0dc471d41b8ef2557,2]
private def tape76 : Array Nat := #[0x2001c4068dcc00286e622e44528dcce7285907390dcd0b21e1,0x21fe40eea134341042e9704438a2e41d9002645c97c469600eca1c4b4678d08d509a479109e1dd4682109a0c6a84d1a6a1d48f271d039c884d031c91d509e47908f23491a19e44c6a835,0x21d7411dc8f216843c8a1350b283920dc5570315062a75d08f20e7284d42ca0e4aba23a81fec3c603c62d09fe517222e447523c83ae91720f091dc5a1075d23a9c7509a87541b884d06e61e101e139ca0e406e61d74e3a1e10eba45c83c27f90ff61fec6e20dcc1b99fe517284f43aa0dcaae78d,0x84590e3a1dd487108593baa13d0ea83710b24528777114a71d21d506e779,0x80dcc3c284d116417641e13bca2943bb885938e8078475d0039fe44590252876511a77506e23baa13d0ea837,2,2,2,2,0x8729082939486320c74034f0014892013390a27c3194328d0411728652044e4280d,0x203c2002a034219400a4068390a03494a343,0x20e2231b21945a507ab44f8c5418c8e5280d,0x2207418a86820d04e9263300014aaa0014f721a086360c6c74906a45554068c54afa0e923150632000a31538483da1c2481d24095f4c66347,2,0x84812274062a72918d913a6310c6280d,0x203730b0e7a540785870d350ca203c8110d1c40695f43d384069e9468e000e5a52be9424aa210ca345068e80f1ff406a4b3a240859d12046321eac3d585a52408c64865105618c83192d2801501e57d23a85090ac665b0cb680d00142ab8cb63470aaa15542ab886510ca007167418c955d1720cf286506320051674cb63150d4800506a428482cea0a465b2aa8196c3525550028c6501e196c002958432d8ac28290865204465b4428b3a155c319204400a80d1a095f4c6288d,0x800282b1a194982001463210ca4a5130513a08b92529c8501a341,0x2113a129501a72106911dc81dc929513e341,0x889d0315062a34d1ca494e80d,0x8651068212048ea555068212048ea74906b940e88ea3288b3a0475194501a3190d48e92347,2,0x2113e18ea1941a690ca315113e062a7230315391a2748ee635,0x80d22319031e86a4e521a68c548f2065b219462a1a90e9a10ca10ca74918a83153a69ca41a93489544b3e0c6a37504550d145550aaa865045501e11d947728110e9a74910223fe914cab23752cf9ca468206a41e106ea068a7290dd48a22ce8d04ca280d,0x874d]
private def tape77 : Array Nat := #[0x82249dec725062a343,0x20de4001495255d0e4a343,0x20a3a725,0x832898d41ad028e8c541a92a88b3a343,0x863506b471d0e3a0a3a31506a4aa2343,0x8551,0x84149de418c877b0ef631525482558c6ce4a551,2,0x8005,2,2,0x8100631b2ec81a49a34765031934686928813bd8d343b28dc440091021d941a4a204ef622046e278d,0x20d5a5592204252800a55d090234688811a35132343,0x840097642004e7270b0d14881,2,0x2200418c9172865018ca19468e0d1c89221a4dda0d1500234110020d49544432839e86a4aa270508390e1268d06a511a47501a2912436d1c146820014aa20eb20d49a348ea881,0x222e478d0d041e34ca2881000531a9102475,0x841c865911e462a0c546513c683151944e42477,0x210ca88d10ca18c44fd09fa73d2a8844281ce510a1c24d1a319400a2348ea653,0x81a29124110e45110ca34540083451bb4e7a0e7a88708928b92cea23443286da000a59f2a883469544e120c62110a41c88870f76709346a004b3e88d23a8892653,0x2068e4008d046ed10025510aa270510722234d1a475,2,2,0x2000a2ac8005015851067210f095650ca101a4a5094a865000a07ff240800a55d252a26468671d]
private def tape78 : Array Nat := #[0x20d3c899111a111a63944c98c41a683189c94217c7fd456a2648ea865,0x87fd03fea2ec6820ffa8bb1a38c541ff41ed44c872907b517222e43fe917248123a83fe8c54481002833b903a5851ff40f6a2e465d0c6a45c85852248014682384870d1ee488d03fe8e7a1a918a87fd0ffa24080143fe917211727fd00283523151d64aa2022351727fd0c6445c9c3435231538498c40014aaa1cf45553fe818d800a55507fd22e511a00280052aa9c3c81d3848d0468e707,2,2,0x83410d1c475068e23aa2341a6834119e4223412843526352a9870b0aaa88d1a08d1c8ee6310c62481,2,0x812950521df400285bd00150f6392887b000a7ed38387073bea1943f69c3445aa0746826a5,0x8001418c9c9468671d,0x2089923a90ba865,0x82cf81cca2d47590ee468a43c831b3189c34003a0741e941e121e443c87a53189c343d3a074fda1a908791c34cb210f23189c3443c83c25550aae81d1b88d044148865128481d0d48399078c078ce1a57d116a81d1a0994421e468a078c16741284b3a1e33f69c3445aa074afa475,2,0x831d001a219432c8c5426508671329c8c8ee635,2,2,2,0x831d22e4875063a83510ea41a88d41c950e2775,0x20784875083505a532da1d46927bd,2,2,0x889d207421b44a5112439290b2410a27468243b8ff26510fe2551040e8d0425290da71d3288aa27fd,0x889d0386a07c94a224872544e90ee3fc9944103a38e994494a7fd0e0a551,0x2129486d090239698dc110a85931ba2040f08ab22214442956510234102289944002842d99d41dd2a88d0d102086d10da1dd2a88d0d0e27fb022a515a0029124682777,0x8094a31b3928aa21fec1a791020e4a6a53fd9c2468271d,0x20e4a328800521644a50f5a000a0f08c547ad0f5aa5d392954468689d0686062a635031531a9d7494a04a53fe8d0c1e107fd0c6401a0f0869a0ee9544e3a07844490005075d0ec95441e12ae8d0ceee7f9]
private def tape79 : Array Nat := #[2,2,2]
def tapeData : Array (Array Nat) := #[tape0,tape1,tape2,tape3,tape4,tape5,tape6,tape7,tape8,tape9,tape10,tape11,tape12,tape13,tape14,tape15,tape16,tape17,tape18,tape19,tape20,tape21,tape22,tape23,tape24,tape25,tape26,tape27,tape28,tape29,tape30,tape31,tape32,tape33,tape34,tape35,tape36,tape37,tape38,tape39,tape40,tape41,tape42,tape43,tape44,tape45,tape46,tape47,tape48,tape49,tape50,tape51,tape52,tape53,tape54,tape55,tape56,tape57,tape58,tape59,tape60,tape61,tape62,tape63,tape64,tape65,tape66,tape67,tape68,tape69,tape70,tape71,tape72,tape73,tape74,tape75,tape76,tape77,tape78,tape79]
def parse : Nat → Nat → Option (W40PackedBoard.Tree × Nat)
  | 0,_ => none
  | n+1,z =>
    if !z.testBit 0 then some (.leaf,z>>>1) else do
      let (a,v) ← parse n (z>>>13)
      let (b,w) ← parse n v
      let k := (z>>>2)%2048
      return (if z.testBit 1 then .split k b a else .split k a b,w)

def treeAt (i : Nat) : W40PackedBoard.Tree :=
  let z := (((tapeData[i/24]?).getD #[])[i%24]?).getD 2
  ((parse (z.log2+1) z).map Prod.fst).getD .leaf
def regionAt (i : Nat) := region (cube (left (record i))) (cube (right (record i))) (treeAt i)

private def rank0 : Array Nat := #[0xea00d200c900c800920080007a00720071006b00680013000b000a00030002,0x4b204aa043b040203f2034b034202e502e302e002db0242023a0232019a0182,0x7ba07630762075c075a06ba061a060a060205ab05a20563055b0552054f054b,0xe3b0e3a0d2a0d220b020afa0af20a7a09e209da09320922087a0872086a07d2,0xef20eba0eb30eab0ea80ea20ea10e9b0e980e640e4c0e4b0e4a0e430e420e3d,0xf930f900f8b0f620f590f520f4b0f480f430f2a0f1a0f0a0f090f080f030efb,0x111b111a1113110b110210cb10ca10c310bb10b810b210aa105a101210020fd1,0x121a121211ab11a111a0119b117a1172116d116a116811621160115911531123,0x13d2139b136a13621353132a1322131a130b12db12d312cb12c812c312ba126a,0x162215da158a15721542153a153014d214c21492148a14841482147a14731422,0x19a219a1199d199c1999199818ca18aa188a188216ca16aa1662165a16541652,0x19d419cd19cc19c519c419bc19b919b519b419b119b019ad19ac19a919a819a4,0x1a0c1a0a1a091a071a051a011a0019ff19fd19fc19f919f819f419f219dc19d5,0x1a541a531a501a491a481a471a451a431a2c1a251a241a1d1a1c1a151a141a10,0x1aa41a9d1a991a981a961a911a901a8d1a891a741a6c1a641a601a5c1a591a58,0x1bb21baf1bae1bac1baa1b441b241b1c1b0c1b041b001ae51ad51ad11aad1aa5,0x1bfb1be41bdd1bd51bcd1bcc1bc81bc41bc31bc21bbd1bbb1bb81bb61bb51bb3,0x1c2c1c241c221c1c1c1b1c181c141c131c121c0c1c0b1c0a1c041c031c021bfd,0x1c8f1c8b1c801c651c5d1c5c1c561c551c531c4d1c4c1c4b1c481c471c461c43,0x1d841d821d7c1d7a1d741d721d711d6c1d6b1d6a1d671d631cc41cbc1cba1c95,0x1e031dfd1df51df31dcd1dc51dbd1db81db41db11db01dad1dac1dab1d941d8c,0x1f4c1f4a1f481f451f441f421f221edd1ece1eca1e6c1e511e341e2c1e241e23,0x1ffd1ffb1ff51ff41ff31fec1fba1fa41fa21f9c1f9a1f5c1f5a1f541f521f4d,0x228c2288223a220821ea21bc21ba219a217a2177217220d120c9205120232005,0x22e022dd22db22bd22b522b422ad22a422a222a1229d22992298229522932292,0x2322231c2314230c230422fc22f922f422f122f022ec22eb22ea22e422e322e1,0x239c239a237d2375236d236b23602345233d2335233323302329232823252323,0x245424532452244c244b244a2445244123e423d223c423b423ac23a823a423a0,0x249b2498249424932490248d248b248a247c2474246c24642462245c245b245a,0x26242622260225ea25c525bd25b125ae254c2531250324e524d524ad24a5249d,0x269a269426842682267c267a2674265a264a2644263c263a26342632262c262a,0x26e526e326dd26db26d526d426d326cc26ca26c426be26bc26b426ac26a4269c]
private def rank1 : Array Nat := #[0x287a286c2862285a28522822280a27e327b127ab2733270c27082705270326ed,0x29792978297429712970296d2969291a290428eb28ea28b4289c289a28842882,0x29b829b729b529b429b229b129a4299c2994298c298a2989298429812980297c,0x2a0129f929f429f029d529d429cd29cc29c929c829c529c429c129c029bc29b9,0x2af52aed2ae92ae52ad92ad42ad22a5d2a3c2a2f2a292a152a142a0d2a0c2a05,0x2b582b552b542b532b502b4d2b4c2b4a2b492b252b222b212b1d2b1a2b122afd,0x2baa2ba42ba22b9c2b942b8c2b8a2b822b7d2b742b6c2b642b632b622b5d2b5c,0x2bfd2bfc2bfb2bfa2bf62bf22bec2be42bdc2bd42bcc2bc42bc22bbc2bb42bac,0x2c812c632c5b2c3c2c342c332c322c2d2c2c2c2b2c152c132c0d2c0b2c052c03,0x2d4a2d492d352d332d322d2b2d142d0b2d062d032d022cd92cd72cd32ca32c85,0x2ddc2dd42dc42dc22db42dac2daa2da62da22d942d8a2d852d822d7c2d7a2d4b,0x2eda2ed02ebd2eb52eb12ead2ea52ea12e992e912e432e422e132e122dfb2df1,0x2f1a2f152f142f132f102f0d2f0c2f0b2f082ef52eed2ee52ee32ee22edd2edb,0x2f652f642f622f542f4d2f4a2f452f422f392f342f2c2f242f232f222f212f1c,0x2fbc2fbb2fba2fb42fb22fac2fa42f9c2f8c2f852f842f822f7c2f742f6c2f6a,0x2ff52ff32fed2fec2feb2fe52fdd2fd52fd32fcd2fcb2fc82fc52fc42fc32fbd,0x30973093307d306d30653063304d30453041302d30253021301d301b30032ffd,0x30eb30e830d430d330d230cd30cc30cb30c630c530c330ab30a430a3309c309b,0x313c313a312431153114310d310c310b3109310830fc30f430f330f230ed30ec,0x316c316a3167316431633162315c31553154314d314c314a314531443142313d,0x31d231c531c431bc31bb31ba31b531b3319d319c318d3185318431823174316d,0x326a32643260325c325832543250321c320c3203320231ed31ec31dd31d731d3,0x336d336c336a336533643362333f333732ec32e432bc32a43294328c3272326c,0x33b433af33ac33ab33aa339533943392338f338d338c338a337c337533743372,0x340233fc33f433ed33ec33ea33e533e433e233de33dd33da33d833c533c433b5,0x344c3444343c3434342c342634253422341c341434133412340c340a34073404,0x34a434a2349c348c347d347c3475347434723470346c3465345d345c34553452,0x351a3514350c35083504350234fc34f834e434d434d234cc34bd34bc34ba34ad,0x356935513550354f354b3549354835463533352d352935283525352435213520,0x35cd35cc35ca35c535c435ad35ac35aa35a535a435a2359d359c359a3585356d,0x362c3625361d361c361b36173614361335fd35fc35ec35e735e435e235d535d4,0x36b936b536b136753667366436633662364d364c364636433636363536333632]
private def rank2 : Array Nat := #[0x372f372c37293715370536fd36f936ed36e536e136dd36db36cd36c536c336bd,0x377c377b3778376c37653755374d374c374937453744373d3735373437313730,0x37e437e237dc37d437d137d037cc37ca37bd37ad37953794378d37853784377f,0x383c383538343830382c3824381e381d381a3818380c380437fc37f437ec37e8,0x388538843883387d387938753874386d386c386b38693868385d385c384d3844,0x38b938b538b438b238ae38ad38ab38a3389d389c38953894388d388c38893888,0x38e738e638e438e338e138e038dd38dc38d538d438ce38cd38cc38bf38bc38ba,0x39053904390138fd38fc38fb38fa38f938f838f338f238f138ef38ee38ec38e8,0x39353934393339313930392e391f391a3919391539143913390e390d390c390a,0x395b3957395639553950394f394e394c39463943393f393e393d393c393b393a,0x39a73992398f398e398d398c3987398639853983397a39763975397439723971,0x3a533a523a513a4f3a4e3a4c39fb39e339bf39bc39bb39ba39b939b339b239b0,0x3a903a8f3a793a753a743a733a6e3a6d3a6c3a6a3a613a5d3a5c3a5b3a593a58,0x3ace3ac53ab63ab03aad3aac3aab3aaa3aa53aa43aa33aa13a983a943a933a92,0x3b703b6f3b6e3b6c3b6b3b573b193b183b173add3ad93ad83ad73ad23ad13ad0,0x3bae3bad3bac3baa3ba13b973b923b8c3b883b873b863b813b803b7f3b7d3b74,0x3c533c523c513c4f3c463c0e3bf53bf43bf33bc43bc03bbf3bb93bb53bb43bb3,0x3cee3ced3ca93c9a3c993c983c7c3c753c6d3c693c653c643c5e3c5a3c593c58,0x3e3a3e383e373e353dc93dc63dc33dc23dc03dbe3d943d123d113d103cf63cef,0x3e5d3e5c3e573e563e553e533e4d3e4a3e463e453e443e433e423e413e3c3e3b,0x3e8e3e8d3e8c3e8a3e853e843e813e7d3e7c3e7b3e793e783e633e623e5f3e5e,0x3eba3eb93eb73eae3ea43ea13ea03e9f3e9c3e9a3e993e963e953e943e933e8f,0x3ee03edf3ede3edd3ed13ece3ecd3ecc3ec73ec63ec33ec23ec13ec03ebc3ebb,0x3f063f053f043f033f023f013f003ef53ef13ef03eeb3eea3ee73ee63ee53ee4,0x3f303f273f263f233f223f213f1b3f123f113f0f3f0e3f0d3f0c3f093f083f07,0x3f6f3f6a3f693f683f663f5d3f593f583f573f553f543f3f3f363f353f323f31,0x3f9f3f9e3f9d3f9c3f973f963f953f933f8a3f7d3f7b3f763f753f723f713f70,0x3fde3fdd3fdc3fc63fc33fc23fc13fc03fbb3fba3fb93fad3faa3fa93fa83fa2,0x400d400c40023fff3ffe3ffd3ff73fed3fea3fe93fe83fe53fe43fe33fe23fdf,0x4052404e404d40474044404340424041403c403b403a4038402f401b4011400e,0x409c409640934092408f408e408d408a40894088408740844083408240814068,0x40d740d640c440c140c040b740b640b340b240b140ae40ab40a740a440a340a2]
private def rank3 : Array Nat := #[0x412a4129411f411c411b411a4114410e410a4107410540fc40fb40fa40f940e3,0x422342224220421f41b641b541b241af41ab41a841a741a6416e4138412f412e,0x42414240423d423c423b423a42364235423442334231422d422c422b42284224,0x4269426842674263426242614260425e4255424c424b42484247424642434242,0x428d428c428b428642854284427a42794278427542744273426f426e426d426a,0x42b042af42ae42ad42ab42aa42a942a842a7429c42984297429342924291428e,0x42d242d142cf42ce42cd42cb42ca42c942c842c242b942b842b642b542b442b3,0x430e430d430c430743064305430342fa42f142e742e642dd42dc42d942d842d7,0x432443224321431f431e431d431b431a4319431843154314431343124310430f,0x433e433d433c433943384337433643344333433243314330432c432b432a4329,0x43544353435243514350434f434e434d434c434843464345434343424341433f,0x4370436f436e436d4367436443624361435f435e435d435b435a435943584355,0x438d438c438b438843824381437e437d437c4379437743764375437443734372,0x43ac43ab43aa43a943a843a443a343a243a143984396439543924390438f438e,0x43c643c543c443c043be43bd43bb43ba43b943b743b643b543b443b143af43ae,0x43dc43da43d943d743d643d543d343d243d143d043cd43cc43cb43ca43c843c7,0x43fa43f943f643f543f443f143ef43ee43ec43eb43ea43e843e743e643e543df,0x4445444344424440443e443a443944134410440d440a44074405440444034400,0x447a447944784477447644744473447244714464445b44574451444d44494448,0x4496449444934490448f448c448a4489448744864485448244814480447d447b,0x44bc44b944b644b444b244af44ad44ac44a944a844a644a544a444a3449c4499,0x45024501450044ff44fe44fd44fc44fb44f644f544f444f244e944d344d044bf,0x45214520451f451a45194518451345114510450e450d450c450a450945084507,0x453745354534453245314530452e452d452c452b452845274526452545234522,0x454d454c454a45494548454745444543454245414540453f453e453d453c453b,0x456b4568456745664565456345624561455e455d455c4556455345514550454e,0x459145904587458545844581457f457e457d457b457a457745744570456d456c,0x45ac45aa45a945a845a645a545a445a3459f459e459d459a4599459845974592,0x45c445c245c145c045bf45bc45bb45ba45b945b745b645b545b445b345af45ad,0x45e045de45dd45db45da45d945d745d645d545d445ce45cb45c945c845c645c5,0x45ff45fe45f945f845f745f645f545f445f345f245ef45e945e845e545e445e3,0x464d46464640463d463c463946384637463446324631462f462e462d46294628]
private def rank4 : Array Nat := #[0x466e466d466c466b466a46694668466746664665466446634662466146604653,0x46844683468246814680467f467e467b4679467846764675467446714670466f,0x469546944693469246914690468e468d468c468b468a46894688468746864685,0x46ab46aa46a946a846a646a546a446a346a246a1469e469c469b469946974696,0x46cf46ce46cd46cc46cb46c946c246bf46b446b346b146b046af46ae46ad46ac,0x46e846e746e546e446e346e246e146dd46dc46db46da46d746d646d346d246d1,0x470046ff46fe46fd46f946f746f646f446f346f246f046ef46ee46ed46ea46e9,0x4715471347124710470f470e470c470b470a4709470647054704470347024701,0x47334732472f472e472d472a4728472747254724472347214720471f471e4718,0x47494748474747464743474247414740473f473e473d473c4739473747364734,0x478847874786478347824781477e477c477b477947784777477447734772474c,0x47aa47a347a247a0479d479b479a47974795479447914790478f478d478b478a,0x47ba47b947b847b747b647b547b447b347b247b147b047af47ae47ad47ac47ab,0x47d047cf47ce47cd47cc47cb47ca47c947c847c547c347c247c047bf47be47bb,0x47e047df47de47dd47dc47db47da47d947d847d747d647d547d447d347d247d1,0x47f347f247f147f047ef47ee47ed47ec47eb47e947e847e647e547e347e247e1,0x481548144813480c480947fe47fd47fc47fb47fa47f947f847f747f647f547f4,0x483248314830482f48214820481f481e481d481c481b481a4819481848174816,0x48534850484e484d484b484a4849484648454844483b48394838483648354834,0x486b4869486748664864486348624861485f485d485c485a4859485848554854,0x4883488248814880487f487e487d487c4875487448724871486f486e486d486c,0x489548944893489248914890488d488c488b488a488948884887488648854884,0x48a848a748a648a548a448a348a248a148a0489f489e489d489c489b489a4897,0x48ba48b848b748b548b448b348b248b148b048af48ae48ad48ac48ab48aa48a9,0x48cb48ca48c948c848c748c648c548c448c348c248c148c048bf48be48bd48bc,0x48e948e848e748e648e548e448e348e148e048de48db48d048cf48ce48cd48cc,0x498349824981496d496c496948f348f248f148f048ef48ee48ed48ec48eb48ea,0x4993499249914990498f498e498d498c498b498a498949884987498649854984,0x49b749b649b549b449b349b249b149b049af49ae49ad49ac49ab49aa49a94994,0x49c749c649c549c449c349c249c149c049bf49be49bd49bc49bb49ba49b949b8,0x49d749d649d549d449d349d249d149d049cf49ce49cd49cc49cb49ca49c949c8,0x49f849f749f649f549f449f149f049ef49ee49ed49ec49eb49ea49da49d949d8]
private def rank5 : Array Nat := #[0x4a0c4a0b4a0a4a094a084a074a044a034a024a014a0049ff49fe49fb49fa49f9,0x4a294a284a274a264a254a244a234a224a214a204a1f4a1e4a1d4a164a0f4a0d,0x4a3b4a3a4a394a384a374a364a354a324a314a304a2f4a2e4a2d4a2c4a2b4a2a,0x4a5a4a594a584a574a564a554a544a4d4a464a444a434a424a414a404a3f4a3e,0x4a6d4a6c4a6b4a684a674a664a654a644a634a624a614a604a5f4a5e4a5c4a5b,0x4a8a4a894a884a874a864a854a844a834a824a814a7a4a734a714a704a6f4a6e,0x4aa84aa74aa64aa54a9e4a954a944a934a924a914a904a8f4a8e4a8d4a8c4a8b,0x4ab84ab74ab64ab54ab44ab34ab24ab14ab04aaf4aae4aad4aac4aab4aaa4aa9,0x4af04aef4aee4aed4aec4aeb4ad84acd4acc4ac84ac44ac34ac24ac14aba4ab9,0x4b084b074b064b054b044b034b014afe4af94af84af74af64af44af34af24af1,0x4b304b294b204b1f4b1e4b1d4b1c4b1b4b1a4b114b0e4b0d4b0c4b0b4b0a4b09,0x4b4d4b4c4b4b4b4a4b494b484b474b444b414b3f4b3c4b3a4b354b334b324b31,0x4b864b854b844b834b824b814b7a4b714b6c4b6a4b684b604b5f4b5e4b5d4b56,0x4b964b954b944b934b924b914b904b8f4b8e4b8d4b8c4b8b4b8a4b894b884b87,0x4bd54bd44bd34bd24bd14bd04bcf4bce4bcd4bcc4bcb4bca4bc94bc84bc74b9f,0x4c264c1f4bf24bf04bee4bed4bec4be94be84be64be54be34be14be04bdf4bdd,0x4c364c354c344c334c324c314c304c2f4c2e4c2d4c2c4c2b4c2a4c294c284c27,0x4c784c774c754c744c734c724c714c704c6f4c6d4c6c4c3b4c3a4c394c384c37,0x4ca14ca04c9f4c9e4c974c8e4c8d4c8c4c8a4c894c884c854c844c824c7a4c79,0x4cb14cb04caf4cae4cad4cac4cab4caa4ca94ca84ca74ca64ca54ca44ca34ca2,0x4cf14cf04cef4cee4ced4cec4ceb4cea4ce94ce84ce74ce64ce54ce44cb34cb2,0x4d3a4d394d384d284d274d264d254d244d074d064d054d024d004cfc4cfa4cf2,0x4d524d514d504d4e4d464d454d444d434d424d414d404d3f4d3e4d3d4d3c4d3b,0x4dbd4dbc4dba4db94db84db74db64d5d4d5a4d594d584d574d564d554d544d53,0x4dd64dd44dd34dd04dca4dc94dc84dc74dc64dc54dc44dc34dc24dc04dbf4dbe,0x4e174e144e134e124e0e4dfe4dfd4deb4de94de84de74de64de54dd94dd84dd7,0x4e584e574e564e554e524e514e504e4f4e4e4e4d4e4c4e454e3c4e3b4e3a4e39,0x4eb74eb34eb04ead4eac4eaa4ea04e994e974e754e604e5f4e5e4e5b4e5a4e59,0x4eff4efd4efc4efb4efa4ef84ef74ef64ef54ef44ef34ef24ef14eea4edb4eb8,0x4f6b4f6a4f694f624f594f584f444f424f3f4f3c4f3b4f384f044f034f024f00,0x4fd04fb74f7d4f7b4f784f774f764f754f744f734f724f704f6f4f6e4f6d4f6c,0x500c500b500a50095008500750065005500450034ff34ff14ff04fef4fd24fd1]
private def rank6 : Array Nat := #[0x50245023502250215020501f501e501d501c501b501950115010500f500e500d,0x5090508f508e508d508c508b508a508950885087508550845083508250815025,0x50d950cd50ac50ab50a950a750a650a350a2509f509e509b5095509450925091,0x50f050ef50ee50ed50ec50eb50ea50e950e750e650e550e450e350e250e150e0,0x5137513351325131512f512e512b512a51295127512650f550f450f350f250f1,0x516651655164516351625161515f515e515d515c515b515a5158515151485138,0x51f351f251e251e051df51c151b051a751765175516d516c516a516951685167,0x520f520e520d520c520b520a52085205520051ff51fe51fd51fb51fa51f651f5,0x5281527f527d5279527852775276527452735272527152145213521252115210,0x52ad52ac52ab52a952a852a752a552a452a352925291528e528d528a52845283,0x533c532c532a53295328530b52fa52d552b652b452b352b252b152b052af52ae,0x53595358535753565355534f53495348534753455344534253415340533e533d,0x53c753c653c253c053be53bd53bb53ba5381536d53645362535e535d535c535b,0x5410540f540e53fe53fd53fc53fb53fa53dc53db53d853d753d453ce53cd53cb,0x542654245420541e541c541b541a541954185417541654155414541354125411,0x54925490548f548e548d548c5430542f542e542d542c542b542a542954285427,0x54ad54aa54a954a654a0549f549d549c549b549a549954985496549554945493,0x54c854c654c554c454c154be54bd54bb54ba54b654b554b454b254b154b054ae,0x551255115510550e550d550b550a54d654d454d154d054cf54cd54cc54cb54ca,0x552a55295528552755245521551e551d551b551a551955185517551655145513,0x55a555a455a355a255a155a0559f559d559c559b559a559955985596552c552b,0x55bb55ba55b955b855b755b455b355b255b155b055af55ae55ab55aa55a955a8,0x55d955d855d655d555d455d355d255d155d055cf55ce55cd55c655bf55bd55bc,0x55ee55ec55ea55e955e855e755e655e555e455e155df55de55dd55dc55db55da,0x56085607560656055604560356025601560055ff55fe55fd55fc55fb55fa55f3,0x562a5629562856275626562556245623562256215620561f561e5617560a5609,0x5645564256415640563d563c563b5633563256315630562f562e562d562c562b,0x56715670566f566e566d566c566b566a56695668566756665665566456505646,0x56a156a0569f56985691568f568e568d568c568b568a5689568656845681567d,0x56c456c356bc56b156af56ae56ac56ab56aa56a856a756a656a556a456a356a2,0x56d456d356d256d156d056cf56ce56cd56cc56cb56ca56c956c856c756c656c5,0x56f656f556eb56ea56e756e656e556e356e256e156e056df56d856d756d656d5]
private def rank7 : Array Nat := #[0x57145713571257115710570f570e570d570c570b570a5709570756fc56f956f8,0x57465745574357415740573f573e573d573c573b5734572b5727571757165715,0x5781577457725771576e576d575957585750574f574e574d574a574957485747,0x57d257cf57cc57c857c657c557c357c257c157a4578f578d5787578657835782,0x57e457e357e257e157e057df57de57dd57dc57db57da57d957d857d757d657d5,0x580e580d57fb57fa57f757f657f557f457f357f257f157f057ee57ed57eb57e8,0x585b585a5859585758565855585458535846584358415823581658135812580f,0x587e587d587c587b587a5879587858755874587158705867586658645860585d,0x58bf58be58bd58bc58bb58ba58b958b858b758b658b558b458b358b258ab589d,0x58e958e658e558e458d658d558d058cf58c758c658c558c458c358c258c158c0,0x592b592a592359145912590459035902590058ff58fe58fd58fc58fa58f958f8,0x593b593a5939593859375936593559345933593259315930592f592e592d592c,0x59765975597259715970596359585952594e594d594c5947593f593e593d593c,0x59bb59ba59b759b659b559b459b359b259b159b059935991597e597c597a5979,0x59d159d059cf59ce59cd59cc59cb59ca59c959c859c759c659c559c459c159be,0x59e959e859e659e559e459e359e259e159e059df59de59dd59dc59da59d459d2,0x5a155a125a085a065a055a035a025a0159ff59fe59fd59fc59f659f059eb59ea,0x5a525a515a505a4f5a4e5a4c5a4b5a4a5a495a485a465a455a445a435a425a18,0x5a7a5a795a785a775a765a755a745a6d5a645a635a605a5f5a5c5a565a555a53,0x5afb5afa5add5ac05aba5a9b5a975a895a865a835a825a815a805a7f5a7e5a7c,0x5b145b135b125b115b0f5b0e5b0b5b085b055b045b015b005aff5afe5afd5afc,0x5b2c5b2b5b2a5b295b285b275b265b245b1e5b1c5b1b5b1a5b195b175b165b15,0x5b525b505b4f5b4d5b4c5b4b5b495b475b465b345b335b325b305b2f5b2e5b2d,0x5b9d5b9c5b9b5b9a5b995b985b965b955b935b925b8f5b8e5b8d5b8c5b885b5c,0x5bda5bd75bd35bd15bd05bcf5bce5bcd5bcc5bae5bad5baa5ba95ba65ba05b9f,0x5bee5bed5bec5beb5bea5be95be85be75be65be55be45be35be25be15be05bdd,0x5c055c045c025c015c005bff5bfe5bfd5bfc5bfb5bfa5bf95bf85bf65bf05bef,0x5c545c325c2e5c275c245c225c215c1f5c1e5c1d5c1b5c1a5c195c185c075c06,0x5c6f5c6e5c6d5c6c5c6b5c6a5c685c675c665c655c645c625c615c605c5f5c5e,0x5c895c885c875c865c855c845c835c825c805c7f5c7c5c7b5c785c755c715c70,0x5c9e5c9d5c9c5c9b5c9a5c995c985c975c965c935c915c905c8e5c8d5c8c5c8a,0x5cdf5cde5cdd5cdc5cdb5cd55cd25ccc5cac5ca65ca45ca35ca25ca15ca05c9f]
private def rank8 : Array Nat := #[0x5cef5cee5ced5cec5ceb5cea5ce95ce85ce75ce65ce55ce45ce35ce25ce15ce0,0x5d6f5d6e5d6d5d6c5d6b5d6a5d685cfe5cfd5cfc5cfb5cfa5cf95cf65cf35cf0,0x5d845d835d825d815d805d7f5d7c5d7b5d7a5d775d765d755d735d725d715d70,0x5da95da55da45da35da25da15da05d9a5d995d985d975d965d955d8e5d875d85,0x5dc75dc65dc55dc45dc35dc25dc15dc05dbf5dbe5dbd5dbc5dbb5dba5db95db2,0x5dec5deb5de15ddd5ddb5dd85dd75dd65dd55dce5dcd5dcc5dcb5dca5dc95dc8,0x5e0b5e0a5e085e075e065e055e045e035e025e015e005dff5df55def5dee5ded,0x5e3a5e395e385e375e365e355e345e335e325e315e2a5e215e1e5e1a5e0f5e0c,0x5e5f5e585e555e545e505e4f5e4e5e465e455e435e405e3f5e3e5e3d5e3c5e3b,0x5ecc5ecb5ec85ebe5ebc5ebb5eba5eb95eb85eb75e9a5e895e7e5e775e645e63,0x5edf5ede5edd5ed95ed85ed75ed65ed55ed45ed35ed25ed15ed05ecf5ece5ecd,0x5ef35ef15ef05eef5eed5eec5eeb5eea5ee95ee85ee75ee65ee55ee45ee35ee1,0x5f4b5f495f395f1d5f195f165f0f5f0c5f0b5f095f065f045f035efa5ef95ef5,0x5f6a5f675f665f635f5d5f5c5f5b5f595f585f565f545f525f505f4f5f4d5f4c,0x5f895f875f865f855f845f835f825f815f805f7f5f7e5f7d5f7c5f7b5f745f6b,0x5fb15faf5fae5fad5fa45fa35f9f5f9e5f9d5f9a5f995f985f905f8d5f8c5f8a,0x600260015fe45fd75fd65fd45fd35fd05fcc5fca5fc65fc45fc35fc25fb45fb3,0x601a601960186017601660156012600f600e600c600b60086007600560046003,0x602e602d602c602b602860276026602560246023602260216020601e601d601b,0x603f603e603d603c603b603a603960376036603560346033603260316030602f,0x60636060605f60596056605560546053604f604e604d604a6047604660446040,0x609c609b609a609960976096609560946093608f60896083606d606a60676066,0x60d660d560d460d360b560b460b360b060a760a660a560a460a260a0609f609d,0x60ec60eb60ea60e960e860e760e460e260e160df60de60dd60da60d960d860d7,0x610060ff60fd60fa60f860f760f660f560f460f360f260f160f060ef60ee60ed,0x61196111610f610e610d610c610b610961086107610661056104610361026101,0x61656164615b615561526139613561326131612b61286127612661246121611f,0x6177617661756174617361726171616f616e616d616c616b6169616861676166,0x6190618f618e618d618c618b618a618961876186618561836182617f61796178,0x61a561a461a361a261a161a0619f619e619d619b619a61976196619561946193,0x61e461e361df61d961d361cf61b761b661b361b161af61ad61aa61a961a861a6,0x61f761f661f561f461f361f261f161f061ef61ed61ec61eb61ea61e961e761e6]
private def rank9 : Array Nat := #[0x62786277627662756274627362726271626f62056204620362026201620061fd,0x629862976296629562946293628c628362826281627e627d627c627b627a6279,0x62a862a762a662a562a462a362a262a162a0629f629e629d629c629b629a6299,0x62d362ca62c962c862c762c662c562bf62be62bc62bb62b662b362b262b162b0,0x62ed62ec62e962e862e762e562e362e262e062df62de62dc62db62da62d962d4,0x6324632363216320631f631e631d631c631b631a631962fc62f962f662f162ef,0x633a6339633863376336633563346333633263316330632f632e632d632a6327,0x634c634b634a63496348634763466345634463436340633f633e633d633c633b,0x636763666365635f635c635b6357635663556354635363526351634f634e634d,0x63986384637f637b63796378637763756371636f636e636c636b636a63696368,0x63b963b863b763b563b463b363b263b163b063af63ae63ad63ac63ab63a1639b,0x63ef63ee63ed63ec63eb63cd63cc63c963c863c563bf63be63bd63bc63bb63ba,0x6407640664056404640364026401640063ff63fc63f963f663f563f263f163f0,0x641a6419641864176416641564126410640f640e640d640c640b640a64096408,0x643864376431642e6427642664256424642364216420641f641e641d641c641b,0x646a64536450644d644a64496446644364416440643f643e643d643c643a6439,0x648a64896487648664856484648364816480647f647e647d647b64736470646d,0x64a464a364a264a1649f649e649b649a649764916490648f648e648d648c648b,0x64c764c564c264c164c064b664b564b264af64ae64ac64ab64a864a764a664a5,0x65026501650064ff64fe64fd64fc64fb64fa64f464f164ee64ec64d464ce64cb,0x651865156512650f650e650d650c650b650a6509650865076506650565046503,0x659265916590658f658e658d658c658b658a65896587651d651c651b651a6519,0x65c365c065bf65be65bd65bc65bb65ba65b9659b659a65996596659565946593,0x65d965d865d765d665d565d465d365d265d165d065cf65ce65cd65ca65c765c4,0x65ec65eb65ea65e965e865e765e665e565e465e065df65de65dd65dc65db65da,0x660a660766066605660265ff65f765f665f565f465f365f265f165ef65ee65ed,0x664c664b66476641663e663b6638661e66186617661566146611660e660d660b,0x665e665d665c665b665a66596658665766556654665366526651664f664e664d,0x667a66796676667566746673667266716670666f666d666c666966686665665f,0x669c6695669366926690668f668e668b668966886687668466836680667d667c,0x66d366d266d166d066cf66ce66cd66cc66cb66ca66c966c566c266bf66bb66b9,0x66e966e866e766e666e366e066dd66dc66db66da66d966d866d766d666d566d4]
private def rank10 : Array Nat := #[0x6763676267616760675f675e675d675c675b675a675967586757675566eb66ea,0x67cf67ce67cd67cc67cb67ca67c967c867c767c667c567bb6769676867676764,0x67e467e367e267e167df67dc67d967d867d767d667d567d467d367d267d167d0,0x685c685b685a685968586857685668556854685368516850684367e767e667e5,0x6873687268716870686f686e686d686c686b6865686468636860685f685e685d,0x688568846883688268816880687f687e687c687a687968786877687668756874,0x689568946893689268916890688f688e688d688c688b688a6889688868876886,0x68a868a768a668a568a368a268a0689e689d689c689b689a6899689868976896,0x68d568d468d368d268d168d068cf68ce68cd68ca68c668c368c068ab68aa68a9,0x693469336932693168e368e268e168de68dd68dc68db68da68d968d868d768d6,0x695b695a6959695869576956695569546953695269516950694f693769366935,0x696b696a6969696869676966696569646963696269616960695f695e695d695c,0x6980697f697e697d697c697b697a6978697669756974697269716970696f696e,0x6990698f698e698d698c698b698a698969886987698669856984698369826981,0x69a269a169a0699f699e699c699b699a69996998699769966994699369926991,0x69c469c069bd69bb69ba69b769b569b469b269b169b069af69a869a669a569a4,0x69da69d769d669d569d469d369d269d069cd69cc69cb69ca69c969c869c769c6,0x6a1d6a1c6a1b6a1a69ec69eb69ea69e869e669e569e469e269df69de69dd69dc,0x6a336a306a2f6a2e6a2d6a2c6a2b6a2a6a276a246a236a226a216a206a1f6a1e,0x6a546a536a4b6a496a486a456a436a426a416a406a3d6a3a6a396a386a376a36,0x6a666a656a646a636a626a616a606a5f6a5e6a5d6a5c6a596a586a576a566a55,0x6a776a766a756a746a736a726a716a706a6f6a6d6a6c6a6b6a6a6a696a686a67,0x6a8a6a896a886a856a846a836a826a816a806a7f6a7e6a7c6a7b6a7a6a796a78,0x6a9d6a9c6a9b6a9a6a996a986a976a966a956a946a936a916a8f6a8e6a8c6a8b,0x6ab86ab76ab66ab56ab46aae6aac6aab6aaa6aa96aa86aa76aa66aa46aa06a9e,0x6ae16ae06adf6ade6ad96ad66ad26acd6aca6ac56ac46ac26ac16ac06abb6aba,0x6af36af26af16af06aef6aee6aed6aec6aeb6aea6ae96ae86ae76ae66ae36ae2,0x6b066b056b046b036b006aff6afe6afc6afb6afa6af96af86af76af66af56af4,0x6b1c6b1b6b1a6b196b186b146b136b116b0f6b0e6b0d6b0c6b0b6b0a6b096b08,0x6b986b976b3c6b376b336b326b2d6b2c6b2a6b286b276b236b226b206b1e6b1d,0x6bab6baa6ba96ba76ba66ba56ba46ba36ba26ba16ba06b9f6b9c6b9b6b9a6b99,0x6bc56bc06bbd6bbc6bb96bb86bb76bb66bb46bb36bb26bb16bb06bae6bad6bac]
private def rank11 : Array Nat := #[0x6be36be26be16bdc6bd96bd86bd56bd36bd26bd06bce6bcd6bca6bc86bc76bc6,0x6c086c076c066c006bfe6bfd6bfc6bf96bf76bf66bef6bee6bed6be86be76be5,0x6c946c936c926c916c8e6c8d6c8c6c8b6c8a6c896c706c1b6c1a6c196c0f6c0a,0x6ca96ca86ca76ca66ca26ca16ca06c9f6c9e6c9d6c9a6c996c986c976c966c95,0x6ccc6ccb6cca6cc86cc66cc36cc26cc16cbe6cb86cb46cb36caf6cae6cad6cac,0x6cf46cf36cef6ced6cec6ce96ce76ce66ce56ce26cda6cd86cd76cd06ccf6ccd,0x6d196d186d176d136d0f6d0d6d0a6d096d086d046d026d016cff6cfa6cf86cf5,0x72c872c772c472c172c072bd72ba72b96d2d6d2c6d2a6d256d226d1e6d1c6d1a,0x72d972d772d672d572d472d372d272d172d072cf72ce72cd72cc72cb72ca72c9,0x72f672f472f072ed72eb72ea72e972e772e372e172e072df72dd72dc72db72da,0x7308730773067304730373027301730072ff72fe72fc72fb72fa72f972f872f7,0x733573347333733273317330732f732e73117310730f730e730d730c730a7309,0x7348734773467345734373427340733f733e733d733c733b7339733873377336,0x736373627361735e735d735c735b735a7359735373517350734e734d734b734a,0x73747373737273717370736f736e736c736b736a736973687367736673657364,0x7387738673857384738373827381737f737e737c737b737a7379737873767375,0x73987397739673957394739273917390738f738e738d738c738b738a73897388,0x73aa73a873a773a673a573a473a373a273a173a0739e739d739c739b739a7399,0x73c173c073bf73be73ba73b973b873b673b473b273b073af73ae73ad73ac73ab,0x73d373d273d173d073cf73ce73cd73cc73cb73ca73c973c873c773c673c573c2,0x73e773e673e573e373e173e073df73de73dd73dc73db73d973d873d773d673d4,0x7402740173ff73fe73fa73f873f773f673f573f273f173f073ef73eb73ea73e8,0x7413741274117410740e740d740c740b740a7409740874077406740574047403,0x7426742574247423742274217420741c741b741a741974187417741674157414,0x744a744974487446743c743a74387436743474317430742f742e742c74287427,0x745d745c745b745a745974587456745574547453745274517450744f744c744b,0x746e746d746c746b746a746974687467746674657464746274617460745f745e,0x7480747f747e747d747c747b747a74797476747574747473747274717470746f,0x7494749374927490748f748e748d748c748b748a748974887485748374827481,0x7505750475037502750174a674a374a1749f749b749a74997498749774967495,0x75197518751775167515751475137510750f750e750d750c750b750a75097508,0x752a752975287527752675257524752375227521751f751e751d751c751b751a]
private def rank12 : Array Nat := #[0x753e753d7539753875377536753575347533753275317530752f752d752c752b,0x755475537552754b754a7549754875477546754575447543754275417540753f,0x75657564756375627561755f755e755d755c755b755a75597558755775567555,0x75f37584757e757975777576756f756e756d756c756b756a7569756875677566,0x7610760f760d760c760b760a7609760875fd75fc75fb75fa75f775f675f575f4,0x7625762376227621761f761e761d761c761a7619761876177614761376127611,0x7643764276417640763e763d763c763b763876367633762f762e762c76287626,0x7662765f765e765d765c765a7659765876577652764f764c764a764976477646,0x76787677767576747673767276717670766f766e766d766c7668766676657663,0x79fb79fa79f779f679f479f279f1769c7696768f768c768a76897680767d767b,0x7a167a157a137a127a117a107a0f7a0d7a0c7a0b7a0a7a097a077a037a0279fd,0x7a397a387a377a357a347a327a317a307a2f7a2e7a2d7a2c7a1a7a197a187a17,0x7a537a527a4f7a4e7a4d7a4c7a4b7a457a437a427a417a407a3f7a3d7a3c7a3a,0x7a667a657a647a637a617a607a5e7a5d7a5c7a5b7a5a7a587a577a567a557a54,0x7a777a767a757a747a727a717a707a6f7a6e7a6d7a6c7a6b7a6a7a697a687a67,0x7a897a887a877a867a847a837a827a817a807a7f7a7e7a7c7a7b7a7a7a797a78,0x7a9e7a9d7a9c7a9b7a9a7a997a987a957a947a937a927a8f7a8e7a8d7a8c7a8a,0x7ab37ab07aaf7aae7aad7aab7aaa7aa97aa87aa67aa57aa47aa37aa17aa07a9f,0x7ac77ac67ac57ac47ac37ac27ac17ac07abf7abe7abd7abc7ab87ab67ab57ab4,0x7ad77ad67ad57ad47ad37ad27ad17ad07acf7ace7acd7acc7acb7aca7ac97ac8,0x7ae77ae67ae57ae47ae37ae27ae17ae07adf7ade7add7adc7adb7ada7ad97ad8,0x7af77af67af57af47af37af27af17af07aef7aee7aed7aec7aeb7aea7ae97ae8,0x7b0a7b087b077b067b057b047b037b027b017b007aff7afe7afd7afc7af97af8,0x7b1b7b1a7b197b177b167b157b147b137b127b117b107b0f7b0e7b0d7b0c7b0b,0x7b2c7b2b7b2a7b297b287b277b267b257b247b237b217b207b1f7b1e7b1d7b1c,0x7b447b427b417b407b3f7b3e7b3c7b387b377b367b347b337b327b317b307b2e,0x7b557b547b537b527b507b4f7b4e7b4d7b4c7b4b7b4a7b497b487b477b467b45,0x7b667b657b647b637b627b617b607b5f7b5e7b5c7b5b7b5a7b597b587b577b56,0x7b797b787b777b767b757b747b737b727b717b707b6f7b6e7b6d7b6c7b6a7b68,0x7b8b7b8a7b897b887b877b867b837b827b817b807b7f7b7e7b7d7b7c7b7b7b7a,0x7b9c7b9b7b9a7b997b987b977b957b947b937b927b917b907b8f7b8e7b8d7b8c,0x7baf7bae7bad7bac7baa7ba97ba87ba77ba67ba57ba47ba27ba07b9f7b9e7b9d]
private def rank13 : Array Nat := #[0x7bc17bc07bbf7bbe7bbd7bbc7bbb7bb87bb77bb67bb57bb47bb37bb27bb17bb0,0x7bd37bd27bd17bd07bcf7bce7bcc7bcb7bc97bc87bc77bc67bc57bc47bc37bc2,0x7bec7beb7be97be87be77be67be57be37bde7bdd7bdc7bdb7bd77bd67bd57bd4,0x7bfc7bfb7bfa7bf97bf87bf77bf67bf57bf47bf37bf27bf17bf07bef7bee7bed,0x7c0c7c0b7c0a7c097c087c077c067c057c047c037c027c017c007bff7bfe7bfd,0x7c1f7c1e7c1d7c1c7c1b7c197c187c177c157c137c127c117c107c0f7c0e7c0d,0x7c2f7c2e7c2d7c2c7c2b7c2a7c297c287c277c267c257c247c237c227c217c20,0x7c487c477c467c457c447c427c417c407c3f7c3c7c3b7c3a7c397c347c317c30,0x7c5e7c5d7c5b7c5a7c597c587c567c557c547c537c507c4f7c4e7c4c7c4b7c49,0x7c747c737c727c717c707c6f7c6d7c6c7c6b7c6a7c697c677c647c627c617c5f,0x7c857c847c827c817c807c7f7c7e7c7d7c7c7c7b7c7a7c797c787c777c767c75,0x7c957c947c937c927c917c907c8f7c8e7c8d7c8c7c8b7c8a7c897c887c877c86,0x7ca77ca67ca57ca47ca37ca27ca17ca07c9f7c9e7c9c7c9b7c9a7c987c977c96,0x7cbc7cba7cb97cb87cb77cb67cb57cb07caf7cae7cad7cac7cab7caa7ca97ca8,0x7d6d7d6a7d697d687d677d567d497d357d347d337d327d317d2e7d2d7d2c7d2b,0x7d857d837d807d7f7d7e7d7d7d7c7d7b7d7a7d777d767d757d717d707d6f7d6e,0x7da57da17da07d9f7d9d7d9c7d9a7d997d987d967d937d927d8d7d8c7d8b7d8a,0x7dcd7dc57dc37dc07dbe7dbd7dbc7dba7db67db47db37db17db07daf7dad7da8,0x7f7f7f7d7f7c7f7a7f787f777f767f6b7f687f677f647f607dd47dd37dd27dd1,0x7f9b7f9a7f997f987f967f957f937f927f8e7f8d7f8c7f8b7f857f837f827f80,0x7fac7fab7faa7fa97fa87fa77fa57fa47fa37fa27fa17fa07f9f7f9e7f9d7f9c,0x7fc17fc07fbd7fbc7fbb7fb87fb77fb67fb57fb37fb27fb17fb07faf7fae7fad,0x7fd87fd77fd67fd57fd17fcf7fce7fcd7fcc7fc97fc87fc77fc67fc47fc37fc2,0x7fe87fe77fe67fe57fe47fe37fe27fe17fe07fdf7fde7fdd7fdc7fdb7fda7fd9,0x7ff87ff77ff67ff57ff47ff37ff27ff17ff07fef7fee7fed7fec7feb7fea7fe9,0x800b800a800980088007800680038002800180007fff7ffe7ffd7ffc7ffa7ff9,0x801d801c801b801a801980188016801580148013801280118010800f800e800c,0x8030802f802e802d802c802b80298028802780268025802380218020801f801e,0x80418040803f803e803d803c803b803a80398038803780358034803380328031,0x805380528051804f804e804d804c804b804a8049804780468045804480438042,0x8063806280618060805f805e805d805c805b805a805980588057805680558054,0x807680758074807280718070806f806e806d806c806b806a8067806680658064]
private def rank14 : Array Nat := #[0x8087808680858084808380818080807f807e807d807c807b807a807980788077,0x80998098809780968094809380918090808f808e808d808c808b808a80898088,0x80ab80aa80a980a880a780a680a580a480a380a0809f809e809d809c809b809a,0x80bb80ba80b980b880b780b680b580b480b380b280b180b080af80ae80ad80ac,0x80cd80cb80c980c880c780c680c580c480c380c280c180c080bf80be80bd80bc,0x80de80dd80dc80db80da80d980d880d780d680d580d480d380d280d180cf80ce,0x80f480f180f080ef80ee80ea80e980e780e680e580e480e380e280e180e080df,0x81058104810381028101810080fe80fd80fc80fb80fa80f980f880f780f680f5,0x811681158113811281118110810f810e810d810c810b810a8109810881078106,0x81278126812581248123812281218120811e811d811c811b811a811981188117,0x8139813881378136813581348133813281318130812f812d812c812b81298128,0x814d814b814a8149814881478146814581418140813f813e813d813c813b813a,0x81be81bd81bc81b981b881b781b681b581b181b081af81ae81ad81aa81a981a8,0x81d181cf81ce81cd81cc81cb81ca81c981c881c781c681c581c481c381c081bf,0x81e981e881e781e681e581e281e181e081dc81db81da81d981d881d581d481d2,0x820382028201820081ff81fe81fd81fc81fb81f781f081ef81ee81ec81eb81ea,0x821b821a8215821482138212820f820e820d820c820b820a8209820682058204,0x829c829b829a822b8229822882278226822582248223822282218220821e821c,0x82ec82e982d782d682d582d482ca82c582c482b782a482a382a282a182a0829f,0x830e830d830c830b830a83098308830783068305830483038301830082ff82fe,0x83268325832483228321831e831d831b831a831983188314831283118310830f,0x833c833b833a833983388337833683358333833283318330832f832e832d832c,0x836e836383628361834983488347834683458343834283418340833f833e833d,0x8391838e838a83898388838583848383837f837e837c83798378837783758370,0x83a783a683a583a483a383a283a183a0839f839e839d839c8398839683958393,0x83b883b783b583b483b383b283b183b083af83ae83ad83ac83ab83aa83a983a8,0x83cb83ca83c983c883c783c683c583c483c383c183c083bd83bc83bb83ba83b9,0x83de83dd83dc83db83da83d983d883d783d683d483d383d283d183d083ce83cc,0x83ee83ed83ec83eb83ea83e983e883e783e683e583e483e383e283e183e083df,0x83fe83fd83fc83fb83fa83f983f883f783f683f583f483f383f283f183f083ef,0x84118410840f840e840d840c840b840a840884078406840384028401840083ff,0x8423842284218420841f841e841d841b841a8418841784168415841484138412]
private def rank15 : Array Nat := #[0x843584348433843284318430842f842e842d842c842b842a8427842684258424,0x844584448443844284418440843f843e843d843c843b843a8439843884378436,0x845684558454845284518450844f844e844d844c844b844a8449844884478446,0x8466846584648463846284618460845f845e845d845c845b845a845984588457,0x8479847884778476847584748473847284718470846f846d846c846b846a8467,0x848b848a84898487848684858483848284818480847f847e847d847c847b847a,0x849b849a8499849884978496849584948493849284918490848f848e848d848c,0x84be84bc84b684b284b084ae84a884a784a684a584a484a384a284a184a0849f,0x84d284d184d084cf84ce84cd84cc84cb84ca84c884c484c384c284c184c084bf,0x84e684e384e284e184e084df84de84dc84db84da84d984d884d784d684d584d4,0x84fd84fc84f884f784f684f584f484f184f084ee84ed84ec84eb84e984e884e7,0x851e851d851a85138511850f850e850d850c850b850a85088505850484ff84fe,0x852f852e852d852c852a8529852885278526852585248523852285218520851f,0x854585448543854285418540853f853d85388537853685358534853285318530,0x85ae85ad85aa85a9859685958586854f854e854d854c854b854a854885478546,0x85e685e585e485e285e185e085df85cd85ca85c985c885be85b285b185b085af,0x85fa85f985f585f385f285f185f085ef85ee85ed85ec85eb85ea85e985e885e7,0x86118610860f860e860d860786068605860486038602860185fe85fd85fc85fb,0x86218620861f861e861d861c861b861a86198618861786168615861486138612,0x865d865c86598658864b86488642862a86298628862786268625862486238622,0x867e867d867b867a867986778671866e866c866b86678665866486638660865e,0x869386918690868f868e868d868c868b868a8689868786868685868386828681,0x86aa86a986a886a286a186a0869d869c869b869a869986988697869686958694,0x86bf86bd86bc86bb86b886b786b686b586b286b186b086af86ae86ad86ac86ab,0x86d386d286d186cf86ce86cd86cc86cb86ca86c986c886c786c686c586c386c1,0x86e386e286e186e086df86de86dd86dc86db86da86d986d886d786d686d586d4,0x86fb86fa86f986f886f786f686f586f486f386f286f186f086e986e886e786e6,0x870e870d870c870b870a870987088707870687028701870086ff86fe86fd86fc,0x872b872987288727872687258724872387228721871f871b8719871787158713,0x873b873a8739873887378736873587348733873287318730872f872e872d872c,0x874d874c874b874a87478746874587448743874287418740873f873e873d873c,0x876687658764876387628760875f875e875d875c875b875a875987588757874e]
private def rank16 : Array Nat := #[0x877d877c877b877987788777877287718770876f876c876b876a876987688767,0x87a987a7879b8797878d878887878786878587848783878287818780877f877e,0x87c287c187c087bf87be87bd87bb87b987b787b587af87ae87ad87ac87ab87aa,0x87d487d187d087cf87ce87cd87cc87cb87ca87c987c887c787c687c587c487c3,0x87f187f087ef87ee87ed87ec87eb87ea87e987e887e787d987d887d787d687d5,0x880888078806880588048801880087ff87fe87fd87fc87f687f587f487f387f2,0x881e881d881c881b881a881988178816881588148813881288118810880a8809,0x8845882d882c882b882a8829882888278826882588248823882288218820881f,0x886d886b886a88698868886788648862885e885c885b88588855885188488846,0x88898887888388818880887e887b887a8879887888778876887588748873886f,0x889e889d889c889b889a88988896889588948893889288918890888f888e888b,0x88b388af88ae88ad88ac88ab88aa88a988a888a788a688a588a488a388a2889f,0x88cc88cb88ca88c788c588c388c188bd88bb88ba88b988b888b788b688b588b4,0x88dd88dc88db88da88d988d888d788d688d588d488d288d188d088cf88ce88cd,0x88ef88ee88ed88ec88eb88ea88e988e888e588e488e388e288e188e088df88de,0x890389028901890088fb88fa88f988f888f788f688f588f488f388f288f188f0,0x8923891389118910890f890e890d890c890b890a890989088907890689058904,0x893b893a8939893889378936893489328930892f892e892c892b892989278925,0x894d894c8949894889478946894589448943894289418940893f893e893d893c,0x895e895d895c895b895a895989588956895589548953895289518950894f894e,0x8973897289718970896f896e896d896c8966896589648963896289618960895f,0x8983898289818980897f897e897d897c897b897a897989788977897689758974,0x89be89bd89bc89bb89b789ab89a989a889a689a1898989888987898689858984,0x89e289e189e089dc89cc89cb89ca89c989c889c789c589c389c289c189c089bf,0x89f289f189f089ef89ee89ed89ec89eb89ea89e989e889e789e689e589e489e3,0x8a258a248a208a1e8a1c8a1a8a1689fb89fa89f989f889f789f689f589f489f3,0x8a3a8a398a388a378a368a358a348a338a328a318a308a2f8a2e8a2a8a288a26,0x8a918a908a8e8a8c8a898a878a858a848a838a418a408a3f8a3e8a3d8a3c8a3b,0x8aab8aaa8aa98aa88aa78aa68aa58aa48aa38aa18a9f8a9d8a9b8a9a8a998a98,0x8ac88ac68ac48ac28ac08abf8abe8abd8abc8abb8aba8ab08aaf8aae8aad8aac,0x8ad98ad88ad78ad68ad58ad48ad38ad28ad18ad08acf8ace8acd8acc8acb8aca,0x8af78af68af58af48af38af28af18af08aef8aee8adf8ade8add8adc8adb8ada]
private def rank17 : Array Nat := #[0x8b248b238b228b218b208b1f8b1e8b1d8b1b8b198b178b168b148b128b108b0f,0x8b388b378b368b358b348b338b328b318b308b2f8b2e8b2c8b2a8b288b268b25,0x8b488b478b468b458b448b438b428b418b408b3f8b3e8b3d8b3c8b3b8b3a8b39,0x8b6f8b6e8b6d8b6c8b6b8b6a8b698b688b678b668b658b648b638b628b618b49,0x8ba38ba28ba18ba08b768b758b748b738b728b718b70]
def ranks : Array (Array Nat) := #[rank0,rank1,rank2,rank3,rank4,rank5,rank6,rank7,rank8,rank9,rank10,rank11,rank12,rank13,rank14,rank15,rank16,rank17]

def original (j : Nat) :=
  let w := (((ranks[j/512]?).getD #[])[j/16%32]?).getD 0
  (w >>> (16*(j%16)))%65536
def read (j : Nat) := rule (original j)
theorem tableModels {h : Coloring} (pk : W40Coloring.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h W40Rules.fixedUnits) (j : Nat) :
    modelsClause (fun n => W40Rules.atomValue h (W40GuardedRows.decode n)) (read j) := rule_ok pk hn hu _
def members := (List.range 1899).map regionAt
end W40Joint

namespace W40SeedUnion
open W40MaskTrie

/-- Combine the facts of two independently populated ranges of geometric cases. -/
def join : Trie → Trie → Trie
  | .empty, b => b
  | a, .empty => a
  | .node x l r, .node y m n => .node (x ||| y) (join l m) (join r n)

theorem get_join (a b : Trie) (key : Nat) :
    get (join a b) key = get a key ||| get b key := by
  induction a generalizing b key with
  | empty => simp [join,W40MaskTrie.get]
  | node x l r il ir =>
    cases b with
    | empty => simp [join,W40MaskTrie.get]
    | node y m n =>
      cases key with
      | zero => rfl
      | succ k =>
        simp only [join,W40MaskTrie.get]
        split
        · exact il _ _
        · exact ir _ _

theorem good_join {v : Nat → Bool} {r : Nat} {a b : Trie}
    (left : Good v r a) (right : Good v r b) : Good v r (join a b) := by
  intro l hit
  rw [get_join,Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (left l) (right l)
end W40SeedUnion

namespace W40TrieSeed
open W40PackedBoard W40SharedWorlds W40Joint

def slice (offset count : Nat) := (List.range count).map fun j => regionAt (offset+j)

theorem slice_join (i n m : Nat) : slice i (n+m) = slice i n ++ slice (i+n) m := by
  simp [slice,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem size_join (xs ys : List Region) : size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih => simp [size,ih,Nat.add_assoc]

theorem populate_join (xs ys : List Region) (base : Nat) (b : Board) :
    populate (xs ++ ys) base b = populate ys (base+size xs) (populate xs base b) := by
  induction xs generalizing base b with
  | nil => simp [populate,size]
  | cons x xs ih => simp only [List.cons_append,populate,size,ih,Nat.add_assoc]

structure Prefix (regions width : Nat) where
  worlds : Nat
  board : Board
  worlds_eq : size (slice 0 regions) = worlds
  board_eq : populate (slice 0 regions) 0 ⟨width,.empty⟩ = board

def empty (width : Nat) : Prefix 0 width := ⟨0,⟨width,.empty⟩,rfl,rfl⟩

def extend {n width : Nat} (prev : Prefix n width) (m cnt : Nat)
    (amount : size (slice n m) = cnt)
    (cache : {b : Board // populate (slice n m) prev.worlds prev.board = b}) :
    Prefix (n+m) width where
  worlds := prev.worlds + cnt
  board := cache.val
  worlds_eq := by
    rw [slice_join, Nat.zero_add, size_join, prev.worlds_eq, amount]
  board_eq := by
    rw [slice_join, Nat.zero_add, populate_join, Nat.zero_add, prev.worlds_eq, prev.board_eq]
    exact cache.property

end W40TrieSeed

namespace W40DisjointSeed
open W40PackedBoard W40SharedWorlds W40TrieSeed W40Joint

theorem fit_append (v : Nat → Bool) (world base : Nat) (xs ys : List Region) :
    AllFit v world base (xs ++ ys) ↔ AllFit v world base xs ∧
      AllFit v world (base + size xs) ys := by
  induction xs generalizing base with
  | nil => simp [AllFit,size]
  | cons c cs ih =>
    simp only [List.cons_append,AllFit,size,ih,Nat.add_assoc,and_assoc]

structure Piece (offset count base span : Nat) where
  board : Board
  span_eq : size (slice offset count) = span
  good : ∀ v world, AllFit v world base (slice offset count) → Good v world board

def independently (offset count base span width : Nat)
    (span_eq : size (slice offset count) = span)
    (cache : {b : Board // populate (slice offset count) base ⟨width,.empty⟩ = b}) :
    Piece offset count base span where
  board := cache.val
  span_eq := span_eq
  good := by
    intro v world legal
    rw [← cache.property]
    exact populate_good _ _ _ _ _ (W40MaskTrie.empty_good v world) legal

def combine {i n m base nx ny : Nat} (width : Nat)
    (left : Piece i n base nx) (right : Piece (i+n) m (base+nx) ny)
    (cache : {t : W40MaskTrie.Trie // W40SeedUnion.join left.board.bits right.board.bits = t}) :
    Piece i (n+m) base (nx+ny) where
  board := ⟨width,cache.val⟩
  span_eq := by rw [slice_join,size_join,left.span_eq,right.span_eq]
  good := by
    intro v world legal
    rw [slice_join,fit_append,left.span_eq] at legal
    change W40MaskTrie.Good v world cache.val
    rw [← cache.property]
    exact W40SeedUnion.good_join (left.good v world legal.1) (right.good v world legal.2)

theorem all_good {count width : Nat} (p : Piece 0 count 0 width) (v : Nat → Bool) (world : Nat)
    (fit : AllFit v world 0 ((List.range count).map regionAt)) :
    Good v world p.board := by
  apply p.good
  simpa only [slice,Nat.zero_add] using fit

end W40DisjointSeed

namespace Disjoint0x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 32 0 55 := independently 0 32 0 55 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint0x32

namespace Disjoint32x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 32 32 55 129 := independently 32 32 55 129 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint32x32

namespace Disjoint64x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 64 32 184 112 := independently 64 32 184 112 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint64x32

namespace Disjoint96x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 96 32 296 276 := independently 96 32 296 276 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint96x32

namespace Disjoint128x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 32 572 100 := independently 128 32 572 100 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint128x32

namespace Disjoint160x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 160 32 672 83 := independently 160 32 672 83 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint160x32

namespace Disjoint192x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 192 32 755 144 := independently 192 32 755 144 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint192x32

namespace Disjoint224x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 224 32 899 45 := independently 224 32 899 45 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint224x32

namespace Disjoint256x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 32 944 40 := independently 256 32 944 40 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint256x32

namespace Disjoint288x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 288 32 984 456 := independently 288 32 984 456 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint288x32

namespace Disjoint320x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 320 32 1440 407 := independently 320 32 1440 407 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint320x32

namespace Disjoint352x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 352 32 1847 151 := independently 352 32 1847 151 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint352x32

namespace Disjoint384x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 32 1998 158 := independently 384 32 1998 158 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint384x32

namespace Disjoint416x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 416 32 2156 350 := independently 416 32 2156 350 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint416x32

namespace Disjoint448x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 448 32 2506 363 := independently 448 32 2506 363 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint448x32

namespace Disjoint480x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 480 32 2869 223 := independently 480 32 2869 223 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint480x32

namespace Disjoint512x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 32 3092 78 := independently 512 32 3092 78 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint512x32

namespace Disjoint544x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 544 32 3170 422 := independently 544 32 3170 422 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint544x32

namespace Disjoint576x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 576 32 3592 443 := independently 576 32 3592 443 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint576x32

namespace Disjoint608x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 608 32 4035 391 := independently 608 32 4035 391 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint608x32

namespace Disjoint640x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 32 4426 170 := independently 640 32 4426 170 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint640x32

namespace Disjoint672x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 672 32 4596 189 := independently 672 32 4596 189 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint672x32

namespace Disjoint704x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 704 32 4785 480 := independently 704 32 4785 480 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint704x32

namespace Disjoint736x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 736 32 5265 97 := independently 736 32 5265 97 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint736x32

namespace Disjoint768x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 32 5362 314 := independently 768 32 5362 314 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint768x32

namespace Disjoint800x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 800 32 5676 286 := independently 800 32 5676 286 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint800x32

namespace Disjoint832x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 832 32 5962 262 := independently 832 32 5962 262 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint832x32

namespace Disjoint864x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 864 32 6224 183 := independently 864 32 6224 183 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint864x32

namespace Disjoint896x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 32 6407 206 := independently 896 32 6407 206 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint896x32

namespace Disjoint928x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 928 32 6613 278 := independently 928 32 6613 278 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint928x32

namespace Disjoint960x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 960 32 6891 204 := independently 960 32 6891 204 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint960x32

namespace Disjoint992x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 992 32 7095 120 := independently 992 32 7095 120 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint992x32

namespace Disjoint1024x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 32 7215 476 := independently 1024 32 7215 476 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1024x32

namespace Disjoint1056x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1056 32 7691 371 := independently 1056 32 7691 371 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1056x32

namespace Disjoint1088x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1088 32 8062 406 := independently 1088 32 8062 406 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1088x32

namespace Disjoint1120x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1120 32 8468 194 := independently 1120 32 8468 194 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1120x32

namespace Disjoint1152x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 32 8662 226 := independently 1152 32 8662 226 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1152x32

namespace Disjoint1184x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1184 32 8888 228 := independently 1184 32 8888 228 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1184x32

namespace Disjoint1216x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1216 32 9116 563 := independently 1216 32 9116 563 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1216x32

namespace Disjoint1248x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1248 32 9679 171 := independently 1248 32 9679 171 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1248x32

namespace Disjoint1280x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 32 9850 240 := independently 1280 32 9850 240 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1280x32

namespace Disjoint1312x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1312 32 10090 452 := independently 1312 32 10090 452 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1312x32

namespace Disjoint1344x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1344 32 10542 259 := independently 1344 32 10542 259 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1344x32

namespace Disjoint1376x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1376 32 10801 301 := independently 1376 32 10801 301 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1376x32

namespace Disjoint1408x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 32 11102 246 := independently 1408 32 11102 246 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1408x32

namespace Disjoint1440x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1440 32 11348 525 := independently 1440 32 11348 525 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1440x32

namespace Disjoint1472x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1472 32 11873 191 := independently 1472 32 11873 191 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1472x32

namespace Disjoint1504x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1504 32 12064 216 := independently 1504 32 12064 216 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1504x32

namespace Disjoint1536x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 32 12280 410 := independently 1536 32 12280 410 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1536x32

namespace Disjoint1568x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1568 32 12690 315 := independently 1568 32 12690 315 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1568x32

namespace Disjoint1600x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1600 32 13005 416 := independently 1600 32 13005 416 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1600x32

namespace Disjoint1632x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1632 32 13421 364 := independently 1632 32 13421 364 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1632x32

namespace Disjoint1664x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 32 13785 613 := independently 1664 32 13785 613 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1664x32

namespace Disjoint1696x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1696 32 14398 546 := independently 1696 32 14398 546 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1696x32

namespace Disjoint1728x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1728 32 14944 372 := independently 1728 32 14944 372 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1728x32

namespace Disjoint1760x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1760 32 15316 394 := independently 1760 32 15316 394 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1760x32

namespace Disjoint1792x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 32 15710 447 := independently 1792 32 15710 447 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1792x32

namespace Disjoint1824x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1824 32 16157 550 := independently 1824 32 16157 550 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1824x32

namespace Disjoint1856x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1856 32 16707 466 := independently 1856 32 16707 466 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1856x32

namespace Disjoint1888x11
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1888 11 17173 156 := independently 1888 11 17173 156 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1888x11

namespace Joined0x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 64 0 184 := combine 17329 Disjoint0x32.chunk Disjoint32x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x64

namespace Joined64x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 64 64 184 388 := combine 17329 Disjoint64x32.chunk Disjoint96x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined64x64

namespace Joined128x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 64 572 183 := combine 17329 Disjoint128x32.chunk Disjoint160x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined128x64

namespace Joined192x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 192 64 755 189 := combine 17329 Disjoint192x32.chunk Disjoint224x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined192x64

namespace Joined256x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 64 944 496 := combine 17329 Disjoint256x32.chunk Disjoint288x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x64

namespace Joined320x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 320 64 1440 558 := combine 17329 Disjoint320x32.chunk Disjoint352x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined320x64

namespace Joined384x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 64 1998 508 := combine 17329 Disjoint384x32.chunk Disjoint416x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined384x64

namespace Joined448x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 448 64 2506 586 := combine 17329 Disjoint448x32.chunk Disjoint480x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined448x64

namespace Joined512x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 64 3092 500 := combine 17329 Disjoint512x32.chunk Disjoint544x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x64

namespace Joined576x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 576 64 3592 834 := combine 17329 Disjoint576x32.chunk Disjoint608x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined576x64

namespace Joined640x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 64 4426 359 := combine 17329 Disjoint640x32.chunk Disjoint672x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined640x64

namespace Joined704x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 704 64 4785 577 := combine 17329 Disjoint704x32.chunk Disjoint736x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined704x64

namespace Joined768x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 64 5362 600 := combine 17329 Disjoint768x32.chunk Disjoint800x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x64

namespace Joined832x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 832 64 5962 445 := combine 17329 Disjoint832x32.chunk Disjoint864x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined832x64

namespace Joined896x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 64 6407 484 := combine 17329 Disjoint896x32.chunk Disjoint928x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined896x64

namespace Joined960x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 960 64 6891 324 := combine 17329 Disjoint960x32.chunk Disjoint992x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined960x64

namespace Joined1024x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 64 7215 847 := combine 17329 Disjoint1024x32.chunk Disjoint1056x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x64

namespace Joined1088x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1088 64 8062 600 := combine 17329 Disjoint1088x32.chunk Disjoint1120x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1088x64

namespace Joined1152x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 64 8662 454 := combine 17329 Disjoint1152x32.chunk Disjoint1184x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1152x64

namespace Joined1216x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1216 64 9116 734 := combine 17329 Disjoint1216x32.chunk Disjoint1248x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1216x64

namespace Joined1280x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 64 9850 692 := combine 17329 Disjoint1280x32.chunk Disjoint1312x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x64

namespace Joined1344x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1344 64 10542 560 := combine 17329 Disjoint1344x32.chunk Disjoint1376x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1344x64

namespace Joined1408x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 64 11102 771 := combine 17329 Disjoint1408x32.chunk Disjoint1440x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1408x64

namespace Joined1472x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1472 64 11873 407 := combine 17329 Disjoint1472x32.chunk Disjoint1504x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1472x64

namespace Joined1536x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 64 12280 725 := combine 17329 Disjoint1536x32.chunk Disjoint1568x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x64

namespace Joined1600x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1600 64 13005 780 := combine 17329 Disjoint1600x32.chunk Disjoint1632x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1600x64

namespace Joined1664x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 64 13785 1159 := combine 17329 Disjoint1664x32.chunk Disjoint1696x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1664x64

namespace Joined1728x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1728 64 14944 766 := combine 17329 Disjoint1728x32.chunk Disjoint1760x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1728x64

namespace Joined1792x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 64 15710 997 := combine 17329 Disjoint1792x32.chunk Disjoint1824x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1792x64

namespace Joined1856x43
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1856 43 16707 622 := combine 17329 Disjoint1856x32.chunk Disjoint1888x11.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1856x43

namespace Joined0x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 128 0 572 := combine 17329 Joined0x64.chunk Joined64x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x128

namespace Joined128x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 128 572 372 := combine 17329 Joined128x64.chunk Joined192x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined128x128

namespace Joined256x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 128 944 1054 := combine 17329 Joined256x64.chunk Joined320x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x128

namespace Joined384x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 128 1998 1094 := combine 17329 Joined384x64.chunk Joined448x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined384x128

namespace Joined512x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 128 3092 1334 := combine 17329 Joined512x64.chunk Joined576x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x128

namespace Joined640x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 128 4426 936 := combine 17329 Joined640x64.chunk Joined704x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined640x128

namespace Joined768x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 128 5362 1045 := combine 17329 Joined768x64.chunk Joined832x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x128

namespace Joined896x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 128 6407 808 := combine 17329 Joined896x64.chunk Joined960x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined896x128

namespace Joined1024x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 128 7215 1447 := combine 17329 Joined1024x64.chunk Joined1088x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x128

namespace Joined1152x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 128 8662 1188 := combine 17329 Joined1152x64.chunk Joined1216x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1152x128

namespace Joined1280x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 128 9850 1252 := combine 17329 Joined1280x64.chunk Joined1344x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x128

namespace Joined1408x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 128 11102 1178 := combine 17329 Joined1408x64.chunk Joined1472x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1408x128

namespace Joined1536x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 128 12280 1505 := combine 17329 Joined1536x64.chunk Joined1600x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x128

namespace Joined1664x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 128 13785 1925 := combine 17329 Joined1664x64.chunk Joined1728x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1664x128

namespace Joined1792x107
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 107 15710 1619 := combine 17329 Joined1792x64.chunk Joined1856x43.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1792x107

namespace Joined0x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 256 0 944 := combine 17329 Joined0x128.chunk Joined128x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x256

namespace Joined256x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 256 944 2148 := combine 17329 Joined256x128.chunk Joined384x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x256

namespace Joined512x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 256 3092 2270 := combine 17329 Joined512x128.chunk Joined640x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x256

namespace Joined768x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 256 5362 1853 := combine 17329 Joined768x128.chunk Joined896x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x256

namespace Joined1024x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 256 7215 2635 := combine 17329 Joined1024x128.chunk Joined1152x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x256

namespace Joined1280x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 256 9850 2430 := combine 17329 Joined1280x128.chunk Joined1408x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x256

namespace Joined1536x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 256 12280 3430 := combine 17329 Joined1536x128.chunk Joined1664x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x256

namespace Joined0x512
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 512 0 3092 := combine 17329 Joined0x256.chunk Joined256x256.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x512

namespace Joined512x512
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 512 3092 4123 := combine 17329 Joined512x256.chunk Joined768x256.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x512

namespace Joined1024x512
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 512 7215 5065 := combine 17329 Joined1024x256.chunk Joined1280x256.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x512

namespace Joined1536x363
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 363 12280 5049 := combine 17329 Joined1536x256.chunk Joined1792x107.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x363

namespace Joined0x1024
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 1024 0 7215 := combine 17329 Joined0x512.chunk Joined512x512.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x1024

namespace Joined1024x875
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 875 7215 10114 := combine 17329 Joined1024x512.chunk Joined1536x363.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x875

namespace Joined0x1899
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 1899 0 17329 := combine 17329 Joined0x1024.chunk Joined1024x875.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x1899

namespace W40DisjointInitial
open W40Joint W40PackedBoard W40SharedWorlds W40DisjointSeed
private theorem span_full {n k : Nat} (p : Piece 0 n 0 k) : size ((List.range n).map regionAt) = k := by
  simpa only [W40TrieSeed.slice,Nat.zero_add] using p.span_eq
theorem width : size members = 17329 := span_full Joined0x1899.chunk
def normalized : Board := Joined0x1899.chunk.board
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem good (v : Nat → Bool) (r : Nat) (fit : AllFit v r 0 ((List.range 1899).map regionAt)) :
    Good v r normalized := @all_good 1899 17329 Joined0x1899.chunk v r fit
end W40DisjointInitial


namespace W40RiceTape

/-- Canonical prefix code, LSB first. Symbol 14 is an absolute rank reset. -/
def header (word : Nat) : Nat × Nat :=
  match word % 8 with
  | 0 => (3,1)
  | 1 => (3,5)
  | 2 => (3,3)
  | 3 => (3,7)
  | 4 => (3,2)
  | 5 => (3,6)
  | 6 => (3,4)
  | _ => if word % 16 == 7 then (4,0) else
    if word % 32 == 15 then (5,8) else
    if word % 64 == 31 then (6,9) else
    if word % 128 == 63 then (7,14) else
    if word % 256 == 127 then (8,10) else
    if word % 512 == 255 then (9,12) else
    if word % 1024 == 511 then (10,11) else
    (10,13)

def decode : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,base,word =>
    let (l,b) := header word
    let tail := word >>> l
    let payload := tail % (1 <<< b)
    let v := if b == 14 then payload else base + (1 <<< b) - 1 + payload
    v :: decode n (v+1) (tail >>> b)

private def chunk0 : Array (Nat × Nat) := #[(183,0x3b96998929de24c15904b1cf22dbbb668f73bbf53f0b1e8ad57e1c46848de07de5455ee590d237116886312c618e73134dd5e65ddf66b368162794e00563f777c47c4df1a0ffb0246888efd1d2fa6480af26d5bd681a28f777777676553e192f837a509391c99464f7a84328e076d19e23a9677772eb4499f4276d3d0696d6b094bf7a5a73d51970eeeeeeefc72a219ace25571c59916420f66eb85bee0177),(190,0x687b6b622b160013fa71fe25f93757de99fd1e12fe4041c89470c3c610019398835b3ad67aca077247c94777777b97763ee0eee0d2f4ee761af72dfbe261afd4345724e01a3a47f5421816ae83e7edc03d7fc2e0e4abf8d27fd841c05995156ae9d90974d3aaa761a360315a586c3ca6a240ff4b6519c0e02d2798e32e54ac453d67f9ddc3e2d66efad5aa085c200e789e9413d9ba022d2f9218e53b540c18db47748029dfc4df9d3e7d3f9d6798f72e898ff),(162,0x2ca50e22d4830aba0a590ccd0ac05eb3e845580223faa7c74ff01d25f674b828ca0738fb5fb4247292e38fb70a7cc9b682e55983410ccc023e83fd8b3eed42cb056227db1817cb684eba6d842231c1a782d3102908d3beeeddc16c7b732ba4f8b000437f167c5a881ff994a0ab99cb12c4e5e83181257ae18542a8ab7af20c6b097392e69e582e4223c3bf2e023c1647a39c4f47998e89d45c67237ca12ebd871f),(168,0xe8c4961c33c7aeeeb2fa7c2a509bc6addd4e1b710fd386d662788ca4576901ae8525da48265df5f0dc0417f89a637fcacb7c4b876b3f4d307060501d20b4d960bcc925589a908e6521e0dd6d08555eed292bd4b6003834f15a46c99b301a1de28776d0a7cc8f611a8e319e89773217d0b7c00fc85f7a26816efc6fbffb90623d0146e96afe2b3e1a07b71e3afba3eb7867937c3bfa12d891d250afdb3e79b5365ab6f1e7a588d208507f),(158,0x103aa9ca4963ebe33d3b7a76d1a6e6366e17235d91c9788f0a50d34f958a5035bfa3dd404ddc85f52149e308102fd8afe8bcd57f07bf3da37d0b5498852794084346d46f82e6e1ab8f721e8a5734f8ad5afdc90c4a520687cd5c8c797b78a5e9ebe79362e3c3e66466621d39a76ae72d76e071f7bb19dfb17802d7e14f207b8fafe7f7c3b1e7e890f493a5889429aac888eb808c01b5829c38512228a26142ff),(148,0x1077cf3c44a6b9a28f5f4e79660273302e34322400e71f0af1185991cd7b041ae29df488c688969a3b98798b0055f951ffa8c7ddb2c4edbf89bcdbe2c3ba65429291e0c353932d23ccb4796d8436960dc5e4d84e267ffbc069a0987742b29126c6db93807b482683d30b7efc5d1e85bc8cd1190ec30a192044bf699b5e78f1ff73f71800feb9e422919c82c92b43f1864106b4175c18de13dd33db775f79ff),(131,0x7d09cb19e1d1ecd5757bf64209192c7206cbf09802b173300ad47e4f0a5fda2f9a7bda96289e24f015e685dccad2fd2a048af0e196b3d2509ed7820ed437d4aa68c7b16f3a0e0cd53009fb2c9483d9f6359156ea388d456823057be0ed05310c1ddeba75ca0d768720e2b4e0bdb240037e6af75bffaf86879f4c3f54f4ee8a4f4d3a665c1d1b69661982f6ff),(142,0x797bbbae6747ccce8746f6a928b267d7b1885372b2166aaffbc5a27320194bc8af512d6dacb14ccb5c56851e03a3f34e8b7ece8cf557816a48357cb27f88e67ce0e917f18635b36a3186b49227ef65af7fda87c1e30ca2679808eead09233357a13d9a45f4e3dbad9941a067bfb97b0d1e0b3f86f27d898979f0d3ef578dd1eecefb94a7b928405a23939d5af2bddfcde3634052f72972dd55b7e474d75f7f),(142,0xb925cb27d38d99bdba1e56c7926a046b1722529e34f9af674aedbaa21da916d2c6acc75f8c21261f5c61a60143f778a7a4bcf9fe5cb19f6d772013afe527c4302d035e9d57d787db12c2bd52d3c5ef1d3f7abd8f626b3ff74daabe87132122b4935e0b21776566803cf6581f0ec9741f09625a1552057dadb615ec0047e253a790f1f64f11020be0167c5bb9af3e35ffd4d83d1e94e4a5b8ff),(137,0x13de7c4b419c4221dd41a031b33e6e2c99e885f69f75a3a12a2997c72c2fd3c8353f470605e8156fdf320d35f92f035fdabe3a5b1655bba81fbcd7bd0d473557df05b85a64a44cfb49368b2ebee3f3c3a5c950b92445519159e0ef5264cfda849d50ac66bb611ecd9bc06b80b07efd8ab66176557c4c3ec4a07f233e117fb6cb6614532322922d2ea0b0a575ef63a0a31aa423d7f5b59ff),(156,0xf9defb0a8dfb1068b681a279f5157189a7f5f1e779aa57970be85934e8f2b09a621ae3c463d5c5aa8ce70404f7e28f5102627bd9a83e4ccff65fc8a0d39080782a86eec4b48ebc2a525db76830efd7be72449bb63c3685c29a3bf0baf9279da6b34363acfb949825218c7964131dc2edc2b45a45a41347ee0eee0acf0bf7852db6bea47f7952b37734bf6acc1593ba556920ac2421d16af4b81a002ff),(153,0x9a8037605056a5bcf48b541785f98e22f6cb233ed45591729da9bcb5210a7ee7a5f6bf59b030db16d15e9aa8792d54b157d7808efed5eeee0a5bfab0ff422414bab119f2d0922df64d9e951d1a8353fc4d32d29f035c8300908f72afe2f40efc3a3d3b40fc95186c070a780d43ee4b06fbb218080fe8e99ae756f7cf00ee244bfe41d002fff89ad5ef92ac4eefd59f741f93a35226d6e17a4cf80ceff),(136,0xb8b0fb486bdbde347c735ec89ebdee334d0549e3ada07944eb3ba46afa60fc7b3bbd09aa2914c14f712bf7a59d1e556f9eb561e32cf4edc17b2cd908240fcf4f94ed5d27935fa21fe845b93f83047a1a2631562d9d533f0026d0090039ede3f8bb2fd617ebf05b0cd4c4f1f6c3b4daa01d28bda9e790ea25b1a3ef2e1c936d9ef85ac30180009fe0985fcd93f47efd7f7946dc8716ff),(146,0x1c8eeeeeef22ef247e2bcd457710bc2373a39549a34a3c53afab8279906ad14c31e23b205da3d8e307cb27fdcd7a7af31f7927220033f2ae4ab61b95a0f3e18689e5a7f339c9fcc227c1e93307855c5202794f4c2ddaad28b9d28f5baf55505fd49c5b584336ce7509c6d293eea129511e3da8feb65db7abaeb9f4a633bb551499e282f5b51682d395d816af60ec0087f01b73ca3a0d9bb00ff),(137,0x1de0b7fa6ba8ad48edbc5d8e62ab5136b7ab7edb0c23fa7a3bd53894683c07bdb23da4928e1a7ddc1457eae2ad28ab0099f8034014ad198d02ded7209e4e904884a0fa35f01be902e782e7cfa10aeab783e40b9050210f057eb6a6fa132b16c3e47a61ced39b6d1a714ea5b2f9a6eaf02e6a834fbeeb066c40703166ef5cdb53da0ad9bb425f5980086fc650a187c2b7f233f1beff),(148,0x514b17713944a19a0d110e41ee8f0808fd8aca4f385b165980ac118679e35b71586d8e21712f4a53c194710a25e640483ddcf2e65d7ada58a41b9e9f3660253f00ecfafaf9f4f77770807073f5fc4e7f3dd8ea9a1f4347df932d86193fe5d1734c47a225a67e564a92e06db4462df5635637c6d6c8589247203466c48163b32d043c6ad80e97ec74a9b6a3770aadf27143fb0cff)]
private def chunk1 : Array (Nat × Nat) := #[(160,0x829c810001fff16ac41f218ebe3a53f6db397e76fb358c285bb208dca44ab38f381420abea075dcb468abcc6899b14f5067f36d10c4daf6892bbeb10d9c500e9fac873dc1c1c001c1faffe1c01b7c009c1cbe4008a88083f9d7f5228c3c44b0884d6bc1b91b3be8ae329291bfc14b4ff36554199d6090bb6b5ed66b7cc0487e36f7c7a8b5c7bd7aafefe217b8f1eadf342ec78e5f8dd25d70f1458a60447358a067d119c498ff),(141,0x1ebcf2a27ee1290a4a8f4972d0f0a7be1b7c42547e7b93d1ee6d9e8a76952afb76851f69dcd739415e2b7f8d21ba4e6c746b1327d91e1c85ae51be8e61beb147ad8fc8959bea295ed290b0cb3104ddd88144fddda1acb3077f7bdef3ae780afe86f557cd4256e4b0ea900ec77206551618bdc733579cd4402ede06c85a0cc5ae24e51e7d7ce8fa63ca320c2df01db0e4f340587f5063d81eb915eefbf6ff),(105,0x3db4a97c6013edbb66598873452f8a090c62c22d4ab51fa0953c091d72605893d24ae369c947b34e2972a467da49423b9b5e81616be94ef1edab1598c2890cb94d1eb4f9044b057fdc0c551c82c9b05a8da75e79f9fae31881098e1cb5c95ea399a02a3fce8703ff),(148,0x173071a1467f0122fde129d78c3e09eb77d8e0f783fbab4b34d571c1c2d8fb3edca7b450ab887abd1f1beda95cc9c7c868bd191b69864df54fdf41a35973d1a4b52c10f54a0dc3f46b883c1e19cea1c15f7f19be1d8ddbfa5bc5b6b9876d62349f0d05ebf99314f5b7e07863cf1e41f15d51e99840efb33d05d1b7ed67f4e2c7bbed2bc8104fe9bbb035af0ca4818065e68fa68b6a8772e3bc45dc389f29eff),(129,0x152d0aaa93c0a67f02902be801c743dfdcf7f30cd38ecce86e5b558a399e61eed1795ca4dfec8e3cd8b895456f88dfdc80f9164a0d73ad77e3b1a28220fe2b619b6270723e10cf93dbef91dfc47a4f36af2ac6631393559a4d85eca865df4d36e787941ddd5be77d0679a58682d32a49e6ead6a328c84a9423a9092d95ebd6b347fb8566c5f15bc7209f),(157,0x6ac878cf6892afc73cead58c825348541e3074a9dcb9ad23d32e404310569d70221cf793141bcd54b5b79f4aa54d5aac25932e716e9260194b4c2c51122edaa871576ace711acb38a9483eb5b548d76cd06902b0140fc59ef90890df9ac35dffde13da2f9d3e3b39f34ceb1a8ecbe6cd351e1af934b2d4c4bb64a99bc2d342c6cd6b89b0eb76397d46259ec70889702d21dc45c6691eb7804f0903ad4e06db1f),(152,0x108159cd994d150199f8a1fa23be34d751fc3b305d7dc90fb83da3caaae7ca9ef8a611eb8faa33b839579a048a03f0211ccbdeb42e25bd7f181e782dbaa799d4023e6a60be6b33a402c7f95986919abc770dcec3c018e0f010e47250a891f51fbd29007a63f0de0c224f591cc32c63e320747b0ef39ae275519f2827e78eafffa5b51f9b684f5b500eaf33455f640a47ee6f3939027f4f9b9f3d7780d51f6dcff),(160,0x809e2bf37d840763b01e018c12ea7877193ff0f4106dc9f0db6e26b8fee7d1d4a41c61f82996b3b5bc69e5b80dcd5ae2d9c2e7b0059f523b5bee8072fca16c0002ab06b4b62bb83224a56b12e73456fbeeaeee0e137db114b0ddf80785fb4a20f237bea3f4433acf61ada1b82db4461f520f522d4cb27e7ea45b7aa78d05414d53d0e89eb4ee9e69006937c34624f086f6c57abed8d703229c099df),(150,0x1c04fbadfa032bf003f32d8cb55ce8e8c1fec9c7cdcf8cf5be853b5a44a9d21d1881ded9c45ac0f228c3e03aa3bfe8dce2e71282433c2c9699946bd70c1fac28574ea359790d1e9cf9ec94f5762e2eb54f48084fe21c6f870aa3d4e48b1fda5247fbca5bb5c16f80b001e9de961e85d243ba94301bcb9fb53eee4f7ac9260a38c7d99393f5cc90994a614b94f1a42500467ea6f20523ab0fa4c74424e1be4ff),(142,0x4137c441ff86a597424bf4c62882ae5e460753f5aa3698f07777e59bc5a9d897c6bdc5e3a7e3af9f5f9f8d995efde56642be4d3c7bf948bd3ddd0771d7a642e83e69eb9f3317faf46f318a601fbfe98b0aa77167feacccf20748e551801651f769e54de41ef1fe8feab0a8dc3a33dc34b14feffd5c5ebad2d81b11e996267c3b0d7359fbda9b1242f8508f6b7aa648288e945b521ee5f),(159,0x14b6c0df00ec7204ef2dcad0f21e1b41399e54bfc3805e0f637be7c2f2d48905a108d4a59f0ddf4c2afa2821f7899a9ca73faad08d83dccfd616b98614360ab3f629471f535c0afab5f608f344c01e39110e1406be4d822bed8c7da7693d85aba3576a055fcf783546aa7d5ac17812e37d19aab44956d0b70eaf1f7a76231f7953db63435608e5b0558653328625d25bef2e5e77958e8e1dea2b7f),(139,0x165f6512be0031fcfdf026ff9a6eee51d632dc1a59b7771c092650ef260d18574d33d7ccb42d8cbed78a99479a2c758498f2ec5d5921f819d5d5ef8d4789a209869999e9d2f60155ff4beede0231bbb1dddde1c1c70f803c43c2e2abe993f9979afc00038383bc3b947580300c5e1e0e7e80ead7557e83cb0f963e255b28cdb0ef52b997c52),(144,0x88348389624731787454b78e3fb1e3d65e918c6027bf491969be0904e406403c34f85affb98d5f6ec4ad32df7372da3ba15c6a269dbfa3fa8608d0cf337d15f1f6d62f11f6152dce156484aba1c6c5650428186fe23109a217e620ccad2e110d070165e50ec8825f250abdcf27a06dcf5f3edb75e85f469ea5faeb19f0dac48963dc102d4a5528327c636d8af4974f80335ab46ef0e90926c248e90961f),(138,0x6bf92512cd30514c2a85890361fb4be680ab45bae81a9e64dc6eae10edb7abaccb0729613be71c011950bbf25fbd07dc93248d31bcb54694f48e5bc6fc15c34f807866130121a49bfb56e99aea632ca75318b1f443e905676b2b9bf9c9febf73287f3d9040bd7ee0fc2e149e48133c053b42cf6117c377f4d4887063a372ef48e41e99b27d8f5d7c4bd7c5a7990bf4911ff),(138,0x3c3771168db1e4385623e287d65e1b26fdc8cbf73553df2f64b72c0a381af56eb0bc81e0d0bf56bfb647777720448c2741ed48285bc7bca89ac922d1e3dc9a8f1e198e6e0eeee012aefa506ce1ebc1b750a3069665fe7bdf2fe6ad1f2c3cf14a6f65b4cdea4f2ccc733e014dd2e18279112d476d8210e90edbe57cb9f6410f8c18a3d972ec4bbb4cbe75f),(144,0x23ec7935c8d2e7876238c08712fa2aad68b7695599f8af06adbd838182ce60f7d7b5966be04f3fe8f2fcd6b562da5d782ee6751a28f267b4b1a6d7b07b83f1ead0e7e53d01a7c4c6cad6bcca7583e8e4bef524d1a81ae2a80f42c9ddf2b1a4db61b26adb35f63ae6aeaf00dde5440ab7eee4257bdda7a043d90eabdc862401f0eeed0350f464a5f6031c985b84e9a3338f2cff)]
private def chunk2 : Array (Nat × Nat) := #[(149,0x34af566aec89451e0653fd28befed87d59e4df29e36bb59aaa1549690ed7481dc117078a112354329c3adc6cf0ec0a91fb4a3fddbb7a2a1a49ff8e7a05ea785bc0897eeee01831e3893d07d46a6fed95373e12c2943bc0002e103e0ee01cd7d2764da55a5475ee1acf56ebcf9d7e685e1a7cd819e39967faf1774bf46433257a9423dd1536e45d56e65cbf12280aefd9b716bf95985f6a3e783d348d5eecf2ff),(145,0xcd510b895ab0d882485709672b48b0d185220dfd4a6c5fac2b17baa356352b9d0d80b4fde1f118bc300785acdfbc9a3b2aed3d7df3d45e36e9e4178d473d8dc551e040b7bf23511df2796498360213587aacf96f432e45969e99a44478efaf1a3188bdb3c64269ea182f4805cff934a6a9cf38d01e18697fd9590c7e83c533afa4b4541311e3d615a6c92fe167d5ac10b5e26f423e1b9989b7edd235b2cba60f46c797f),(146,0x2a54bfaf86d58db34ae7199a78d3a19f8a9319c8b54dae323657c35a1e2282d2fc2770ec7a8b9bddde1c02900408ca85bc7444a041821dccde0afa57c33c8b723d4e7f0db429f0344e79359b1cb502ef03cda578df877e03c0bbcf5a4c75653be681d2fd8301b2888d3d8e0d03826c6c3b491e3e1904746bdaa69d1f6bfcd3715faecf39dc894aa2f59ad595ed282b9b92271be8c5ff),(129,0x8b36ea685d1444caf832fae6e7b146a5e5c665aa5eaa6972c30e3b98c22e259e976e7e73b12b213068569f6b5eb6254055ed534da0023f40d35efdee1a945f1f7c64acf241e7effb2eca3ebb0cf9a246f0497c429f497edc1f2d1529b5c50fb46b2163df4ef40d35e9225c94346752f18014fca0878e7c4d21de0e7c896f76ebe6f7dd21eb59567c7dd037a8be9a1ff),(150,0xeed4eb7759667749601be61095e1ddf9a9577059729e47337d2e0eaeb9be3328a6f984808e60493f9cc1a9592f12df669e69d90f7d05f313e0e010ee0c25cbd9a9b05ea1c40d09f0fbc3c8da7c3766523c5ae76ffee430cd2e1b7742a1a8a0669d349bd10035fa499f76b5b59469fa78abab3bef6759c6fe291bd8366b6918cc96bba5193e5b82006c571e4d44d397b37b5478f357a754a2b8ff),(121,0x128633fd2457e84b14d571400c96d19968441de1972e92c2a43fd7bed4d14bb98861c17a5b6e713ab771516fad998c0087e4075ae270a00474ff6f7d0efa972d62a4e5b4d84529edf8c558e1490041e67984be7ea423392e16b107d53f31f8d56d2aff9400e7f19eb6bf7f344477082072fa4557cb0f8d4fe74f617a4cd0a8e5b7d1ff),(143,0x1aac1f70a138ff01a1bdc061a300cbf55cd64da935abcc31836048bf5b7826187fcb33c1ca0e88ef054195f0ebf9351934d6b9f6cb9c708b43bdd4879b6c1b2aeb1f20fc2bd35f2afbc4dda8ddb625b9badb9e147f3b810235f80a14db79e939d8c374d6e3d7623d9049d92ed22e4fecfae431f5a1cacf82b61ee4bc0e9ce1d494a6603cd8861d7199eaccee89aa42235033d535ea3611eff),(150,0xcd23eecf2321c56f801f8eac89374214e5a09582166ce7a8f4a542c661ff573f6985e60e8f401a99262318d6b002dfb1693bbc103e3394eb54992263e504d04115f4c7a3740808eeeeeeeeee48ac257f79b90a806029f7d45a3d13ef2e194ee068fb87e2be39e8d1cc1767e4dd6a940ae39021a9d2a79b1f7708203bb909384cfe4c1bbe9a7e13ce9cd5d84b7821b48e36cff),(138,0x209e0cf777f779c6b5b8e9f42b4e907ffa022fd8aaf1f3af8a10ee64f318cdb3eaf2b45ee72d0daad4371eb01201a4fedb586346d23b0d0ea89714103e9d6cba9a9e16955c747f65e31f649c5049b6ac46031b5897ec2cafd6f026e36dc48b880196f50af5532974ff507db5a41f8bfea46f89f308ebb7bba5410b9d1794ac7722b18014fc4ef881fec257e008c200169f273ed34ff),(150,0x3b24eb97e4d1c325a114c09e134afc11cf5d172f9fd4a307f04431a7e76823cda9f29cb967d0089f995c6a36f668dca02d3ebda8cafbb908f9af4890eee04a350ee3d49e1bf78fdf29c25aab7a530fb005eba873a25536edb0399818f3596fcd6f96957156c8be5d8f2998a55c85a91dcab7604eacd963e95788295deeba2208c3f70e8090ee59dd0b7d4d6b2528cab66f49f682ff),(132,0x1816f353e5ef2aa30b3ea9977a20199782ef437a8bc7385bdfae73f64bbe1df38eea63a532dc87efe9771a6f897e15e49b32e2c2f026fd42a02e3ffc99e2324232da5f2448d8ff85183e821702b86c3bc931b37df725bd8dbded01f78167af1937bfc0eed64add9c52d704830ed32d4dbe3be6a180b5d163c15ef9f10be264b0191fc25f02443c357f827b0df778eec630f419e8247cff),(141,0x3fb4a7a002bf69de89403b6d9850bfbbb0824bfc2f5d19f9973313df9cde038f35ceae89b4c483f919f287fa3d2bad53f834a04f4dfdbac03c7f256e9e3f8cfc3efab3047381c882a8a8ff4d14f760ac3fa1ed232b30215fed4a5cfdc3246f3e8e7e2154cf58349528c6707ea1ccb6b4cc8770dd9a9e507e5a69c7c339f15ea66fec7807cfdc81df980f1e0070e074dbd1ef6e8cc5b70ff),(157,0x7509b00d1fb918e47721442d79b6c0dd14cc7c8e00f53a50e7b7d6a037d99f4ef7c82ff2eab148a4eb01a97d695258159311f2d3505f314a8ddf5a3e194360766da36936104c5fb953214a6a84fe293de98e0ab740b0ef840991ecacde131d066acf2bdf6de94fb959bea8bf48606f07f5c7ab6a747f3260429551573a80cdab3614e9634dac6392701249a689f683faf76ab181938e70c711e2288c41f),(156,0x383fd1d02c3b0b7c4fcfb5a50b09e24bada026bf88ec547bb5f7ce63c7dddc22cdea180c57524c7d848a30811027a07877cb2dd2dfbf5a2a665d9684f68e84b89089809ae506bee9ae6db73f9206095b8f12968d1b92256a7b8f7c24bc35f46581b99c5a3b9dfa817efdeb6567453b9bf69e5cf2e848688ee0d7f56df5139479e50de3097ec696f8abe9843edf3ddfd0d4ec2b225aa4ad26810f0290715b4f137fdccc1bc6b4a66f),(156,0xb974f9a68f614f78141c6425e8258f7d649f06919965bbae0b86f19b787d93c21e1bb6cc56702380d37ecaf9d95d4a23fb2166741eec07020438043b0bbbd15e198b97c21eeaf6adda74b7ad7b42fbdbc6388a15ad5252f5779076d072962f85aa3213b2f82d76977e46992257c04e7f1572e87754d3eb06a6e6e5590a28f784db6f7c85b4f6294a2f76cdbd9aad02820f4550ab0b16550c85c2bfe9fa568819a5ecfca3f3b13b2ed24f817f),(142,0x60f97edde609a361d30599b7d5a02e6092ddfd4eaa19b941354c7576f54ca50df172b23cfaf94b897f83000104fcb1e02fc979907f068f9bdf62b0283dfbecc9f2b15289857f99f9f48cb30c159704aefff423810986bb0795cab19795c04d24ae146d814d52c2d5a23bd3315d85f0d5c5e071bfe6d0ef843bf5487797640091f0a11de1c01e0dfa1814ff0eee9ecff)]
private def chunk3 : Array (Nat × Nat) := #[(158,0xef93895f9e3eed51c1e89431276057433e3892fe5ae31e851f36e2e6de444f8f6ce7e1de187df61d1415f09ef3dbe0a13f2da288f29c343eb5cab2d5001dd9d355a2c60b22bf408f331bdcb1365bdd24d2fb515fa4bf050f14ddded350d61c7c15edbe7221688b82b59588d40624a7062bc15409869989e9e45bc56c0cf04dca190c1f82c0077f8db2d73620cbf736497c8860acfcf2ec26f8c8b644c5c1e2ccf219beae8ff),(142,0xa3bf600a56e30926246dc430986e6df3c6cf49a2f0b05bf1ef1d7f14db2919e4379202adae49415adce6bd649b41c2be38afdbcade0f71309f8a0a69cd61ed9a1f7896a30794abc9e92e7b33781a040bf117d29e9f60c0dbfb53dc55e3dbfac867d932dbef2f45bd17fce3f9a94915f2af66b28d9ef824c0906ba8b3eb99805706fa6bd67bda7b94a2b6f2ec0487e463c381021ab5e80041f22ff),(128,0x6c9c7d569c1097b41a70747de95ab419e526d9173bd81167eb07c71ff4f51d77b366f3fde32cf4fbb5c96af1482b219954b14909f3d68a7d5af0a775b4db6a7a8b2df4a1530ad8b847889f46d77a56aabff038afddc8fc0088001122963f7b007707729c1c8f00643fadafe51d23c81e32f6359f76d75c6fb4bf2c2f72e65835e32f56e9781cfe936e6bb4f),(148,0x52617e5cfd896b8f2f819eb94bddb90a7d350743a1414d5133ea50a1582f2fc1a75eae483bbc43be6c06a63ecac2c3989afaebc09fbef68b2b72c37b81b6f6f61817d95a1494482cf46dd7a6d9fd3159b320f2523fcb06d45cdf6d22fcaa7bafcff6490431ffcd95e507a2115aa3853f8822186007e0c03c83cf7b1790530f6ae759bd24fb9351b4d5e1413db86431261fc8d6bf71338d5ab3117c33c14b4a561ff),(149,0x34459779635fb5acab35e97e065dd3258237527c8c648b1678ea183f6b3ef70e5df79aa6b3a219dbf7d656ab8102294877413c66f2d79a9e75977c4c1b40ec577d870256964cf1cd11fd8b5d3f5b74faec3b8b6fb15e2612ceff2b4df05d97c8143a62e921c3e98942a41e775345b2d27c2f23b68b5005cfefa14e7c64ef2ada3f2a86de84f1c3e567dddf0bbce9f79a46cfca7bf58a63cf44c5df7dd219155ff),(157,0x3da0c7c0b470b85595533ee73c80470825022a29836bc3caab8db2207fa1a80d091039448cbe03407f3b35c93ea0c4450c778edfbd9d5110eba3592cf6c4030f3f998c3e26f5e620293fa1023cbe36f26e2deb9fdbe2a3f744f177ac7c535be904eee472f7fee4596721e7dd8ec5811dde93ccffb1aeb50e29acf43efe0a5f385ac09db64b82be480c2fc30fc514c850e988a40fff3f067f810a50abd9faad0285aaff),(155,0x8be475b21db62f6fe195ac0187ef139a43aeafdcf55ec86d7ce1c21b83b001813814f9001dc00001ddc1f15ef1bb715e9bdbf1c37959f547a562f997846a93fe0af6cb20780d41d710569fef6bb199b7525dce79b781beab840a43bb8bef9e347d142b0546c11ec5bc5aa5e02d8fa6f773b26181a22196bc71b73598d82990de1eac9b61da771b3ec0308f8228cee59614ebb5abdfc914bb9d2eee20ec1ec34c4b),(151,0xfdf4786a2211b8b6ba8ca624c4470e812134802576f53c6eef296b4f8360ef3000df8f3fb3c67b81d5f7b7b26e0d08dfe83f7f25f0249100536141547c04819030768e7f8356b4005b85fcdb2f976df30fcd995b16f2553913c52c4a812afde09cfc6c57c4678c90f6ea4bcbfa7ab710f3e47788777df7bcc7764f7f90c7949fbacb37bfcde9b7287981ac0e876e218263c11d16912aef8536d370005127f),(145,0xa9eabd101fc1b0ffa1f215efe64200fec58f38ce47a2d2ef939c97f067019fea4b37a941a20867c36d0e9dad44ce713907de26dcb5aa033df85c98e28a88a9e1b8591f42bb83bbb028eee17c22d1f207eab86e54b38cc8b8da749361be9b66741e6190844dc16373f98ec6b4f8d5d87424e30399f9756b469a89b39cd62566f4e7b9d29b8f69557f4793d0034b2100dfcb7e435463e4afe6cf97f728049d5ff),(147,0x594ea1af7eaceb0141f98cf78b9c022d891f2d7a4c35ead3380afdd741f40efef57be6fd31c683afe230522e91f1503ec50d47e435fa205f6bd366532995c8362f20f31d937c38da469f13078b6eb26cec9b36ae80aefcc54b72cd61aa205890df9dd57b76567c26bf3c61ef135d15cd3e8eef071855f2a835d4ab2ff1f9857be517b7256f5c57f240f5989e0e70f67cf0ad78a6bbab8ee73b132d07cb38c4a012df85efff),(119,0x30e475cf1ca2cbb209f405ee82841206ac5bfa7a046a49a7a3a32720d490a12db34f6f37794e18d3b27f33580f35d9cd9e5f14800cfdc2225f4529c19010ef11c04ed8b72f7def2b8d77770024fc5f02f0688c7a3938ef167ca5fbd80326fa97d2f68d3df2de8c9ff),(91,0xa15988caac504c08c887c7cfacb92eda267e8e0a033b24b42372ddb54c38324b3c6cbcac19da384de2439a732c197a8335d6ccd0b92a6c8278e633de6aa74965504e146551ad32c20c29a35532d803af7f),(147,0x329ecad822f2101d5f839798fb634c632a027216e8c3151f8a1f63d3be4cfac7d9bd8eeee047810bf0588fa555992e36ef0eef5027a83d65da437f39f0343ae6665935caf5b2bb800138fd373a58cde50a81fd11b6643763ace42854cb5314b60a28a497a515c08e5231b10891bad3a6359241068b3e2da848c90805f8248e5dae4c3b288f8661f715716dcc42ff),(138,0x1db9c97120973e99ad4d31b79ab6798162d6fce37a50169fe5a54eeb4e56a35d5df63afbdcb2a7e4fc48647fbc3cf81ea82fb3042b8cb86326784027ce310d956e1aa5151884a54a4e7219ca9b05ba63e43b6da3197912b4cb39db160143fcb85dc71f05d01f23600974f5f288d28df4cdc1e32aef32c6894d67edbd6572b91a2f7d0c4696fe27906a30da1504da4d1c794abb16fc0f75f),(150,0x44c4ec60d5f07cdb3eebe06fa2c6644ca237c640277e5d8df9f150735d36863e87b30fbc0404710bc062c895fba89633e145cb7394f01beec077821291a65345cb2bebaade77007c2f2e9bcc5ed3591d5c43407682b3c86bde3ca1ee18437ce050ef910de004bf5c7574c1b8dd515129a66df2cb678b6b75373b9c975af74c092d2695a262db17bdd45def5f53ccdf8ef7133e547d64ca6504f2e82c43c9aa079ff),(143,0x159bc566616ac54a89bd51ffd7a859f08a9a74583bf3c294f27b225f8c7e9748c851ed01e0da1a80a7d03a5fc6201b695dcba03ed37e038351340ffd233f9b8ef4b4a821a169f7ec524bdf25767ce9e937d5e11806b8c7704b318ac2bcc461e6d26b05ef9b7a5833c09a600c02f7e498589d06138501e2b29f4e588c21013483e00acf3278ddfc17d1c739a7da1fa2ca624bde08ef00a32d5ff)]
private def chunk4 : Array (Nat × Nat) := #[(152,0xca806cfe71365f177222c00316600a757b7393110390a953306d345342c236c41d32347d36a54e84faa615080420afcdf76300fdb557c6641f3693b34d31cc7d36380db2a33aaf197c0d545bc1ed95e94c7da6c2f66481a2fd5b03becdbfb16a96b6df5d550bdbde8ab180bef3cc4144b5bf05bfcbad828ec47cfef60328d4c7f72dd7d523beeccb975d33a2a2cd2c0abbf20f600409db9e5501c1c5efc65f2e785429ef22ff),(151,0x434121ec4b6584f5749bb26a4694462a78a618f6c0c99856d340b97f0afbedc9f1124ef6b0fa779e89b67423ef009ee28fabbdf81cb7c576cf1a60cf72d45ef7534c48ae2f127b34f4d7c28d77cfddac5a0319a5c2b8f32957f1ebd7a7b60cd608b51a066bfa95691e01dc1c220000040767e21f1404e0a031db49a00adfe2be6ee3f24240b6a1b5334f7ae5df0a7b2625317d9735d570d377e606fbad135f),(170,0x115297a7725010c034796822dc0b3519a0b821f38bad1a8966d51a277e742ef8318fc810ee0cace9a22721f6690fbb800e4c4244ebdeb8638050058178b420a6403d08e900296417e0b67bee3635d92beb5ae7e670fdc3499feef06b0bc5354f70b638f2c955f0a803c0667f731a636eb01c0b12d69f0526f7d46c4433acc39dc3c513f89ad691f1d94a5700e0027d82c364a035988bdc39bb2f238686a75eb35eaa404625f6a63c5ff),(161,0x29b5a7195f169179e159de2d4f169cf4ea6d333026d35789671d1ab3cf4c15393e5890512eb6f326eb29945316cea03c37d993f3a09e552b1520c03a7e31e54fa0d01beb933ea2dab2dc90e2aeb9b6a9b1bef45bd7121f89052becaac536e56938fa8ebf6b74fa1daf138ee2196cc6770cc41516443a2c5397ed47dfeb349b289b9da08d63ac5027c03db35d297202f5fb46b37c73a8ebf546b4e4d2368522c18a72e62bfb1e915a5c557179e329560a1071ff),(154,0x433f009daeef1f5b879f869de81170ae2bb7baf4bbe8db0be294273e05995fb99a299619dd64745e3cf8cc2fe97f06481ad135769823d646a1b8ad24efbf86cb0815fa4f52ac97f0383844039e67f4b2d58531e1a2879d174b632b83dabc20ca99bd2d85177405789713568b32fd1768c6e3e5c91b7c8846138d54d1e62f02fc9e4457d16c54aacf6ac8df7b315e9503ca38f82c8ffcb436f842a5ebdb35f16b0ddf3e8ff),(147,0x89dacf5ed370f213e9986026e1c79973ef4a3df18f7ad2ae67dba6d8c1aebf2043652ece4d543b6d50cf54bf638ba059998ea36d7a69bd71ba6989572a185f064c99f481fa7836780629f9cf2b79ca4f6732f7f87a15e77083cb0e2db5a9602acf69db24f12d604c5fd8f2a684fc1555d9641fc82be33ced1afa5680f0d3ead0a8b6ad8e60d830a099b4802f1df811ec13483b75c87136ca820390939c07b453e692fb07f26ecf),(159,0x95eb1bd59b955521d9642b0bfc501f934a190bc2b1dbee50774f3ed3c2823ddd23034e149c0bcadf216458b6a322cce91791dbfc5eb833522358010fe3b32b8e1fddd551e0dc379eca20aa448f9756bbcf94ea76b00cfad8f3dc7d8bdf9e00fe70f494f6fac0b297857f4ffc925bca475e5ef68eab47b9357d0bf40747e36f2c08f395b781e21001c48018cf087002383c38000121e1f6fa89f0823824482a8becff),(102,0x297583aca8f2f12ddb6bda0bd96d10763d02d6e1041daa094d54fe491d05f487617885f311d93c5d7fdd214b661d32cd41a308987a59d4a5a8447a49c8a47a93f102af6c6299ad78cc53d2316448ba8bcd8df80307ef0fe732cc98f91e103f66a1f3a3aff517aff),(157,0x203f06df0c06e30bbe5bb1923b18dfc203dcfbb55b3a771ab82ce21f83421d9337de0f791e603efd6c47e53ddafb4c9bc79ee69ae61313740887f1b8eb86bba84c362bb14e3a3da6d02b602322197e8c995e18783aacc199106e2967111b7c4f245708775f41b018d26af5e4123928d13b34c3c69e8c5da7025020180cdcc29ab271106b94e8e3d792919d2509f3499eff),(147,0xf92c6efda81a0fd7355fb0dc98ec763c540de4d9590f7eedadd76791fb72bc84f58d7adb6117e9aeccaf4cc0a1714d7fdcb3e4c2b49088bcdf90e74e2945a0c0501193dfd52dea1f4781202e164bda258885698ddb0d06dcd1fb0350ac0e57f40f112cdbf8ba1007fd34bbec555ec504f1323bfa5727ce7d7b84c2891a4c20fde897034f36fdae0e000bcf897a8ef4ae177ad864b400cbf8e08d7ff),(137,0x21c45c49177df5f167e59e05717b9661e8324f498ebf6079cfc0d34f9971ae26d02b4cf3c0777f56fcb63618a43edacc9982398eb8a3c064f6cd958f26be1151a8935e7f93fb14f864d5f2da6d53cd2fb11ffc7d48073dcb1cf1f7ae20bef50ac1f9f615b17dfbf6baac2a41bc541b1ff2813d7b63e906d82b41d158b22eed90e79387b36eaf7a6b249de6299977f07e4179e8b3349462d94fcdee51992c45f),(158,0x136018086620aebfc2f66d4117bd8fadf37c26a84881c02c407d82c7c8bfed541a62e302cf2a3e6d81afe353956fe62349ab864f7521b9b2d5e0964c42f096c0c9c2bd4b02d9fa50580509c000a7d7f8a81c32bfccf846ee02790f8b13dc51fa250f1eb6e15406a583b7247ef4d1ec2490d29ff98a6ad8073ef49c178e3e8557505a0c05b7ffd833c2de4183b1d8ee00ee10e000018b7e3b7d7a39090f128cff),(157,0x3b34ba0ad72b969185e2472504f955a7bd4d5fb55a83106213e80c2ff4b457ac3ef146bafa032284a3b91dc8f80bef30e31dde208c02ea66a562071cf207f8bd6055ac2547b89c693f6d6fbcbc196b5943dedd3906e2bd58f98bd87cf0289fd26382557bc13d9afd6179b0eea5d0ebf3aca78f9ee354b6f7ae3979570b297e87910df4c3e79f556b75eeb4f4f454e1f7408e6388dcac73d94d91f2c10e7afd1dc26d49f),(163,0x30b54bb4db853c63b12a976a57ee461ac5d864d0ec0507ea265414af0e0aa1bd27a4531c65bc97e81107876d251352c87b2c134dcf7a7a5278a3c449cd953e161954472c860ec395cbd3625da1eaf68bc6b7c2dce7850f183a7fa21a67bb5848c46e8b02d586d0f483dc18b558a97706ab04fee1a27f24b76d77fa84f59e8440c67f40f6acb40bad8771af9c3e1643cab6cedea3bf9180af79ec104f896f0e0d96be837d4f6c59c02f27f),(153,0xcef337861a9128a9f03efd3889a4110d82bdc68f720f0094c90f0e9263da6ea3c25e45a8008fc2299c3d3e42316520db73d5b6803a57653d7b0d699e87c408892eade597d82fb54db06f0280beca7fb645d6314ad53d07a4d0a9cfa6d4f25cfea780c6069a964c3b25adc02f9fe4f6fa8ea4930eb5bfc73c0e16cf39e0444140430285eed73a605c12d8bf9398def990cf1f6942c94edf78fd1ea7c3612461ff),(157,0x13b98b265ecb69d9ca9166154d01d32a8949a842d1f2d2345772f12235ce357ad3d665013cc6b7b8b0603c3f819790028ca11de09e73d11733a03b91e1a8200399ffc785fa18420576f857fcb5743d98de4d8d48b79c63efb1981deba21fecd69e021b3322c7695f095758ffc977c0a67f9305bedc8bbd3ae50108d2b89377887d3f9de1c1ddd85fb3192d377444323f213480c7fd3dfb62c3efa462c4ff)]
private def chunk5 : Array (Nat × Nat) := #[(148,0xc27fbdadbd6a0983bc403a4eccf82a18470777723c47d52de24f00c257f7accbc3ab9f416deebd7c99e10eefef9a445da95527ba3c4b59a4ade16f6f0411fa5425fdea5c06029a05e5ed73c6b4c3eaf2cb6251b5b7dc11e15fc170b87483f941b2a950626188e67fbdd5d88f19f7d01bf79e54376bf640df3671d1ec713fd3ae90a5ec5457804cfc0324c04c0fde3c8b790abf55d940032f8e3e45cb213fc77d813939ff),(157,0x1f732fb7959eb25dfd92e684ab03d0b10fd9875add4e2184a95eeea511610e94137bf9b7b803efe9cea5509dfb6c1a7fa881a108f94cc994a1a889f648cadc89403724506859a1a9055b3545443233d5aa5a9df9490d8519a095f968741b01f9fbabf1aa1b8383b1da1d93c255fe67a9730bfbb31b467dd9f137c67bcf0adf58f1557b4a9b60c910f650d2054934b4348b6cc999e14bb4690b0da6cf),(145,0x22b0281fa15c8efc238f72d0685b9eb3bac2a6cf9ab32a336828f26b955360823efe5dd257b92bb19efbd92fac8c613c659be50013c37115eb7707362675b174a727d51e51e55666b487a06ebf8cc34e9178606d63dae31d9f4234ee111c1c01a205c21220800e5699763f62f68d33e6c10f738f2b7eb49af8547b7f02f079b19be8cf5964ee9e21d962530006ffbad9b4e9c758303ff),(153,0x55441f79c3cb458ab5480d38746bc3e7dcf6a374c2fb80d6fc6bfee5a1f7ee69acaf8e2d56bb1d3d7cc6b7a81edaf10b7595efd8a791a2bc995006905de96dbfa5bb002d888bbe9480b09765a092920e8eca14890d7b34514c31e39856f0aec33578b75a00abff4de1ffb6593d1473eeeeec772011df11e897dfa44a286d2be9a25906e6529643b188f87e43977b75f2cfea80f29654a15d7bdd95e228d0df84bedd4faf),(158,0x38e42c9a3544af7bd330d0ac2cfcc9f5e4f11781e30587a2ce3f23911a903c0257f4af2cdcb655af64f887182efca7c4f6381e70d817b5527f1e55f57bbcf5bbd97c1d3d7a40e9ca489836834179f2c4807a2b867b3ead0962c5be534eedc297d330709602d5fb55e6b4a348bfc5e9f13b4bd91d619784808b7a16ddb93d4aeed4060ed649bc9321e51d96b583497d595ab66d38262cc19fd4a9de11b56851cef75cc6f9ff),(146,0x649444f93befca4134b66c6bccdf75112b218ca5ab6df34be0ee85aafa93a696891d504521664b7add8291604acbdbeda8d16aa4c5b61f7c4130015fb37424563aff146efb077b3bcdcfb5781d28570813bc397b11df2c65a2c52fd53c2bdebfede4cd40ba1834790649bb7c08d86595012f896c47b29584918c530cc0067f49f4a0faf7b9bd7b1da47dbb067b1931ede1ac58ffb46a44f24f79e1d192a78104deca1ff),(144,0x195ef7f021ef1c146621da6da47a0956eafe2432567d41fa1aced43be870fcf7c6f10bc76fc5e52fe52e66aae725627f36b596e57dd3c79b9be937025dfd9be285509afc465cf8f96e35e79b845c8183e00c0708a3c638fdc7df56686fd8bdcb4f967852ad1b1ef649c4fdb2ef7357a73d6609e087bf49cbe9d0cab192f08d57edbfe49d1e63d94a0d69b1f90635b26b12dc6e7c568d202c5ec41e0a2968ff),(139,0x294eac957e682da362a940087e667efdfc9a6bf29e3985f3af7806be6dc95c41c1e106bac1cd1ceb2ed71389a57f827274b96adf8594e0aae15a0c9f3ef16bd197faadca42c3d3e6380547fb24202ed834ab569221ea8a3784c8919168bc6a2d7daaec08bfd12800c00ca058a5b0beb266c9537daffcbccbaeca5f2ee4994eb107e16537c7b96ab7e80843f8d91c9a7152dad0bdfeeff),(162,0x1fa49c2b399685b519caecc4863ccde9184120583f48f6265211d5dddfdf708a380102cdf06bee1055e66f3ca512f97be2b9925224302ff441fa12d3810ef8bf0ccb62c7b0f7d4bdf4e04ddbc9690b780aafd06e7f00ef52706b6a92a5b53b4d672c6ee04cd0b1ae0d08649dc24f30655d8b187f04d458ca730d2a92b7b732574948569d80c64330bc597f66df3d07d7658a671e6c098e7916ef62615b18a249293ae45b446cfde909a7f),(160,0x6eb97cd9a9a903b593438075578d3e93a15ca9a365a59a6a5c5e3556e65d0dd2a76699968ba5002dff4f42b05dca4a2fb8000004908fed308511c8d1ff5c6b3190e189d4ed38120379bebd8bdfb9e27934e5e287d4b71a568af82f66ba950e945f867cc60663fb91a7b593f380e1dcf7a8a0491206b5ad6b2f48de65901c6b3c6b172219c5691bca6d15c0354f91328b5f2abe22f16dfd3b0c95be5603bbd0af8b4837d9442697f),(151,0x33be4f947e8be13e86308c6af9dacef9131ecf8ae1589daee2ab075a9e0f7c0f37e655af059d30886f8f6ee8afb3f08c6378c3e51e25a76e225d8c6b8c288b356fa4aa22c94e99f898f7234322aafa927a4931b06a40f76d31e79cb7634cc2064e8278d7638d97471e1da69ed6b4efaf0199fb360ba9a177dfd94ebee69f31032b094ef95bab7ba06aaf8eef467baf564421b1ce963fbdac46965946a89c8c8d61d9bb05ff),(158,0xc1f42174f111aaaf6966967ae16392e770ed7f2c7c7d411412a12b6ec2f06f3a7a3d32a66e60b91617cabbeab9d3d2724a35cab0998e33e7e9909e5f3cdacde0263f777009c05b0be7b0c8225ae7f45dca63800006df773e5af32c5a0d92ab7e1eccf298872fe96d56832294768f9eb5cfe637f2b09a07fae30059f920322f676873da310c35ee33db6af1980ebe3d92f7876d360b4a9000f619d2268f4cce1e6a8ff),(153,0xfbfcb544f9f3e9a92f8268f5d51fb5707d666e06a381bd42a5af723ed6fa2dc7d5a902a66e82f6fea3da2a2dde5d3a4ccac7033b3c1d791bc6e47d29bcb200f4a462bd15c17e6daa35813ae48d419e8331f5a2c417e15a8ce4245e0903de7bceebef335f5e2dbd6b97ae326fb70dc4df5bc7c7ca90f6145c803a5b4b2eb1e929398ec6762919f3f437ce1a02cbf8895af0ac3b1cbaf6363edcb704cb1969ea1745bd6bb1f6ff),(148,0x7546d79eb1dee2c808c8c936b483cf220c8bb803eade898d4236c547324dbafafdf3a843fe734b3ec377d2816d3f2908867c6d6cc9f543a31c14e9fa52d7a96ed2c02ef047834130025fe5440fe6a95a7851c94ddb105d0cf2a1e134cf780df4ce3a4af2d02f518aaf4e5e5af4c7b66207dc3b4d3e5d95759d15f356ca68b64dc53d67b8146fdc575e41d0269694dee1400e03ec530a74b2907fe23a687a5551eff),(152,0x70788642f4ffe987ddc09940b87e09f2459a6588707661bb67d8590c4250489e087f2d45a14e6747f569d79b861d7d65fd986e1b6acf926a99031f93659142d69b49df74f68d2bd2cba75ecfd4f34424d2549e223579b57f095413e7f43b9b37330112c6738f847d6f3079b69b1cf6971a122c0de6c99233dbff9fb0af043e75296b7a694809c8a653c3ea0c4c2e65809d553d9089df04dcb4b1ed87bca840bc0517ee17af0aaf61c5deeeff),(142,0xc8f06d8000432debcedd6ab1ae01c0f63057d55e44345db6ee41fb500d15e498740153ff91e3ebaf6adb1f197b550778e449efc572d90e965aea9253adfb2e7afb34fb3d69c243b9724003babbfab790fb784118915e3a1d9a84d190bb848261c7e73cec0207e60f217b6a1400752b6aa6fb03ec8a066b7175f1b0c8bcee1000d7faf56b844d90df927d77a95be3efe97e843f887f)]
private def chunk6 : Array (Nat × Nat) := #[(164,0x529cab40a83d2f0eee1035afb56969ffc7aeaa84c3781a51f037c9bf57cc804efc089454f04086e7be4ffd058912074821dd032c94597c1f0c17694ca51e256ea5a5791893c03de9eee99720d0ea9fd9b41a7caae57c7ba14aa0cd3c27e7e63d465a8f7da7b873ed1239090821efd8317d273621a1e9c8b491d53b7b1449c593a451ea3626cf8442de754c1d4b2092806b5ba0f24bd4770f5d32c3c4df7322dd996100ff),(152,0xb97b600c0b5cf6ff2aabc35a1df5416c5495497fe9f698ec51891fab3e7af4a811eff368d41a8225a705328255b4bd7041a5584d6a75974e1f2cf28338c564080a08251057c296caf2b96de258189f37a856d989655639127837a26d5bfcba28d3cb4ff13b2db9d6d2155cb53a94844c63696bdfad7a79276f2b7f06002bf6cf936cc4a26b6fe79758f848a62d19094ed81cafeaa64e664f0ee164b1ee21f6b97ef4c6d59b121a6ff),(159,0x20201d28bed2299385754b9b7aa6c5ccb5a67cdb4bdc35e31a7402fc17b24a7ef1f18f383ebdd73c0397e1243051c75a9712ad37a212f3b43ac92ecb62bbe4071bbe16b49e967a5e7822720002c5f665cd21ef209081214adb608f6a80df9a7de66d7e7a8b1655fd5467b1603a893760771e3c8bf92ec8b273829ba6a09d6a5e56fec05d3f32e6864254048fbe699465e1981affa5a474723b8301ddddc090e60ff),(148,0x3d9940a2db97f409fb651f1dbc69f369d08b6f8b608f7ad68fc78c63a91549f5da47b04b3ec286f86109eb42ad10c167be06df2f7a9bc0fb7e70f5eb3dfac723340b965c4711e7070f1c42a5c6ed499502d5135c9a9b3d68c0dc01c2cff79851ed5e627cae1111ace6b6548a85b77f400d91107f5731be7669b62b7a64ce219da0161f839474a3191b83947b8474d41b44be52697eff5d8eca20218f50ff),(168,0x2eeb040ea7e1f7d28912cfbe235cb49c1fb7137f0354c218bfe2ad816157072c4577b12f68a7a2a8abf9b345ea6aa2f0ad85e0d7cd1d6ebccbca380ace3ec19fb56da50eb6296afe2996c96a26d3c5024afd2419e9101b4f9080e4c9dc2b1667d35f421325ec70e38dafe15e8bb30ca9c22530518d355ec2c3025de8e5e15b44539e8de26398266dbd01fc6e4d18682f56f03a2fd315fd21ecee1478020051aa03c05415817cd190dee0ff),(143,0x520fd8af70f5525a9abde086c5ac36e05aaf57afcf6c67a001bf1a7c109fa3b38f54118e401af23dfafa01f2afe9f9efa6fc41b7c6208dbc19c267427810fa0c54deedb377ad039da77833d264bfd9d6de9cf1c79d08094fda727b9bee846686552f23d058ddeef7be01df86f8e334cf1d5135fcc0230f4996be15a13ddbb6795759cde5380702256ca19971a409bcd58bd6b69c6d6287ab7cb6cf),(144,0xfec45baecf8b4eeb04fa1acb06c453efa340067ecd7b0fa585de947f0a86fcecf7dd5aa03153ceb3490308e6629172e13c1a9af12cbc9706f49610c4a66f427e977adb77bf90b6eb17682a1ecbcdb6ac81be6a025bf01ed9236f9c148d14fb0aac7511816e228cfeeab26123d569e9ee07523d9f69274f50d4704f34efcba0fbe7859f273e7af79e29679a815e82b49e89b94e177857236a5c67e47f),(152,0xa1fc4bf2ec767c69ed3919079b053820600659435f099a3206bfc2bc4de4d04d4b7310b0b5d89707bed9e358884f9bc56e55830ff12fa97c364483277805cfddde1812b93b180b1949a05e970e6ab1764cbeeac68d86a56d339e36e0920d723934676d82c261a2578b0306895f5422eb931dbea3014911be01bf896a7274a9b2ec9ef75fd39b26a84aec8a12a629b096e42314adcc955b251ef96417f),(142,0xfd76f96093c640b4f7b01807e2afec9b265392d5484c9e9577ce8f722c8f3223ac6925f492ad2259079554aaaf987a77f1a755b716d4cf8c8958df1db4926130816125cb691ef5e27461e68f02e8de1d64ce42a0383f2bf3b4dde64fa8dc034403e511400648135f32ce5441af925f6e949af62d0bf93e4e356292a922352c7754a4539f5daf4730378c88c17d337c4f80edbba2f95f3ef87b128d),(166,0xc0dda1a6d925591c982de448502f30c84562a51679bec161833f8ea84610ec0203000b0065530deb4b736b15ee5512f4cb593ab872e6db7187d6978e3cdad5b92c5e5cbeac03ed37adbde35b0cab153e857e7e4966da3afe15a68b8f7c06d7e10564211b3a7966ec4d3187d6e1017e0f1df51d32ec8a6bcb296399d210117c0de5d14e224f5a41f43d69ebdb838f694869861e6d833c21e0e2c21f94c52c65a3bf273fa0b258112f626a6393d7f),(169,0x2450264d72817f091f44d332de315b5b1d744c3693f5522f17f1c0b41d2ded05e16500e092d9743434222915ca5bbfd1c3283c773ab4021e863ef192d58fb6ca1e006bf46cc866f0b984778070aa1c00df697d86affad6b17b6cac7e485230af0af940ae7250ddaf19e82a2f32d73f95e59d4c69f4e89be9954cc2aa98b5fd1031df863c93e9dde021de1e38eda5afe47e2ef4b6d61f9949f70f40bec4f553e2d87948467cd1fd1cb6166baee4d0115ff),(154,0x99240030203cc2f7f018f0425504ed7994537a783127c00f857e19e36f70f44ab6f78f42b92eb341e9ba79fbd1ac5e0c35e06bf993dc3267b81f8fcdb01b5658e4838e1f50f1f6ab00bdfb0a8f7f83403803c0e3deb2edabe851b1813177e9516f8563af12cfdf16fead7522c7f49213b843a529d71397aaf746e5651aedccd0bd6a15973c0d37e121803624a56a8f4df443d314683bcfae6d8ce3b0402925dd2c4b57532ff),(145,0x195a794546d411dbf62b44986a95f79e3c4db868daefaae1d34d19e3596a011b3816a35268372c9bc9cc45bd5cfc179580cbbdc5273beda82877af6a99c7620936857c592058124b7058a53fb39a7229b98ad0b2d8d1a879300c1a77f4cd7eb6341433b64e395fa13ada1873cf9eb398ca20f04cc328bfb5d6b2bdbbd5acbc2348f4a0677d81f99f977a1214fabbb629f4181184c992d7a069dba7e3cd5c36f),(154,0xe957057f947304c26aca1aa557d57243382a8d36ca79286620aabc8717dca5759c1539e5645a40077e1e9ba3ce372678c3eaab9bfbc9dee48b71e632e2dde0652f072859e61d73c84ffca26ea8f22d6b8ac54cb0282701ba9790814b5ec07bf0eee40e2f4a3c770c631ab6df0175fbe46c4fcaf249fefdf14f73986ff171ae13bbd1dc4b951e3fce2dbd3de2da1617a875ab3ad16a04dafeca49a603fe57ef42866df),(156,0xcee06035101df90d7ea310c4c0f3b4c81f5729f282f378b9f607c56f7f6f0381769da6135982616feebf60d93f6a9bbf8c70507875f077d6607513ba6887d4e9a30f91a74aac948dd24e8b3cc3937bf63b9293555ee39bb829f223be9a593240efc88195f1ea8785be927118e328198fc734bfa372f06e68b95af861ead191a8e7230201e0284c8c630d0da8aeb1dec3decd9a136458461462870e013e43c5fd95f135ff),(168,0x269e014007007782cca6ae1a3e85c3781df0e71ddce510f94871f8af77065a858ab0bc097239e2b0ae917a92bd16fde09a432e87e8a887d254b0295fcb6ee1b93bfb1e2f7e5b81a1a31dee544d249ae75d32a7e403791e9549d452e7934cbc1beee70d32bbc35fd6f34e51fcdcafd3f2e7b6ddab6032b63388e0bdd50b32fc29f2d331ce5e650a168e017bb04ca02f4cebb43c58098fc3cfbc66367da5900e644a951c52445c9539512ff)]
private def chunk7 : Array (Nat × Nat) := #[(134,0x35723cc55a7a4e7af0c750a73008652c7823ca5f3d387308be3123a2da6ca23d247ad2c7a83bd577f1a9fc042bf811e2d8e3fa3182d9692040f8cb17fa76be0169ffa7faf50e7bbea03faa53c1f5f6ac9b928d3e334e0f97014f8773f61f616f1eaa0f2011a23dc64020e2b249de84fe6817f33671e45d19ddd337bc8321edb56621507d68c7c1eb28e019dfbddf0b9b16ff),(146,0x38fcc01ba3c9afb740187e1259071b0d22c345cd1816001c0a5de8bb4c7152d30f903fa3ac3c5f37a8a36f7f7e382804bb9c1bd1ebb3414e7eca25f24bf6d891f8907b9441f2d967b4b33d4b921bcda02941445e71a479100087f016fa67966cdb133c8b337b93d2396be3d722c3c5a79ca3d075a83f27af002a26531263e897d5feab4e9e82e5596a6fa155112ae0bc37d341b8da4be1b988b4f5a82defe2d34eb48c823fff),(159,0x6b4a37c7e36f889543299d2675f3692d654f327da625f53ef33a7c91240ad94c9ec86dc33a78e6fdf4837cfe536da77dcde30f06e7c73c49f7a721dfba86bc3afbf61a24215b78600719f887ec5bfba02f33782e6960dd09710f72e990802e98b3a44378760db6e1fd04be25a69cfea0083f088efc77187cf1d9f23564f6039080ef00010ee00f000e1c80dfde134608f211fd0bf2e5dd3d05e03421614b76bc75ef19f47f),(169,0x455a61384056346c68289a78849d6a6e3018e1f0dbedfd404dabc92d952e1bae8c487eb9f7e7d3abafbea36c6f6b7959a5363b4bef4ec0b141a08595011f010b2ddcff8f6302c1fce3dc2023e50f93e62d4a2638acdd80390181654ef747973d770814aea81f8a7b26957cc33dda2f087d7622537e4bbeeda85a67555cf214ff87f29a65d76403c1fc026d71801d9a566a4bbdd7a994a6cb968ee015a66ae5e896e4144b926595524ff),(158,0x5d69b3b78066fd27d19c95b56745187a8c6558f3387d5bd64344c953a12cdfe2ad90dab7b123f229c8fe06a0f0ae4b10c8bb314d36d8b24d714ac7ded117ab96a59db6b552eb708b5e30e677b84be876f5e8d727269354cf8a025bfcad8640081c1ddc12afbb671bfc16280511cb4054ee5391c1d8e15367c7e4bb2b14d6fd6faf36aaf313eb5ee75180db75923dac7449e5532aa77caa2dfaaee680fafd2dec6ebd68a1d28e4bcccff),(165,0x1c3da938b68eeb0198cc89054b50d3f260c7b73f4efde798837ad2b1ed61ecf40237e4d7de4455be5c269093e857b1ee93c4b23e211af3c804006003bc664e4a81b6297384c700e7befdaf537bb449f141699e3313e4cd9a9bd45eb529e4cc26a10c3af296772af6640fe3f02ef3a7f60d7ac3642fd02c8de50e8a3d9edf3e8a0189f2e541357f47dbd504acef26f92117ac635ce3d2b3a3f6dab5f7aef00875a9fed1dcd2d72fdba956b9b10a267a96f3cb29f),(150,0x1dc2d5783605f65b74cdec5a6bbc3bbb9413b1d2e34abe52165f7cab058848fea720bd39fbde0b0b3787fde08f8ec34fe97782057e1dbe88f93546ad73ef796ac91e7db1437f0806764600ed885e97a4d5c0e4a1712b272673f8770cf39be83003b8c3d34866f1876fbd359aa25faf2733b3dddf74f1130c4b490025fb03c01e30fb8eaa067e01ee13c30012488bb5b93af6ddbe9f9fd9dee46f82657aca002a9682b0ff),(149,0x13a00110bafda36d85b38ae0601bed7b95519db8f3541ade05fe28a5b737babaffafe52e9ab18c3da409f0118950a181b4b99e6af1926ba6051286679f74f1cb1bf4153bcb2644ee9cda9bb5c656d453c4fabb1d2e7b0015ff206b3ec623226fa995fe528a02a3063cc5e6f7fcb89e9e45e09ce8c4b75e479f3f7d33a9c1d1a8d04f94c33d9f51cce79a5d1ee4678b7ea84b7177903e01e01f06044bf397c966d7ca79afcff),(163,0x60f4680f8fe63e1190931c8906c72f9bdf0ce042e7e483bf55e008951e0301a79286b2553aa384bcd5fc1d1ea3b7cab46dc94702c7e3f1970efd77d96a5321f4d61bd1f357e940467e14f0f16b478be6f49f7237e621e0c99318e335c7bc1f52e21b10508e6583e9a4f4b4cf54c87878ab359f7484851f2baad66faa5793bb87f3173e7cf597a1603d3f02521c2283ada0da8b83d1c22228f09934436c8c6bb4ecc7cb4ff),(137,0x2a4c47eb15250deb89b3d90a33eba544bc8944b9ec2757f9ad3f0edbcd4101c6e8de02f7df1d597d3a30cfb19eb61b66039f15abe4e3d63a8fc373b725991bc3df6991bcbb6128dee4983a3d30210fbcfd73e8374591fb2e9e1f4cfb26ca03cbf079ff5ef84c3d21bbf927c35ef18a7677e8b2ad0b789333b482e6532967714a7ae40975d7a0a22e994f656dca4184be8360e468784b151f),(161,0x86fcbeadf1f3c7546c67a846c7c4193ebfaf046811111c39a951b42b223a9a4846ac2499d3c0bce1e0110fcf3c8e021d8e1fa2b089c800422d4c5f537507718f22f31ea9eb70b7f3ec57eab74b8b7ad3e84e4f1b4650de6dc0db5e16fcc546d6f1b6cf8c7250f8ace61ba548463b518480fd0b1a5c56703be7b1ebe4d200318c7723c384ec7267be8a5b8a76d516d44ab457b27829323c2f46b20b517867f0f50fd24b7ce8791ff),(159,0x1b46774ec83db048d297d3d8ace5ac6b43e51a7896f0e228168f98d50c7854a6f512ff85573f76f66a4118f1b227819f4838a9662d42862587e0f66b03c00b7fdd8c6e5e6d0ebb19f4bea9fdafeeb371dacdab117a8c4d343a5cfdecb9e1cf0ea0bbbd0c64174d7beab472727df4eef09f76da1661f3d913c1afbf7ca9800b47e04077e29152a81b955eac9e4699963c44fa0af1a790ab40a687d32c7f67392d529a9b37b280e65baadbd832b7ec7fb9ff),(149,0x3f3e71c9a96df42c66b300bdfb0bbbf47304e51fb2c4fa6c43f657b033ec9d207a032d52a1effe51cc443b14fbdc1b5495e10560515775367ac5282c67ba6984d9481117d36a67cbcc7915f01adff48788e3c65740031fa06ff37b63ca7707e9bec2341599309e1383808ec2c87c09cc6ba16d798bc26309415eed504fcb12156bc301def1bc9a02fda95047c55f558334fe5a4229141a583074d16a7c44def232fc82ff),(160,0x5452f251ddf412ac9e208814541f3cd78a7c24f90281a9797f1b92d2bc2e499e0c198889f0eb155e050e987818166ae239f3bd71fe8f397ad3b7279cb003dff306e487f56a8a4a526c05880b8969f6a9707c7252e550745b15fcb4855a49ce9abf06bc0aba129bd57484853f458b8eb2313e2af0c601b4efa1d3ebd794bd633b7ff3ceb05cc7e355a019a578481d76c6d1ed53ad82d84e9fa41cc83d46792315c67f),(147,0x1ca82140ca9c03cb42b1903b037e0f09573c557f8763955d175243e04fcce2af8d6a5b92bdb1eba65a4f93cb036d2c7834ab55dcc2690288bb28c1a4157d08bd5ac987c64d1fa204d3f7eb0fb600f86a2ca669a9a74bdd004b292578204c57f568a615e1532c9b63edecf6f89e0f941f94c5bd2d636b94d6f833c24fe40d059bef77f622d65a0b745a94cbcf0d4de891a941feef77da0873fca7bb5fbeff),(167,0x7fbdb5540847fd3415cd83b825d83cc9d307ea06f05fe66dc993e2a8275990c06f2a8d4f5542520ac4bb9d3660b5986171ba2047d905e84a65bb4e78b6dc43d9adaff6d16f536d251a398d6f0aaf6f3516595ef176a5d91869401c3772cd6f97c66027bff949853674b32e90e4755d459465696f4163b63a509b9312eee63850f15da0ade16a113fddf47896ff7ef96b06417e0324ca7468503e32d60107ce18118d4740dcd44dd6ebbb28f61b0c6f58eb30309f8707ff)]
private def chunk8 : Array (Nat × Nat) := #[(168,0xc351a8668d9842b9e41a11b8c676fe2eaed1c96b21dd75846a66837979741988336fd718d27382db539e6d732d979030cc41e10e39321c91e5822aa7369da6d5950257d33f15ad63acfd814d5ed2f713afb68529e8dd9564cbb4f8d589a23f5ecda30679bb2e747d763bc4e7b52cc36cc0bc7e544c9841076f5e4828647b39e06163e931c28a946919f963d5798912b7ae2ec8ef7f2ad275546cc6f83c327eaff57e17a7dbca817f373ebdf2cf72e8ef9f),(149,0x1761efa299679e74936c07cbfb909fdb72a53dda499abcd8d7506f9773d753ec5915f0d7cb7518996baa59ced3d7ac679c4835ca3d7e5a52cdc56da75b9cce1e0d4e969daeb350ba2f92b890db45b53b80a906605e3f3ec09960113243a186a31c708b5ca0c9bec0d648751a749567900daa33245d04714a033ecd5751c59a431e08681b2d442821f8927b2c3f5ba03cc6343f09db3fb6ebda3197f4e56a61ff),(173,0x4be3bcdd27d6e9d3de22fd809ed3cdeb39700fdaef723a9d65969b2cb6fa0bc4beaea415b7ed89482c659eb0f4a66c54f612acfa73055b9cade9ad6b5ae688e2acd314f73f50ab8b54c9c942b45c8843a3e227fa5f20f6140be16f702e36a7b962f1cc413731a39a87104847168f4ddf03273e2a35c5df9680aafdb26a1a2686b3591ebef21a51e02840709dc21e66b60eeafcf0d6dc16e2fec84f117b7bdcaf8876cf3e9d639e30fc1caeb6a425200fcb3d5cc236ca6917f),(163,0xb2189c748cd999292d8d5e3af8c100faab23e9ae50abec6f1296c28c808ed4bdeb9f01b62b31d0ee0bed01481deadcee6792a9ab68332003bf2057b592bbc7d526fb47b2c7968ea3512fd21b4314a5532b58cc8fd481e2f7ccb2d1fcda0f81a4f03226f571425fc98ca63dcb8fc8a685df68b3135575d64b834dcad8ca4791c1bef296f3df540187fe1d5bd40780843e21ea20101df80d507521d33c27e37534cf48758f36fbb67c0ff),(172,0x3b016ed883ca732f33c9d7fa9ccf5ad5a37ab577b760d27a02130101c7df59a45f136f02b71b66c2c61144beac1e1c522ca5240947ea31dd0f93768f14ed4919a0c1123298419cba9a43f1554d882fc04bc7d7105f5c7e463d9ad8ae986bde6db65bade5b312e57c23d25e1aeb590352f0a55682726e796604abfd1883a4944c9b3d47a8f5a6f31f6ee18c989f4ca962674d6b95d13622504c845d14964e69054cf3ef90a3a95febd1384382352c64ec1b32d74ff),(158,0x869e18904411c774e56f1a877c3dca10b1e9a85f14411853d1ddddd0e7f613f2b7c0cff1759b3bfc1f06ff9b281f0fe76d56430175bd6e70c9a02b929d68fd6fb7385a73b5da02bf2c0ea5ae77a596697b701d21a267c45f00c8a3e12c4490de26d69d9fa81b0423fe3da3819028ac562030a59fbd1b38c3a2371cf8cc46f80c2fde04a158417f8b54074066d2b22cc424ffba350f34de3187b952acff),(161,0xcab52c79e22791e855c686c61567c76180618cab8535cc75d6edf8d3c7953ed5f9d81ce26056c974fbddbff3de8b0211c4612607f9bb19e853d76f61fa0150079fb3655b90dc3f994e787ff50306c0ed1032e3c41ef16554cd4240e7940647a8e45b83879ef9e0ca55e46aef298cbf7db17ec7b8dc0bc33fab936c45cb012ebe672118761b733d053c50f93197342823a7c0aad58ecb850169f9a1f5280738eee27e69f015a4ff),(168,0x1696a3d2f4f7c5fcefb6d81e2fcaaec222008c0e4cbb73be307f83d6d0a0470808e10475427d7afbe984d20de6b6b6c33079796be53127df6217e7394e9b2ce0b356278e9cceb6b0b989b517acf6d1d680e6fc0bcd90957a1af895e8b4335effbc7b96c067ac34d4a87df63324a8d052680986b9311de2add92de533fb8759dcf0112e14a9e75f778e2d7cf7bd2d2e116eb919c6f11d2da37fa68f167ef60ab3f377c609310773c077c44d1811e925cb8ff),(153,0x318a929c21644e02ee083499b2355b4ab1d137252d29038d0c44b4acaa75ec23c34e92705c4b453633958ef1a93d6c8e99edb87b39117f63dc2fa96ef23efba98a076dd910c907d937cb5fbaaac7ce6e19c90c1d41ca4efeb74b0019ff48f4b5d4e6b135135cd096b6fd37b1bc849311aa831e2a6ae944372b73c4b71c95adc16ff4b93fbb7576327a5089feecb4e7c325a9637063efad1b7a76a66cc835127f),(162,0x1a12198ac3ddadfa198a26986dec0f31410ddd888c95e617d06ea133500ddfb803a4b5cde1599ad3d2ae5b38d33bc850689296c5bc0c9afacbcada8d6e19866293fb64a869f613e4a40adaf4c0ee4cf2928bf61ac80f7624c5f198e2e2e40f3dd372f0531f9a6e1013fa72a332032e80cc9e1d8277a6e74f37829e4fb36058ac8cfe54020a2dc2fe7b1a07947f3302c9b1e9156b7ea372607b6d126784e93eeefcee4c0b47e199e1bc029f70b100824bff),(152,0x19b7cb5e47d7cdbf8b14f0772fb8bd1b0ba5fb84217a325a61964454e38adb4a936a0298fad59734b69ab021b1ed8bb5aabc757b5c4a82d8ad5f637d0756b0c3e953c5ebda6d1dfdd8899f457a4013d03e870e31e1bcc84dcec6e6691af2f543b04c69c546d521c081463faf6b06b5fa83d85d8801e3dded35a541ed2534e5a2420c116787008aafab6528e9bb80a91c960bad2f16ba7c990aaa5f1d19df36032ff),(163,0x3a4937e80bc8b5ac8da73c256606b629d5a788a4e58d72d9f5ccad69513ccbdfd781df7a13680acfda477a0d358350c23038c51f421d9177777777643a404ef997e7aee3f6903bf4524080684787da045a8ea5444f11a319a94fd2bf127c4afba6099bbd5bfd27d4e6f1f5083c9df13f5dd4640b97ee2f0ea23dcded3f801afb16afb19e57c933843505451ea09ce5da4ba6fb2394c003c119dcb228af88d5e638ff),(168,0xaae4519885fd3116de6f7e577225a52b09498fac1fac26fe694c07155e8f4036cc71974b6db4ce590689e3c322e5b20b65210665de652fecc83a355dbf900a5fb8438568f1ef79251fa8a104ba1055e918dbe32f5457b6c6cf76bd01d891380d3c3364dedc2fae276527850fef3482cbf92f56e7bcac24fc2c974ade49983f5324c5ded201b3f3abd0a52de4a9c5528d01197bc51def69061922a96fa057db2f4b415605a47d2f8f2eb0c3069931f224eaff),(163,0x504717ec003be050a90ee1543e4513300658be0477e82809c41e93d19df1f7c3b6ebedef227501f0c0a7ccc1f3f044491e622d84c35b6308bd3ba27feb07f9fb76849b9f34a8a9514259a115858aa352a92d645476935aabcf58ab2950e5a0536f71177437c339daa51d9d05519bd0de14a94733a43237d144a15d97efbc532bd9f99c481617253d302b4c8ef2d3e0cf42973d22c7a6817278010fc1b090d05a9eb031ea6775b953fc591f3b6ff),(154,0x4cf92d92cd34807f20954039166ff3cb7a8c3646b4bd80397ff27fc6a37060430280a00414d3f9e1f051c720d7e2b4d55e6ddef6810990f8b817f01ef8095e9451ad4615f33bcdeabbb1abab1584a4f1bff6c378475dfc02fbf7a8b4a72cb27645a6bc45f156197d25ed2dc884bd803a219d9116ceaa34e6f62ee9e7b0a087dc6f7f42783755eec4d36a5daa664af941f6a55a97430369d9aa9f2d26baba4b28a4997f),(165,0x50bd58f8003cdcb06e9577882326cda768cf9682df781ec8954f9f256689621b591e560093f29fbc028f58a5731c9dc12626d27f75d3127840464ed1cef651092087f662d5dd4541f4a5416ad14cdee12e778e0336a69b0e2045f92d3bd2af8e5d7e16d1ecd0b4d456b32c607cfa19aa16ffeb856fe028bf6a1f24c3553f02d2b9db0d8ee40301e50ab5e85b4d557476634180ea6d271b405a007bdaf2ff13f9ca01b8b903dea4f1a84656dff)]
private def chunk9 : Array (Nat × Nat) := #[(158,0xdea03e6344d0b16e0bf12ae57e54bc546f0d2846174cc5e446c9fc18777dcedfcab061c7d2b1aba73de1d48e75cf7b5e7f3851c3e4967fe610f02d2b70c00d7ea531783a86a97d86ab76857e5693ad2208f192c8065aabb906a8f60dca6954adbb0c49f85c9f513f94de7f833d61d3d6916b15ada5d8096d5e41895e1c1c1f971a13cf8fc8814cfc462ef88d33eb012ba45c31d27210e5d6517c3a901574f6121e4628942ff),(146,0xe05e9c3f25e5024d58c3ebb757c40404060702116fae037bb6347813c9a945dffb7c34bf39fb1c24cf46bd5935e9e90cbc2d07e46ac3704325f824f7d071a2a5a69fd1fe0bdb0d2b29f42b1bc8bb85b02d075ecd657f73d0b7c999152ca7de604689f40ab9c51bf301e5f41e615dd9661b91d4cb26c4c2a2b86a7d34c2e106e4e4c069d5945a1f72e98f629895da022bfb949da8df543dd025bff),(154,0x1461f12fe16107c95f1de7771663bd478928f7febcb500938a65d56e5bc0389b3cb23b4e81cfcaf9bc1cff4d03fb1cb37cba0cddf5df2e74b1fe2c19e668036fe63c6813f32ee06956706259ecb8f52a37aadb258c066f573799902c7af84a05e8ce4106b8f4e507022c7c42397f4b65dd23552c48f9e68daf9faa78872dc9092a5df74a01719930be727b9b72f9b338f8256fdf0cbc3a39a6c8d8af04a404151d88ff),(145,0x320514bb177d57de64a59310055fc0b767a4dcb7d67a7f43af2adb73d267c157a0ec0060381001d30a997f89ad213f7b72809761786b6f5ad3622f42896898f4e4fa64cd4b35835f027f8c0867d9b8fce0c7b8a540527ee55eef006fdab65df93f05f7c90618fb06fdd2375254141835304b1b113c6a2d98f3586ccfd57258a8787654fdcd365beabf92bd16ad206c6b9c23799b5a121f6c003596bb7d5b42f5),(172,0x139709f7573b18e48147a9421ed2fe057a26d28449c68fcca9efebdc95f2391d5b06cd455b583afd801abff84de59cc5fd965e602b3f2502203a3908c8265d7fd20118e23bfbdf9f32c50314f1406175a0e9e85e8c709c18c517bf95b1a4e25d9e38ff67c8ba654f677b53ed4fcfbe5cf8206fddde1c124650a31a7be79e336301b4a184b1d0957314781dde0ab783e752c2578fd36eb61e89bd86fcb5cbccf5afab47b7286e7a77cc9f73c7f),(147,0x51a9e2af41b26fe372b691824178487d827c69e8677bf759b6d47265f5287f3dbb5e0b500d731d35aeae2aa0c48868cfd95d2dea1aa17d841fc900ef3f119ea8012fe5a32f28b339f80cc4aea77767d44e72b5dde111542eec27563b37b83f9a4aff17c2f5c8ae17d3bb1a10bbb87639941755b1e0bb50d0ddf02a5bee101ace0fccc4f2c99fbbc08f7ec7614911bf8609015411cf4c55138295be0ff),(148,0xc18583d1971aa97e93bed59f3cfdd37bb77a6663eab977ba530e167b6faef48a3a315087f485952677c39cbf577dfbf4ccb097d7619c04d7f4021001dc1c6a44dfbdae7877e04eab9c4c367df8206f76dddff3a3a5117865fe9c1847ad77382f6c4ed357d931567a89f765c1b6816c5f9e84a115317e563de52d8fecc00b7f78b32748b06622a95ecd4c5293ab37561c0c278c068446e4440708de1dca308f6feff),(159,0x4d916fbaed64ebd4f70b44edd273350bfbf5d2cb63b42f0b781b0ffe302d511ea2454e0e79a106fc3a40c80e3bb4911d8c1d78383537bf9d682bfb37b5c0e63ebcbbbbbd43f84c9e3a4b05ed59817a1eb204fc37e15bbf1b881bafdda5c65800793d1605aa550b72626e1b35013b7a16ad6d835a9f3db1ccd68560c21f41e8f6951d5b274b1e30f90bf13f4dbb9e43c8b3eb86fdd12ac89839f5279c61254c9f0a7c0037e71804f7ff),(163,0x760e5f437e8a77fa987eeb9211bb739a465af9ef83d45f31ee30c9f7d558ec1b42c4efe0a0a4c081a4fca5cf304eb5c718e3e5bd62cc9bbc7b0787877000008723c34de78e802792a62481663530416f2ec5696f280a115b7bc5a7fb1c13fe6fa6a448f1999d94abe53e3b417031357935440b0f41f8477524c073ec0e0f1dc5cc2382addec4ec888ae04e13399c66a49e6d32f0d9bc93367b636e4fd5f71787bee5983fca356cb29ff),(168,0xf507c5fc55e290eee047823bbaeab2095b3ab09b37aab1db08e807769bd7af63efc6f3509e2e7c9143b920aa3e81fb73e09e27667dc5f5d669b577d7a3dc89eb39f944646f0a31fe4e6591168cb9560979ddc7d82b81c08c8c6cdcfe5ea5551aa74400d093e83c1c378a79d497ac51f0279d1f098b92e9bbc9eef998eb4c142884a55a47fba2ef484caf016cc43cacbdf7d80d2ffda06f88c5bcbbe4203f13da8a4495c6df25d1c0b8fdaff),(138,0x598f055673d558a83fdced4b95b4e9ef8f057053f92d6caded2ef881beed6097d63eab2732c869b67d4f774b8529c992cf04531f6126d1aaa74f6b1639b31e4a8e2112e3b416a797778f7cde40067e5238fae39b1c8148008378571df8a7c60f85df5d7900bb6de84f352c03587806451fc055a7d4920992a7ac579292e9989d75a08fd6c551c8794745cfc156724b1c9f),(150,0x3dfad6a9d2390364f516c7219a10ec189a6cd1d2225807dcd9751007a1602bb3a51908af56aff505a705e117ce67fba911f5ce433159f6dd6f31ed548176fc420b8e6a7c326fda42200bf5778092bc340459a770089172ab5d1e25c4d1012a187fca897c32ff1753533e403e0ab8ffcf6b4a536c6579327cedf163e727c8756cc0735ed332c580977e55411eb8a713380e5727a2e5bb44b02dd45bf54d13898ff),(160,0xfcf0be6ea342d043bf2b263f9655329418d7dbd4c1a358448f85ee934c0597e522530cd5fd03b9ee03844e7bd567933d230c0b2ba5c5c7cf747295b07a23df1e473fe862ef0a2a99cda2da96b5794ac032aab669dca23ddcb1d7aafda685c4fe34fbb1e8259a625097ff3c2e4448c524019831e380e0c60316b45ab6bb0243804567eafcee67ccfc07f57f82abaf553e3462acf30f565fad10fcf5f1e79cba622f01e5f8c8cd08677ff),(178,0x41e08e3cb1fb9c17b1f253bcf852a237e05eeda0df1d3fd1d97d5d55995df06de659355781667cb38fbd44d4e4f954aec2ba22b741591e22d15515e32d9b30021f9f53b157e5a55bd7c3bd21d280a3bb8440fbc7389c7e9f01dc68988bedde637c09e151c78c94bd73129a9fa70eea926d3730dbdc46b06ca644dbad216ed4139a0bd516b8f93db5e714c00ebf08bb29e769f9b8de7ad4b44883d8242b6362bd8713b529edf633c5036f60a01b17440fc69c1ef82dfcf93df34c3def55aad0957101ff),(163,0x21dc03ad5cf4a5eb516d9b15a8f3ba9da60d941f5aef446d359780b8fcaac265632cbb208ff199f93e7bc8954a3520b75509377e0de8af4c09d37e17f75b5f29e2bfe4607f653e22fd68d612f13b34a7239f6e6b10c20d4948df146215adccf31ecf3df780057f737db1ec213bbb1ae9202d0ef57e20061400f406308e987d6cf8c5f00dd40fb7581536e3ba14e7f53da4ca397076130893af7dcddc86733e4f0941fb91dc089338813871bff),(184,0xea931f44cebdb7e796f668cb6614f7abab626fe9ee98873ca489e0c9ce3d2a78f65d56de0d3a96ddca163ca51d2c930e19a740a2d9364a72f82a14ac15e4ef0cdd49cc898008fc7bca14ef0d6b9de30bf9562772338eef0c0d0e1904ed3bbbb23de9cf0a8e58c218db3fc763ec4ff93c5a479a74c5c5a8e617d418809a0e0a26f9b8f8060f33faa1a11b2038f0010e0087cab74f721895ae590bbbdc648793604fa3e7758cfe22fd58505a9f1ca1599e60b6af2bef1f43641ff)]
private def chunk10 : Array (Nat × Nat) := #[(177,0x7dc183ef6a8d9c24f30c4cfe33c15a7ec09017093a0c80233b449d2db3564058d6fac0a4e7426d1e8749def3dd9282bf239eee714e0d3bf84a66bd5d5690f227e5712f06d0b337bf3d9e544ead926ddf33f7b09262dc154bc9859bfc2323f2d50376587851b5ac47522a7ea1eb532c6414941cabb1a2b0ed32d6c863adb2328e6457c5a14ab9aac67c7ca58df69d8805f717906958ce8c15cc935435a7e4ea95e5d200f61d124120c322e17b2807c0e17f3b26041ab9bb89e8c3320ebb8aacd8eb7770ff),(171,0x14cf7c65a1f4cf7283293594a15067edeb051fbe90bfb223c67d2692124992d94ed64938ab752118c6b8cd5fc7cfa1007e53ea066dfbb840ee2abc6b39346eb66733a2b05ef48d3b2b58404f5362192fa7e5f021e12ffad38ec82ccdbab8f6f3eed29cb3d31f147dcab9a8d9491e4787b776259e425323638f76c7bd62aeb9434665af9378296fcb1161e52c29c40093aa7777ad3e853a31bb08cc844fa83fb5229306e96a0966fc8700f5c015ac7c623fa4fe56645ff),(168,0x161d48cc9a35a57d2e7c8fd1eeb6128f5da7d09267d605b1c79d2ffd0daff820539ed839d110a1a9f11aa160d0ede7cdf51b3cba4168b84ca091fe4da65a3e2b9947c4b5204b3fa65d58c57051a8c8f6208e904644fe8a604d9a348b08c2dfedc2753c4a062cfa88012608806143da4d1f9015fed5ef147a09a6198f4737f72c51e907d74e7479b799f0466d8400e7edd09417c1259a494b5f8b557b7486e6f2d3cd067cea90826656774643c34e0ff),(163,0x3c06fdc15cf78dbd0de0dab15d514fc360843f1ea96f26d797cf66b54f863a68542a07bc45e31f564998d166a05cf6cf048b5906018fc3c068c80defd38e62a1d382c908c2d7ffb7b4c53d81f62618cd67fd8c3c32d6c471f50351dd5b42b0aeabc21b7f39a57f097f538f8bbc4f2768b69cd31995844bf9ebe2dd9e6f1b1732b4d7e4935cb5aad265db86afebd9770d8a03f5376e2facd4142860f347f65a9352405fa2f7ac2c12c003bf205746f7a763b9f00ff),(173,0x1947a34c1adc99bd339cc034ac3d4dcb8cf432272e92f104007026cbf44ffb9fdaab4ea41963eef5e428fe649669ba372d2038630dd885fc2797c0b57f19c7686251bc18abfa6521a1b077b9ad05fbaaacccdea5c765ab46ba7c8bb5a6e6f811fcaf3a23cfa6cf01ace2016efa386c470fdefcc46a0883037203d07a977973d6816404b9fe16005014c243b9374b3183bbbb08e47723219599a3db78b4b6df617d3470f8e4ffbb1b8df87ed2a7977f2d4dff),(156,0x8804bf8dde0d25beb4f620b3771c4b627fa46984711d8f9423e44836ec4e12455e7704911077956a1925fa67999f699152e05ec1b2bd4a592b1516f0595e39ed762057c0cf7ee9d1dc3646043fb83dfeaf865c8ec59a6670b8cb32b2e85c78b446706282342be0614bb96214f0967e65f5a0ba0e7dee9b55564d7d2524a359b74a34d66fd5525f72fcc9b7f4a008bfa9a9f0155abb77a3af3acc9f7b2fc040625822ff),(174,0x19ed467c7695f2bf7aa9d057b26bd299acb6efd67e8d40187e377c50fb4472965e656ab91c1f20e90e32f7927dd129977b1c8d06ed5d2e08a77d783436dad51910575d97be9cfbb89f0d5d0e91470502a6b4d057735ebe2da91f0c3e8180ecfeb3d44ba6ceb0c4de6137e8c37adf4ce4d98c4bb96dac2ccb51d1fcc8184d77080c16f214f458c41694ca153769d55f0a8a1fd6c8806159d35192cf2f2821b4de7dde067976ad89d13cf886f34d480443f76368e23d7c0067fe30d842fff),(167,0x74d2e4952f9c9009462555087923d475bfcc0a3d043fd5c073580bfd3be864980dfb91368972375d4ef08f0b103ef0fd103a1fb434f1159dc82fcc7943ce7aa188a12e68184007de7ea8b6e6c73394f0fa1f7716883abe2de3ddb8c87c3804aa3b89df5d9ff2b6d0c279c67986b9efcf2b842dead994bdbdae9459e9b6a91a140077eb9e1e81af591fe57395d932a326db638aa994defde55955aa3d5abd6264bf25154e7e49588727635fd81f571565e04d7cdddff),(175,0x217eb6fde40e424eeee855a914caf3d4164100c743c57c8e21ff17817268c26c945be7d990b1948d2d98e9b50a628d84475d96e4df7c5601c54f1ff50035fbab64555fb9bf6877d3a71d4c8292ab20289c7a328122d60c8a4240f396c187155006126b6826bd8540923b84c7bd25f4553bf4d91401ed8ebdb1ba569a916e0af7914ed6675b6edc6507cbb4dcbb023f0ed8e6096bf2a9f7ca3029901941a467d4af87038169bbb54498904f52eff),(174,0x6668ca8fe97b50c107e9feaf01057fb90bad927fe80fa5eac392d7f98b99105204446870383b4133a96dfac8eaa161b88cadafded3a0717ad9424b103ca7704a57db6fc366d1378d3f89fc9a7719b30cc33c2d349bd59e8ced64ed9bedadb73ae8012fe5a085b6c12332c4cef0ede72426f34ed86e489bf48ad1e8fb4dae530ea0ca750bcf67552c7e6395fe8418e5a597d49ee000e7a448bb9b012e9be23a49c2beaaa285f0d24d5eb28d247fc80c2fd9ba215f1cc234ae49f662ff),(166,0x21f2bd4c3043f028ecb4c9b897ce62451ef921fe4cc4a74a767f6a95d17452b027b097df6a7813dc3004df896cd10e71e6b255a6db3a2fd33edcc3690db169e689e8e950d19caeb404c3e4dad062ac0e529b56988fe816d9fe89feef2812606660aba8dfa657c64fbb9f31eb9248c79864ebb2f03f6b4bfa01c5fc383e510bdf897953cbb35e9adf158670a555828f43d5391ca8288421565885e7885336b1fd068a558403fa3704d842bddff),(177,0xa9705cdf8b5052aeacd5a2981ba7c6780bb5c19ec50d687d0ba1625961c161b614543bc2d2ce0908b6099e992505b1d6abb5972c620cf4a4e44b999be147d8b7a9491bf44cafee638f3c08f8a81dfac53e36faf0889fb5152bdbd3f3deb88f01bae8cee16ab0da5d61013e1ba7d753efb523d03f2b57b6b3e2a4193bd9b027de0cd7de94d57b2186470134bf3ff44e8860eb541bf2befd72c5b0864af9b127e1b0185fdcbd8323b66a8bdf494e89bc86a45782763480809e018eee11268ff),(166,0x1a91ab14ec940eb5bf0a0c2057256286297fe6fb06bb5dda74340125a943dd1727419e1292e65eec54ea1d04e3578a8fe0c5a07f8be953f49bdc9357b4612b9bb0dc84d687258415ea1e600bf3182e9ad060353f398adea8f0790128072430a0d25aef91f4d2834499e2c4eb2a37e8a84155ae90743f02611d2a14e236dbf60002220df3a2eeacdf7517f070f896526d5ace3e25aeb7c6f5c6513ea503790689ee1f),(166,0x4215830f1a3c1325cbd567b2abd68ac9f2b525f828008ff8e917dc9ecda8767a1ab5c73df0338ce1167997c0807aa018eb23202cd697fd56413237a8bd0a1afa31ed707fab99ecc9cf88008ba3762546bd47673c1b2ef03c0b8b7eabfab01b9f8b49b2d17608959fa933d979a89bac7b45ecccf31b6b90bdc381092616fbeec8d6fd0506f34817493837b029f6ceb1f12f49e1e61906237c3bbe34d4928d1f13f1c0718351a5a3e06494ed89d6b326befd),(178,0x1cb051d7de84af1cda3eac8f061d1ef0a84b41759f3bda5e25fc7821f8b7969e95b80ba92ff9fea56a1ecbe6051946e97ad597b608caa03c200dbfc12cbe33164d5ed5c7b39c8ca43d030446abaf4d78b7abf87addb771b530d57410689112a276abf1b86f627a0bd26bb20dcebd4ff75463dd7cf598ccbb02efad203146538443f07d151a0a23f9ebd6c85f7d346de111622596d5d27c2d21da0f3a4238244274e42d1edaa1de0acee79ad50f47070770b4322d9dff5be58f84d45e8ddff),(177,0x27bdd990a858825386d634ba1dbb61c05651d8f732f720256c95687b8966ecfdf9a2a0393f0d9367782a81920e3ba70932640a0289c0381ca00e238147a2b11a2c403be402440071ddc084a291f3d17495e31ef3a45af779e46f742b8101db0f923c35e953684873ea5f8af2f4478e7172e580b67c39f77b477d0f71118bf5ef996a808afe77670e949c6b219a3776dd673e6625573af4c0a3c1bea35c98f65c039b95d0ff)]
private def chunk11 : Array (Nat × Nat) := #[(170,0xc3428f6f1cd97824237a2643d84bbde0f1ace7c53107a94313f8da6863e75de20f50fb10c1bf6b090be917238359fb350aa86647f8bd50151f96710905ab55f21a4f54ee2d457835374c7dd134b9d90b632ee6f74d4950dbeea4d8e342a188a8cf5ecab9ae854aee108cebf04747f8bed3b743f3b22a700f645be977c0b40ada09be181de860948a9cf244b1a3e0d8066fca5634cd9c4ce59677ccb08e6d82dcf49c90680508ef004ec5e11a0a7bc8b72cbb17aefe99916e85ff),(172,0x92c5721ed57d16c83d378250fc647bfedf62007ef4d36aa6bedb1abbc8ad3cf4d6a7ae8f39817a6eb636c1c90f0e01b18ff6cfdaca69a5f4d2acb7567456f2e79e6de42896fa130cf51eb57eccb61f59992078038ff6a6292f4ef944ce5e4d7b594b9cb6d690c47aa83bdc37820108ce40b1ab47a66149732f5f9874d2fe15f36f67d5a9bf986ae25bacecbd4821d26ccd97c7b3f44a5dae8904c65a52ee6d77d0406b7ee0e13ce3a7a8be0124ca30af93c878d663692ff),(177,0x14b11a08f69119b6afac7b2bd039a7c1645b0421d564a05ced064da4429678361ffd8176fd3d5df1467e267001cfc05ca63c2cd0bbf1e5f0403851dc221f1f54f18e2b61bed5707877d51a2039c957a5a501ea50787878a09e6cf22894ffd07c24b348b5d1ec5eb44635e83faf555f481127f526279a6460726f709354d7a9d80b962ef769bbc46e5eb20d5a3dc493f551f914e21e9fa219e73e23ce846d2f3cc080d4b73a8a3d5bad44ce6ca10538b3c434eb1644f0a6dd57f),(160,0x42f0df4db69321dce9f8181846f12c4de32f9862a04fde65a4e82c226e5d47aa9636d277259e0bd8019154b22a13c70f675c43c25f1506de3acf4bbd9e3094c95e60bfc03c0667e7a2489749e4a7af8a40ba0dd957af74484d39cac1b9dae6861e8372144511845176c842813cee2baf4b4e170b6d2ff8244c9ce85d240546b166ca4d06b545308fc6e4855be9e5eeb373e087bf02ddd2d8c89e1abb46f3ef35033f795693dafcf96fd4ff),(174,0x32bbc577c01277e031448e22c6409e4de9e61dee4763b860b0371e141fc58221c91acb65973097a2d9cdb78998fd3ce9ee59e3efb23c3f92711528c030ed34a318b52a1dbbb94e81129d57b3211e763250cd84700792c969f0179faea914d812e41c7728f11b2811c8c706eaa72a621a117979e4154a10898ea650575acb557ecc555e17b84fe01bfa37179fe47a533a45f46f60c504eaee1fbdb689bdfbb3f55d9b4ba9a6f2b0015fa8de00a434d5cb74b3827bff),(159,0x2f5fd21bea6316fc43cd0ef6127b48f61147e59953525fa1039df803b8014b9f0b83bf9b4a2b6ccda1fd1453e63a3b4529c977dce75d22ea3f2a56150830c5f56c2543be7c364c7d01ef5e2d8463c8fe4fa3dac134ad5a07658531e739e769efee3567aa63e78f0021f81083e43f959e9760040203238ef0c729cbb07060e80a1b3c5b494ada7370f47be12f82bf0ef113e72d5e070dca6155ca8f6a86babf3d7372314967f),(176,0x1650b033efbf1672ee68dde7be0a6b4938ab97f2ad73d46d046b9cd5c632db75d0a8130ffc3080a18487d0eeb0c076312e16430b05487cf752cd6308ca29e1b7126721ca49b6f7935a5eb768291a4c589bcbb9442ddffc9e570bd3b00d9d756fddedf348f0de25847de3988ec45cafdc606c3fdd23423184dd06ea7ac9b3d521757ebbcb87220d1924e8082a941813ded0ce8ddc0df0c7635d60ec17e423d98d9716038149b14bd005381be2a0ff),(179,0x44f2950909a2adbec63ee43bfd22d3b7554f4ad771bcea1503a24ebafe13c64f7f9fc2256e0e2767b609dc1bf64d058aeb0d6e7927f8ea95129d60d06e5b2972ee1ed1800cfc0a1529d4565e5a624abeed2270e9e3fdb8ab205455bd169527e6b17c7c6137c68b8dc2a25ad64a84f9ed06fd97a391fbd8957f2a5bf756f0f3c915917da45d13c8ed2d9631f791db807c1f8465d89632682cf0909bba2544b3078f24ead33ae704f6e96a4be13e2c05f374eef9eaa321a4d9aa1defd7c95aa6bfc95ff),(182,0xe856448a76f1298bd7550f3a746a6690bc9bff78456fd2a09b610c8b3eb4d291bfb15a4dd9cf9acfea1578baf06f2d102ca08820cea5e0f8df51d0c0f0860bd67db9f697fabddbe5067ce46a173d5ee15a69234896a63159e6fa7178f7257cdf0388305c5fc1dbc068d0030f16a6c025988f98dd1cf25e53d1f125dc307a8e0542df42adc8a2822fb23bf74f23bf387f05477f069888db4fb339a7359205f1cc558dac54d1f7b24f576f169f0671f867a0394d4a3700245905ac5bfaaff),(183,0xa321dc249efa089414e2513d1f4a40380031f4143be287c20fe91f2cc07774d6f1a5fc0ac6fa0ff38208fdd3008a19caff5fbbd607bb463a12bfa53a8305714d985bc9ab67b4c8b4636506dfa59b7f944ac6f314e8d6007c4b8aa15dea65be4bdbdbbf6813f2ac546928cb9b7b372a34da015a6db7abf8877bc1e7b43e41e02f3f707cd989b807c41038e47204ee15519ed84fb925afdde5a175cf2892749d8ac90a295b76b547a75a8daa9d8766ac27926c1f057e51f457ae82df5ee2aa3dff),(193,0x29a2b405c6a12b256364fb4538afa357af147b89d479b4ac37047a43d38e40131516b7d41291f7b3b778060fbfdbbc2322d1339898c93c4e9a57e52b392ccf356e46a34c0473ece7a2709d2603b3f1e815dc1a924a0abeb3647cc997261a3dc080b02874a96db1619d84e5708324290f61d2d93c95dbf6277d3de1f7f3afe6ab4606959bbe34aac3a64c1fcd7d555105791349656e9a6960a7bcbcab468244fd3a2198f4e8944d050e8a16fa2bf28b2ee13c40833c022853bec2d1d25aa45608ff),(178,0x16a7f5eff7567cab303e5886dd02a54e7376427b36c24f4cb4f8298fe8336d113d945d49bd6fcbc2f349f50d5fd75f6d0b63e5bad7ecbc3dede119669bcba5913e357c2cb1a8ebe73570be395e714b0b53a5365a0ea1ee49b850b0b7a5609949f0a81a2fc90efdb0228fc778ec55ac07ca714e7223e31d40d270021e2271f80ef550daced986a319e113e4bc7cb4fb2b9fcc87f2b6df551872665925db4718f51bd8c108794e1cfbc7ed6066bfddc16f886d1032f15ea823d0a7be16ff),(171,0x76758130169764d2edd1f918c3b1952da7522dce1ac65e99ad4721df0065fa443da2a74f810e0443327bac42d24c330835e24f4cbefacb3b5a243ba080fa832eafbf5a3f23f3ef094afbfd4eb05ab7ad2168070b3ae4e7cb98c4e9e798982bac23baca1969fb983c2853cc40f87e1ae58366a488b51c26590e5eb888ce317926c800f0e053d2724f87fb85b2b5208c847ab5c9681ba5d550ba929245e856d864fd3e6dd3e8f0ee32950ff),(181,0x2030920ddc80025004188c7707776c7a2c6dd73556b92de60d7c2a4797f26bfe5c2e253a8c8be1888696c43e13114cdb274a6d8908c17b897d7bc670fae8034fc82d04cd3992d4d6ccebece0154fad71d2c29c104a865c8d9aa31a87888159b93c45fc2fc0faad6440946cc6354eefcf47b66f23fe13e5b0133413f2903c10fdd4f370bbe1213f2295443ba1b67023859f72f4adcc4d5fe757e023e36b378384a9aeeb1dd749c695aea8cab57d735fc5de3f54fcc3342ec5ff),(180,0xbb8690125b2f9da93108aa550378152b1956e0e57b9ebe65d526fa53104289c702416f0789b6da55dd7f2ee1638fe152df515269046566a4f3aa741404a0fce52a4a66578aafe454930016ffaad5122496532d40894082e5001eaaf393f058e88f403395b90cbd10702780c00218fc7ace7efdb313f3de91fe803baea725c09a76f5ab90a53ea9f03b532ac3ce46b86d215be8568db0119fa33f6a4272f8cb053d6518284d3e8bbd2936a52d1da948d8aaff),(178,0xa00df83be4db88fe4667977628d1c7c869dbabe9acf341585d6ff0b128f504a1eee16f5d931ea7674780c0407dd7774cf71dd11ee9612e865229ab634f8ec57b3073c290908b6fed3bef6f7e365a4c8e4756714eb7544ddf12cf08de5f75a2708f6acf301edfb855990330ef6b385b02ed16b95f4ceefd83d2b67a8a9a8bb83b02a53e7f161ba3619e1e0ae55d92bb8504c24c42f50b4d589c9bfd47d2af9526f1ed0861ab413ca6779894c4b5e1064fb41fe2a5cd7b3b51e800afca5a9ea562c8daf237d8eff)]
private def chunk12 : Array (Nat × Nat) := #[(184,0x102659757b22de838ee6abb2778c8dda875f275d0484764eb5503e0b3f901f116893e4e6c4538fa75c43921ddcc5a622c8aea6358d43eb761962eb9e0fb3f7d04f7ce05441b16cb73b6b8dd6f0b0a78b65087054a1f27dad321c8b37450a81be6605e55b829569f7e2977dc893fa4232685082fb70e26e4be8dab402b4bca48dec92c0a3cf9af0b116278026fe6b7205029300e77832d002180c73bea2fc6b96a0e724ebc8b621cf48cb11dbc1c21e17319e5bcfc7a08ae01cb40a18ff),(193,0x15745e6086dcbdac42429e0226aa0ab0aee27e26b84cf7ed8920ce3d3afe7baf39b495eaf4b138398464aec5253033d49ee4f1a78d5f57bee2e1fea9fa2d4ef05344ec6ecb5a9eeb233c433218f8ab45f0065ff56300bdd24fbaa6fd1cb8bf5b8d33780b3660677fa8d44df41ce4dc6bb177c8a39021c50bc52bae896babaf3e8d495179555b06ab3efb418c7c4b57252d0eeda10f4a7ae6afc692675a14e2f06c5fe6a18dfd1101b1200488d498318952598e35d42a12f56946f5677970c88c378d372aff),(173,0xcec24e38efd63a251f1e2b4934b68679a9e950a0dfe091d8905198a62c92a3a30d07a1820648399bcc357ede787af60263d0900e0d9b11e803725294fcaf93d3a2efdd0520c6bd1b5f79be3981703d945af223ec61aa01e2d347ce125fc22d7e35fdf1c41a25c3aef65c4d169165d838c3c772f296f9a57317f9979b666c7509f0699a74bec8bd165aad876e4f28b87f95bfd30396bf9a72304698ea1bfa39c44a018760d62d21ea0f1e7e1601ebf3cd4f204c988147ff),(184,0xfe9cbccb950773579f94f786f958750ca5ad63a76f093e99b0b07b47f734876e48abb1e9670d8a82667d36967aa8c06693a633822f9ddf96813afc0868f16a4993df4a91d162280d250e3ef7ad63d40f0e538c68a089bb4a91e936a4454877778080788cf419487f616b01fa88ca9fbbd1b2e7a80fe25ef613b5b2b774f8d4e3f8144fc7a82f1926a654c700861cecf59bc44f7eb888bf3b19658b8d56f5175699bdeafba705a5e217c04b328eda96d6dddccd31d589b0fad670a09e7b5ff),(195,0x2578ea64198f1c237b496eb773773d022bdb9573c188ed064a260c1e18b9e829933e99aadffa0863a1efc873fc8b7e16e501f8288f8217d78143aed1edcb328560a4d819cd235b6af4fe0273fe88ac3820d2346687242089a7c5d66b6f68465ba14ef916ce51493597c795dd92010aa84a6839a506130ae88d6c57287439db6b54374de99a8aa2d31797dc23592e894bc630cb5bf84eafc2cf645ee0500c33828fbc6b53165521c8a3dc2c3f80b2fca4eb4e4a0ad7fa78f276b32accc959f22cf1ac6e45918ff),(183,0x20a4750397f2b0eecc5d2c6ef8e9fa179681d8c0372de5d8c371b60c7361ce8d7d737a31ad7345f0bac0e47e4ddcb82420a22d383a40a41223796b19bb4ef20ba986cd5449c8e19c0b225b2a3a4b562da28b14b67c82836ca8a94ab26c623a4f9589dbbd42822506b71c975a32d8bcb782622ff6fcbe90aa77024f136bef6d944e1a91a1b3b5ac97a89414a84fd84f0b8955800ea8522e62d9dbd6de065bfbabc80ebae818aeaacdca24001c2385c2e213f28ff),(188,0xa6b4d62eaa633d3c79ef414981ea2f96f7fd5dbbe915fbad8bbf08ee425dbce57db47229df567bc75dec6d31efd0cbaf3226af41d983122d16a4dd8643945584d2ac0b06d848345925ec314afbdb5d3c06d7ee01521ddf45da85bcc3cf8b514624d391dc18001459a3d15ec5af4b56426f067995288a7255f7549ae31800e189b07cac0a4e9ddd2fac9f54dfce4a4d3dccfe7f7379fbc0367eb55288a54b378ddc5aae16fa06bc053b65a6b767a623db6016c3004659d5466535ee16ff),(195,0x4b6085bb7671df9598c700bafcebd056a428104c0664e9157f87ad5da8165740382f0f7c1b0f5e83c4748db64ca0536fc0089140e4341098f197b57dde9fdb388f0a38f0f47192dfc6efff635818ed0ba6af3fc391d11ae896e90ea0d5b805d5f3de93c79940f97fe3bb73eb547b3a61044f96c4ccd6dd98bde4293eceb17ec234e8e433e02a9935745c787f76204d82176a6c0ad6199e90bca714cd0bbed10df014f4ef59f86d8bd2ceb1754489610781df4c792bc93cdc3400f43a879e3ca),(199,0x2cc01c477e506958f97ffa7e7c0c0ccaa766f19ce9d625adc5a99cc6828f9a5f080087ed2851cebac31d3cc25c625b78a973a33792c8c1a612616ef9a3542b13339ae5833cdd46b226f9ae739d6369f54458f6714e468275e95bcb5ef5b99ff53b98d524e96f93b5e90db87ad904e60a34f68ddde18a3fb2f4ee147174615ec9a102cbe3b774e5fc7fde993463210a84bbec199a36ddbb7b35b4c0860c9dcc9823ace150c7aeb097e781bc767fb0e0333780b3570b4e7704a5b99d428b2149a35d66d05874210785530109807f),(189,0x5d056db9fa158a454ad5e6b8f481e45a250506e89080ecf080df52c650bd24003dfce090dc1496fa04a69d0e263cd3f73157f6d13d151034ce55fab87050986b62309458a60aad4b75ee880c94c991fcb8be60235fc614faaa7695412f3fa55c8db8c7358af8f450f7388335294569556d4312def7caf5dc26dbb9b88a9b318f080df7f0b03cdf803f592981628ef581df56f2593edb03caa01b6dd610c4445332a089208001ca76a6d08497f28189402340e0d78ff),(197,0x410c3bf53384b86ac1a958c7048312009300c8bf9d926b507a02b2fcb80aa634050381026ec9530879d819a1b3acfa8af0a943cddfa63fa96d559dcd2457cd1f816ac2207e18a46953d967cc5926e49d473892f8f940f217b2632786acdd0996be611964c1a7568f3680632c3c4a23f806b149b76311158c1dbcfd1ed2ecb6abfd67d837618be95dbc45bf7a6bf665b48d73a4836203bf227a23cf6b7620de8cc8f6451ee4761ee5e090645c4ccf758af9e540a02cf17bdbee9903dc38fff539e10e39914048b5c729ff),(178,0xc1a2b8cb84800b0334ad3ad089bf845b1c47cd00f38e58437c7e0c41f0ac14fb266475bdeffcc043786ad8b7e53c9b34948b25866e2d255109dfdb60a0dae28d73d1882892304d64c6d370d2d07ecc60505bf6249997cae8c7297b60e7c406a54525cabda62a8b94381e933e6092c52bdc7cebe6a09e03d3a2dd9a3789be657a19b46fb03735893932379c8e94bcdb1cda9a1597a223847abce069dc87c2dc6f818eff7b78076004d541c36451d8e07ce6ff),(205,0x860f38b4f0f77438014c006a15a38f31e1b68a0d9ac38121f150ef550e634f2d5b68cc86a88421081200f29e38822cd9041ddc942e7b49c91c2b98bfc57e1bf6c1efbb72cf18fbae92c8ab363a1350302909f00c730181f983ff213ca629e8150b1e9e5eebbb2164050e0a90eac98d4e6db16bf5346e8070acd8d799cb4ca97831c10504586a421ec76fea2aef7ae8473f7236198b669f4a38ed8d8eeaea958413dcdb4a52c937dd42af7e22e36536966ad80cc78386b79086d4e6928bd1e999b2b4d886bc4be313eaff),(189,0x768f60147977b8f412682648b38949d2ab751c120981677b2484f48344b8db176b6d28c7a15a9004995038383030150193848fe85c743e13236e138d8cf86090c64e5fa9ab1f3a7da3c12d7e000095265aa6560c25f51ce710f7a730148585ec5a13c8785b76177a7483bade751695ab8a3ed3cf737a435ef68d9d5661858a4187dcaa2970469d9fb1575108f300a22cbafe4e406ab5156d812b642c72438a849e84fa10ebc192bcc22f8310fc0acac289898170d2ac30f3e5eff),(207,0x1d7bf86acc828bada5705e406901057da31c476d445839eed2cc2307cdfa674926804e9f35904453453a6bc9154b4bafa1a0d39adf4d94c1f94251c2c90b69975db09d9f9a218132cb4a2ec89902e9178e8b12553c43ec0fd11fc0c647b80f0b1fc7353daefba76d909c8012ff1a92cd6ce01d6c1d788c1a43e68969584b219d96953c021f9e145fb62ee7c718f7a5cfa886bcb0a6d2d05c5782856d267d35ff4feae46eabdd1df5ecd71c9a96ea96ca19f3ccb44de4190e6612d4df6bb4d51f02d8b0079fe48dc9584718e749d00cbff),(189,0xcace3c89332d233ca83b2304184873f01e66f04c93428036fecad4051a592805214d0e16933d7863d400504067db87910a6d146350d004f6ac973417ae11c53e743b7cb8653a0db8b8848f744a0726aa16aab5c215a2b3f939f0ef5a09df5c5e187c19e35e492377d4bbaf1b497e08443c20033f04ab67201280225975c827f5e25c822fe5b10ac692c96110116c655b5116f50803b734c98e71d84f04933ac4e96e68a99f17f298892f58d12fb03d13627d8ee2ce8099652ae219d72e1d4755ff)]
private def chunk13 : Array (Nat × Nat) := #[(186,0x98fb2bd8a0586bfda3b9cb2cf38c4ef88dda2d2ae8a2dd93e95d2b8016fd4b16ee499110f10e7592a35f6589f03f2dd8cff845a03ae0db7bb238877c8cd5b673ed067c51718924108209e4904004bee3496f68d8f104c27fc17d03d19ea4fd1aa439aa06b1a1441f38a60620a7b7c7996b2d63e2af1914404f7f95eebf68f023b8062a61d7840435eed468a8611a725503c8e6f1b7b123f2b884bcfc7c319b5a45b67471eb2a35f2e46be311c9fdd5ed1e8bd858f0a05042e3b68c27e9ff),(203,0x249e85b6c179536acb8b36dde10bf7ca787a02edec1bb017ad29bac5ad6eca2ac86b4cc11c3e49c56057bf5c9391d2618b3821683435ace3aad6c7c400166cd2f2ba2acf5736294ee5003bf294201620365d4af457ab1831dc2c688e63e1e97f79781594d813eb3e08e7056a7212f69b290639fb395c69c952c8885b2682d9afee95f9ff4f0069f94a5618bbf99b2eec86c84f4aed1dde9b670a820a167ed7451500a88d0dc838cd78fb15314d76624c4218c25dcd0f6ad1b8711b9cec0ba68a46dde5f6ff),(199,0x494b02eb274b9fd9e7677f7932d44e3457ba66120db130e64c42319c9281f5b7a36a5117006d844abd148d5c798b375fee51f002dffc6ef00c564c7156caa6a1d6d829ec1e7c5294023b4f511dc2648a34211c5cf4a9716c91d3c6a3c1553356ef0af726828caafa1257ef0862904d1a1700be54ea28f65675a377d82fcd4ac7f01257f4e177b52dc41c7f1b782dcfde76a690e11e74669c666ec9e39997eeca11d11b55553a523d2160d820f31e916dd74a524253350af0b2d7dcae4bd77d59bb2b41b6ff),(215,0x32c275b9f12989cd5054355a881361465d2342d64c3961180c0b7a7a790933232440184dc29682917f53edaffe7926f7d8bcde8d67576284e716287a689d133eb1deea5014e1835ee8ccffbbc0147f50734da62f84a43cde4307bda4babfed4a11c4f82527889b5301ed02c8bc3220ceeb42fc2119045109f4533cc6801d071872f2d0510858139c800f8c5ff77f3a7bcd4e5f5d50be15873e212fb393c630a85fe55b33faee7064b78f217a8f64161ad53894dbfb31142095ede6a55c99f08a40c881e855e7762583000ff),(211,0x12520ad54a6c439998e8679a432bb42b9719cac4791b128588b379217ec674d7bb2b5697927666613e804ab89d7fac7a1bf9acf419ad323e6842504c4d0ec143a20c2af29d02b4917e530a6f9c0f7cbb1d361d836afc33b95149a43055bc11da637ce04ead62012bba7d88e0c246828ebe2a6dc6b86ec00c97762b3feda8c68dcccc33159bc5140114578ec5bdc75da03867f0685728342de6fc15ca98c3bb258fe99cccb9abff4b4541339deb879d621e012bf08e34b89a5a6ef5cb74200e858dbe119cfaeae2437974099654377e8ff),(218,0xf11c91c9370a1354280955c7a77e35da36e4efb45a5509d77a20156969ad861a00dc620402f7d2c25bfaac15d168e332db389473331ea3e0922efbcecfdadf8878747ab95aa8fb0ff75633f548a5b676405cea2180e09146105f718f3cd9e0093fa1e08a4993037248e1d4b0131d895992a22c7265252695dacc7310c572a9190c81b85f8c72453cebf7ebbd8393408e0d7020d99d1d294e84850e0c3cc1b9d8470d00dc5f597087f0ed5a11e71167f74ebe93ccaa41902bda244f3bea931f03c5f8d5b042373020014a55383a0519ad59c3b182befaff),(221,0x1325f7f31f651e7ff6687dc4818f5cd335bd7df9d1cddc2b81d3222e6353e6cf020dfb45da8b656796f96cad78cd1ed8c5a2cf0963e77ce9300231489be0af20ef8a34382a3cee4dd6a29277ca8e452a5bc33ad7ad66521bfd1e93fdb5079549486ad1aa26d8409f6734dc94216d23ae2773eeb7551d7f3174e35680a0fd86050b150e5241a0203d013ac27662353b01af4092a198090b702a0821b640d230f27713cd769d74b4a5a7c6b3ea038595a250dd7667a4d39847ccba5259ce059402534618adf908aff912bc0f4ed0b95f01b92bfbb4cf5e3cf08a1f886fff),(217,0x190394eef5247c42c2b3f465a6650437aab43d2ee515850670ee094ee3925b3763d357f16787bf8a305fc98f11f8f21e1d918a58f48b6a25ee3079cfce43143d84328704af7008a430a7e095bb1832b6230431451d76d9a9dca8cb6605d895dd1d4cecfb050c5018629b671cee4589c284070770714ca9e05dffcc75d0ea524fae3efe3d48e7855f935a3d5bce8374fcb03167875e690e0c48e44d9a4d36bebc253cf9a6b4ddc264b0e47b0e96e18c0664d7417f26741d0a5425e32f19454a10e799a15c50a675a4ceabf3189d0ff),(218,0x24a699159b8e7f8d2bc0107e5252fd74257fc056384b4857127265e46ddf233cbf53532574b23c3cc2ced046d8355e4fcc0024b67b24cbc816743122a660355bc0205352fc15f2d8d2d7a7da6bb977452fc0f4b89c6d0f66bdea6bc105ffd03c9feca450890eef170dc386a956cafea44db2828259c764b3d02bcf450e92a4ed0074a369b64aad66fe0c91dd4ebd567c3fd70ca9eb34c5e330db4b6fff0b609b44d9a7662f7599e8c16aa9690b9bd522e40af1172d3b1fbe05b3f09078e403c20dc8e609589f8ee2cd7cc13da84710d5f0870767b8291273deff),(199,0x560e7a6190cd04b527f7b5e2c3a29f821b864b0f666fa5cff8d22e47db67259c9f213981e1027b76d5a080df0671f804499205625086e208f8ae5931804460c44b3b24fb294b69b38108b8c5e96d4325a1af3f8cdeec92d6718688c5cf90197f16a9692c7fd892c3e25452ec552edea6c352fa6f363ea1e70fc2c4b53c05b7ef0c899301c6d771a21c14690461d9d23257abd726b370d4c057476787aca45041836aab0928c40b4358864aadad2286f0d9248ae6aa0dea5efde6307cbae5c6a2bf94aa9bf69371508b6e34af6b5a5a657f),(226,0xe3fc55f6b977d837d80388b1810a96e89b21cae1799f0fb7988fa3bf1c3fc75bdea240ce1a4990bd71e7990888dcfe50012feae926851234254d33b6b4a9ebefb4f5226f4254afe5eba3d52cf05802f0b684a530d637690a78d8d497909b42e4fc64fe2ef6ac6527ed661e52787348daa647c2de0913f50d73882528f4ee8ba2d85b027821901981b176f46c929249b71488b1eff00723acd0ecc4e4672cc41df4eae55dcd2b8aed83c8afa74fe91d35dab990f099f451d2d0f7db4062616c408835fbe40f06c0537f21b025c5af41ae53a6de1c8c210ca5a0a95e59e3c1777288143a904db469b54f36e4c581b3a8ff),(103,0x19d5f835c297f683fe400f51d9fc457fd5817f3e7cdaa85bf56cff8a9f53fdfe3bfd5e671ffb1dfc4a47ed37f147f74cffad8fe70f12ddffb78cfa01fc216bf75366ff8c6fe366bf597c3be4bd67e43f0bcafe9373e5d3fa177fc5e07fb9df1f64ec42df72fa6961f276ffc01f819bf29919f0c8dfd21358e70f78b9a4a7411ea4fdef985cc630dc2d5bd1bf9e47910495bfedb8dfe67ccdebd1091fae614ce589c8b173c4bef6ff)]
def pages : Array (Array (Nat × Nat)) := #[chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13]

def piece (i : Nat) :=
  let (n,w) := (((pages[i/16]?).getD #[])[i%16]?).getD (0,0)
  decode n 0 w

def span (start count : Nat) := (List.range count).flatMap fun t => piece (start+t)
end W40RiceTape
namespace W40TrieUpdate
open W40MaskTrie

/-- Return no replacement when the requested column already has all incoming worlds. -/
def updateAux (bits : Nat) : Nat → Trie → Nat → Option Trie
  | 0, _, _ => none
  | _+1, t, 0 =>
    let newValue := t.value ||| bits
    if newValue = t.value then none else some (.node newValue t.left t.right)
  | n+1, t, i+1 =>
    if i%2 = 0 then
      (updateAux bits n t.left (i/2)).map fun child => .node t.value child t.right
    else
      (updateAux bits n t.right (i/2)).map fun child => .node t.value t.left child

private theorem atZero (t : Trie) : get t 0 = t.value := by cases t <;> rfl

private theorem atSucc (t : Trie) (k : Nat) :
    get t (k+1) = if k%2 = 0 then get t.left (k/2) else get t.right (k/2) := by
  cases t with
  | empty => simp [W40MaskTrie.get,Trie.left,Trie.right]
  | node _ _ _ => rfl

theorem spec (bits n : Nat) (t : Trie) (k : Nat) (enough : k < n) :
    updateAux bits n t k = if (get t k ||| bits) = get t k then none
      else some (alterAux (fun old => old ||| bits) n t k) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [updateAux,alterAux,atZero]
    | succ i =>
      have limit : i/2 < n := by omega
      rw [atSucc]
      by_cases a : i%2=0
      · simp only [updateAux,a,if_true,ih t.left (i/2) limit,alterAux]
        split <;> rfl
      · simp only [updateAux,a,if_false,ih t.right (i/2) limit,alterAux]
        split <;> rfl

def update (t : Trie) (k bits : Nat) : Trie :=
  if bits = 0 then t else (updateAux bits (k+1) t k).getD t

theorem read_update (t : Trie) (k q bits : Nat) :
    get (update t k bits) q = get (add t k bits) q := by
  by_cases z : bits = 0
  · simp [update,add,z]
  · rw [update,if_neg z,spec bits _ t k (Nat.lt_succ_self _),get_add]
    by_cases same : (get t k ||| bits) = get t k
    · simpa [same] using (show get t q = if q=k then get t q ||| bits else get t q by
        by_cases eq : q=k
        · subst q; simp [same]
        · simp [eq])
    · simp only [same,if_false,Option.getD_some]
      exact get_alter t k q (fun old => old ||| bits)

theorem update_good {v : Nat → Bool} {world bits : Nat} {t : Trie} {l : Lit}
    (good : Good v world t) (legal : bits.testBit world = true → v l.1 = l.2) :
    Good v world (update t (key l) bits) := by
  intro q yes
  rw [read_update] at yes
  exact add_good good legal q yes

end W40TrieUpdate

namespace W40TrieFastSweep
open W40PackedBoard

theorem subset_iff_same (incoming current : Nat) :
    incoming &&& current = incoming ↔ current ||| incoming = current := by
  constructor <;> intro eq <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h := congrArg (fun n : Nat => n.testBit i) eq <;>
    simp only [Nat.testBit_or,Nat.testBit_and] at h ⊢ <;>
    cases e : current.testBit i <;> cases f : incoming.testBit i <;> simp_all

def putOnce (b : Board) (l : Lit) (bits : Nat) : Board :=
  if bits = 0 then b else
    match W40TrieUpdate.updateAux bits (key l+1) b.bits (key l) with
    | none => b
    | some t => ⟨b.width,t⟩

theorem putOnce_eq (b : Board) (l : Lit) (bits : Nat) : putOnce b l bits = put b l bits := by
  by_cases h : bits = 0
  · simp [put,putOnce,h]
  · rw [putOnce,put,if_neg h,if_neg h,W40TrieUpdate.spec _ _ _ _ (Nat.lt_succ_self _)]
    by_cases eq : bits &&& col b l = bits
    · have yes := (subset_iff_same bits (col b l)).mp eq
      change W40MaskTrie.get b.bits (key l) ||| bits = W40MaskTrie.get b.bits (key l) at yes
      simp [eq,yes]
    · have no : ¬ (col b l ||| bits) = col b l := fun h => eq ((subset_iff_same _ _).mpr h)
      change ¬ (W40MaskTrie.get b.bits (key l) ||| bits) = W40MaskTrie.get b.bits (key l) at no
      simp [eq,no,W40MaskTrie.add,h,W40MaskTrie.alter]

private theorem swapAnd (a b c : Nat) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← Nat.and_assoc,Nat.and_comm a b,Nat.and_assoc]

def propagate (b : Board) (u : Nat) (c : List Lit) : Board :=
  match c with
  | [x] => putOnce b x u
  | [x,y] =>
    let f := col b (neg x)
    let g := col b (neg y)
    putOnce (putOnce b x (g &&& u)) y (f &&& u)
  | [x,y,z] =>
    let f := col b (neg x)
    let g := col b (neg y)
    let h := col b (neg z)
    putOnce (putOnce (putOnce b x (g &&& h &&& u)) y (f &&& h &&& u)) z (f &&& g &&& u)
  | [x,y,z,w] =>
    let f := col b (neg x)
    let g := col b (neg y)
    let h := col b (neg z)
    let k := col b (neg w)
    let fg := f &&& g &&& u
    let hk := h &&& k &&& u
    putOnce (putOnce (putOnce (putOnce b x (g &&& hk)) y (f &&& hk)) z (fg &&& k)) w (fg &&& h)
  | other => visit b u [] other b

theorem propagate_eq (b : Board) (u : Nat) (c : List Lit) : propagate b u c = visit b u [] c b := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, tail⟩⟩⟩⟩⟩ <;>
    simp [propagate,visit,intersectFalse,putOnce_eq,Nat.and_assoc,Nat.and_comm,swapAnd]

def sweepFast (rows : List (List Lit)) (mask : Nat) (b : Board) : Board :=
  rows.foldl (fun acc c => propagate acc mask c) b

theorem sweepFast_eq (rows : List (List Lit)) (mask : Nat) (b : Board) :
    sweepFast rows mask b = sweep rows mask b := by
  unfold sweepFast sweep
  simp only [propagate_eq]

end W40TrieFastSweep

namespace W40WaveTape
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint

abbrev State (rs : List Region) := {b : Board // ∀ (v : Nat → Bool) (r : Nat),
  AllFit v r 0 rs → (∀ j, modelsClause v (read j)) → Good v r b}

set_option maxRecDepth 16384 in
def initial : State members := ⟨W40DisjointInitial.normalized, fun v r h _ => W40DisjointInitial.good v r h⟩
def mask := (1 <<< 17329)-1

def advance {rs : List Region} (old : State rs) (page length : Nat)
    (new : {b : Board // W40TrieFastSweep.sweepFast ((W40RiceTape.span page length).map read) mask old.val = b}) :
    State rs := ⟨new.val, by
    intro v r fits rows
    rw [← new.property,W40TrieFastSweep.sweepFast_eq]
    apply sweep_good _ _ (old.property v r fits rows)
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact rows j⟩

private theorem bit_live {r n : Nat} (h : r < n) : ((1 <<< n)-1).testBit r = true := by
  simp [Nat.one_shiftLeft,h]

theorem refute {rs : List Region} (last : State rs) (width : size rs = 17329)
    (closed : (conflicts last.val 1040 &&& mask) == mask)
    (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) (c : Region) (mem : c ∈ rs) (holds' : holds v c) : False := by
  obtain ⟨r,_,bound,fit⟩ := select_world rs mem holds' 0
  have clear := conflicts_clear (last.property v r fit rows) 1040
  have below : r < 17329 := by omega
  have eq : conflicts last.val 1040 &&& mask = mask := beq_iff_eq.mp closed
  have bit := congrArg (fun m : Nat => m.testBit r) eq
  have hit : mask.testBit r = true := bit_live below
  simp only [Nat.testBit_and,clear,Bool.false_and,hit] at bit
  cases bit

theorem result {i : Nat} (low : i < 1899) (last : State members)
    (closed : (conflicts last.val 1040 &&& mask) == mask) {h : W40Coloring.Coloring}
    (hp : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (hq : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := by
  intro pk x y z w
  apply Classical.byContradiction
  intro hn
  apply refute last W40DisjointInitial.width closed _ (tableModels pk hn (W40Rules.fixedUnits_hold x y z w)) (regionAt i)
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩
  · exact compatible (treeAt i) hp hq
end W40WaveTape

namespace W40WaveTape
open W40Joint

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b1 := advance initial 0 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b2 := advance b1 1 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b3 := advance b2 2 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b4 := advance b3 3 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b5 := advance b4 4 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b6 := advance b5 5 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b7 := advance b6 6 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b8 := advance b7 7 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b9 := advance b8 8 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b10 := advance b9 9 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b11 := advance b10 10 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b12 := advance b11 11 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b13 := advance b12 12 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b14 := advance b13 13 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b15 := advance b14 14 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b16 := advance b15 15 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b17 := advance b16 16 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b18 := advance b17 17 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b19 := advance b18 18 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b20 := advance b19 19 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b21 := advance b20 20 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b22 := advance b21 21 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b23 := advance b22 22 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b24 := advance b23 23 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b25 := advance b24 24 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b26 := advance b25 25 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b27 := advance b26 26 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b28 := advance b27 27 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b29 := advance b28 28 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b30 := advance b29 29 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b31 := advance b30 30 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b32 := advance b31 31 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b33 := advance b32 32 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b34 := advance b33 33 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b35 := advance b34 34 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b36 := advance b35 35 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b37 := advance b36 36 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b38 := advance b37 37 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b39 := advance b38 38 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b40 := advance b39 39 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b41 := advance b40 40 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b42 := advance b41 41 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b43 := advance b42 42 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b44 := advance b43 43 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b45 := advance b44 44 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b46 := advance b45 45 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b47 := advance b46 46 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b48 := advance b47 47 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b49 := advance b48 48 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b50 := advance b49 49 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b51 := advance b50 50 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b52 := advance b51 51 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b53 := advance b52 52 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b54 := advance b53 53 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b55 := advance b54 54 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b56 := advance b55 55 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b57 := advance b56 56 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b58 := advance b57 57 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b59 := advance b58 58 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b60 := advance b59 59 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b61 := advance b60 60 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b62 := advance b61 61 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b63 := advance b62 62 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b64 := advance b63 63 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b65 := advance b64 64 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b66 := advance b65 65 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b67 := advance b66 66 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b68 := advance b67 67 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b69 := advance b68 68 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b70 := advance b69 69 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b71 := advance b70 70 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b72 := advance b71 71 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b73 := advance b72 72 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b74 := advance b73 73 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b75 := advance b74 74 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b76 := advance b75 75 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b77 := advance b76 76 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b78 := advance b77 77 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b79 := advance b78 78 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b80 := advance b79 79 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b81 := advance b80 80 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b82 := advance b81 81 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b83 := advance b82 82 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b84 := advance b83 83 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b85 := advance b84 84 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b86 := advance b85 85 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b87 := advance b86 86 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b88 := advance b87 87 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b89 := advance b88 88 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b90 := advance b89 89 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b91 := advance b90 90 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b92 := advance b91 91 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b93 := advance b92 92 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b94 := advance b93 93 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b95 := advance b94 94 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b96 := advance b95 95 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b97 := advance b96 96 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b98 := advance b97 97 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b99 := advance b98 98 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b100 := advance b99 99 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b101 := advance b100 100 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b102 := advance b101 101 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b103 := advance b102 102 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b104 := advance b103 103 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b105 := advance b104 104 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b106 := advance b105 105 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b107 := advance b106 106 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b108 := advance b107 107 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b109 := advance b108 108 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b110 := advance b109 109 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b111 := advance b110 110 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b112 := advance b111 111 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b113 := advance b112 112 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b114 := advance b113 113 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b115 := advance b114 114 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b116 := advance b115 115 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b117 := advance b116 116 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b118 := advance b117 117 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b119 := advance b118 118 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b120 := advance b119 119 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b121 := advance b120 120 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b122 := advance b121 121 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b123 := advance b122 122 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b124 := advance b123 123 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b125 := advance b124 124 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b126 := advance b125 125 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b127 := advance b126 126 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b128 := advance b127 127 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b129 := advance b128 128 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b130 := advance b129 129 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b131 := advance b130 130 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b132 := advance b131 131 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b133 := advance b132 132 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b134 := advance b133 133 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b135 := advance b134 134 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b136 := advance b135 135 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b137 := advance b136 136 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b138 := advance b137 137 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b139 := advance b138 138 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b140 := advance b139 139 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b141 := advance b140 140 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b142 := advance b141 141 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b143 := advance b142 142 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b144 := advance b143 143 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b145 := advance b144 144 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b146 := advance b145 145 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b147 := advance b146 146 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b148 := advance b147 147 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b149 := advance b148 148 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b150 := advance b149 149 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b151 := advance b150 150 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b152 := advance b151 151 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b153 := advance b152 152 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b154 := advance b153 153 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b155 := advance b154 154 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b156 := advance b155 155 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b157 := advance b156 156 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b158 := advance b157 157 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b159 := advance b158 158 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b160 := advance b159 159 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b161 := advance b160 160 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b162 := advance b161 161 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b163 := advance b162 162 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b164 := advance b163 163 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b165 := advance b164 164 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b166 := advance b165 165 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b167 := advance b166 166 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b168 := advance b167 167 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b169 := advance b168 168 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b170 := advance b169 169 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b171 := advance b170 170 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b172 := advance b171 171 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b173 := advance b172 172 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b174 := advance b173 173 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b175 := advance b174 174 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b176 := advance b175 175 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b177 := advance b176 176 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b178 := advance b177 177 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b179 := advance b178 178 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b180 := advance b179 179 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b181 := advance b180 180 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b182 := advance b181 181 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b183 := advance b182 182 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b184 := advance b183 183 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b185 := advance b184 184 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b186 := advance b185 185 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b187 := advance b186 186 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b188 := advance b187 187 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b189 := advance b188 188 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b190 := advance b189 189 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b191 := advance b190 190 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b192 := advance b191 191 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b193 := advance b192 192 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b194 := advance b193 193 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b195 := advance b194 194 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b196 := advance b195 195 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b197 := advance b196 196 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b198 := advance b197 197 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b199 := advance b198 198 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b200 := advance b199 199 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b201 := advance b200 200 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b202 := advance b201 201 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b203 := advance b202 202 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b204 := advance b203 203 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b205 := advance b204 204 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b206 := advance b205 205 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b207 := advance b206 206 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b208 := advance b207 207 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b209 := advance b208 208 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b210 := advance b209 209 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b211 := advance b210 210 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b212 := advance b211 211 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b213 := advance b212 212 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b214 := advance b213 213 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b215 := advance b214 214 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b216 := advance b215 215 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b217 := advance b216 216 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b218 := advance b217 217 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b219 := advance b218 218 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b220 := advance b219 219 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
end W40WaveTape

namespace W40Joint
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection W40PairData W40FullPairs
def closed := (conflicts W40WaveTape.b220.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask
def Passed := closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  W40WaveTape.result low W40WaveTape.b220 verified hp hq
end W40Joint
namespace W40FullPairs
abbrev Passed := W40Joint.Passed
abbrev pair_target := @W40Joint.geometric
end W40FullPairs
namespace W40FullCover
open W40Coloring W40Reflection W40PairData W40FullPairs

private def tip : Plan := .leaf false
set_option maxRecDepth 16384 in
def tree : Plan := (.split (12,13,14) (.split (10,11,12) (.split (0,1,2) (.split (13,14,15) (.split (7,8,10) (.split (0,1,3) tip (.split (8,10,12) tip (.split (1,3,4) tip tip))) (.split (3,4,7) tip tip)) (.split (11,13,14) (.split (8,9,11) (.split (7,8,10) (.split (9,11,12) tip (.split (2,3,4) (.split (6,8,10) tip tip) tip)) (.split (2,3,4) tip tip)) tip) (.split (2,3,4) (.split (6,8,11) tip (.split (5,7,8) tip tip)) (.split (1,2,3) tip tip)))) (.split (5,7,8) (.split (13,14,15) (.split (1,2,3) tip tip) (.split (10,11,15) (.split (11,13,14) (.split (8,9,11) (.split (5,8,10) tip tip) tip) (.split (7,8,10) tip (.split (1,2,3) tip tip))) tip)) (.split (8,9,12) (.split (5,6,9) (.split (11,13,14) (.split (9,11,13) tip (.split (1,2,3) tip tip)) (.split (13,14,15) tip (.split (7,8,10) tip tip))) (.split (1,2,5) (.split (4,5,6) tip (.split (13,14,15) tip tip)) (.split (7,8,10) (.split (13,14,15) tip tip) tip))) tip))) (.split (0,1,2) (.split (13,14,15) (.split (2,3,4) tip tip) (.split (8,9,12) (.split (1,2,6) tip (.split (9,10,11) (.split (2,3,4) (.split (8,11,12) tip (.split (9,10,13) tip tip)) (.split (3,4,5) (.split (1,2,3) tip (.split (4,6,7) tip tip)) tip)) (.split (2,3,4) (.split (7,8,10) (.split (8,10,11) tip tip) tip) (.split (7,8,10) tip tip)))) tip)) (.split (8,9,12) (.split (9,10,11) (.split (13,14,15) (.split (1,2,3) tip tip) (.split (7,8,11) (.split (6,9,10) (.split (1,2,3) tip tip) (.split (9,10,13) tip tip)) (.split (8,11,12) (.split (6,9,11) tip (.split (1,2,3) tip tip)) tip))) (.split (11,12,13) (.split (7,8,10) (.split (1,2,3) (.split (3,4,5) tip tip) tip) tip) (.split (7,8,10) tip tip))) tip))) (.split (6,9,11) (.split (13,14,15) (.split (8,9,12) (.split (11,12,13) (.split (11,13,14) (.split (0,1,2) (.split (3,4,5) tip tip) (.split (1,2,4) (.split (10,12,13) tip tip) tip)) (.split (0,1,2) (.split (7,8,11) (.split (2,3,4) (.split (1,2,4) tip (.split (12,14,15) tip tip)) (.split (1,2,3) tip tip)) (.split (1,2,3) tip (.split (3,5,6) tip (.split (0,1,3) tip tip)))) (.split (7,8,11) (.split (1,2,3) (.split (8,10,11) (.split (8,11,13) tip tip) tip) tip) (.split (7,8,10) tip (.split (6,9,10) tip tip))))) (.split (7,8,10) (.split (8,10,11) tip (.split (8,10,12) tip (.split (1,2,3) tip tip))) (.split (9,10,11) tip tip))) tip) (.split (0,1,2) (.split (9,12,13) (.split (2,3,4) (.split (11,13,14) tip tip) (.split (1,2,3) tip tip)) tip) (.split (9,10,12) tip (.split (6,9,12) (.split (7,8,10) (.split (2,3,4) tip tip) tip) (.split (5,6,9) tip tip))))) (.split (13,14,15) (.split (0,1,2) (.split (8,9,11) (.split (9,11,12) (.split (6,10,11) tip (.split (2,3,4) (.split (9,11,14) tip tip) tip)) (.split (5,7,8) (.split (5,7,9) (.split (12,14,15) tip tip) (.split (2,3,4) tip tip)) (.split (9,10,11) tip tip))) (.split (2,3,4) tip tip)) (.split (1,2,3) (.split (11,12,13) (.split (8,9,11) (.split (2,3,6) tip (.split (5,7,8) (.split (1,3,4) tip (.split (1,2,4) tip tip)) (.split (5,6,9) (.split (11,13,14) tip tip) tip))) tip) (.split (6,10,11) tip (.split (6,9,10) tip (.split (4,7,8) tip tip)))) (.split (2,3,5) (.split (7,9,10) (.split (3,6,9) tip tip) tip) tip))) (.split (9,10,12) tip (.split (0,1,2) (.split (11,12,13) (.split (9,11,13) tip (.split (7,8,10) tip tip)) tip) (.split (2,4,6) tip (.split (8,9,11) (.split (4,7,8) (.split (6,9,10) tip tip) tip) tip)))))))
set_option maxRecDepth 16384 in
theorem emptyTree : Needed Target tree [] := ⟨⟨⟨⟨⟨⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩⟩,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩,⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩⟩,⟨⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩,⟨⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨True.intro,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨True.intro,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩⟩,True.intro⟩,⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩⟩⟩,⟨True.intro,⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨True.intro,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩⟩⟩⟩⟩⟩⟩
def routes : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xc36190b8541a0b0481c09e6f27539dcae471b81bedd6e36db2d66ab51a4d067b399acb64b215cac55aa14e9f4f26d2e964aa49228f472311489441bcdc6d32180b457229086e341889c461a07800,0,0,0,0,0,0,0,0xc9649219047639168ac421b0c85c2a0b0480c01fefd7e3edf4dd6e36db2d666b2590c5623057cb75b27d3c994c25d2c9246a29128841200fe7e32188c2572a950843d1e0e86e31148a0461a0b844,0,0,0x3138941e07027fbe5f0f3793b1d6e973b99cae471b89c2d56a34da0cf6732d8ec65f2f568ae562ad50a752a6d2a9147a390e803f9f8de6e369a4b4512491468270d088,0,0,0,0,0,0,0,0,0xc9e4d239147e3d1a8cc4e250f7f3e5f0f77b3b1d4e67137d7cbd5d2e168ae562ad007f3f1f4f46f371b4d048138c2,0,0,0,0x30b854220d03813cdd4e772b91c0dd6db59aad46934196c9572b156a74fa7936974b255228f472311489441bcda6430168ae45210dc6831138ea,0x321904522101803f5f8fb7d3c18ac460add329841188aa541e8f074291411c,0xc0600fe7ebf1f6fa62b1182be4ca6104803f9f8c4552a0f4783a14936,0,0,0,0,0,0,0,0x189c49fef97c3b1d6e9733898ec65f2f568ae562ad4a87401fcfc6f371b4d2512494e,0,0,0x60f03813cde4eb73b95c8e370b55a8d36833d9ccb572b156a853a95369548a3d1c6f371b4b4451a16b,0,0,0x19348e451f8f46a33138943dfcf97c3ddecec75399c4de5f2e970b4572b156803f9f8fa7a379b8da682418e,0,0,0x1904522101803f9f8fb7d3c182be5b2653082401fcfc622a9507a3c1d1b3,0,0xc864114883f9f6fa7831588c15f2d9329841200fe7e31154a83d1e1cc,0x643208a441fcfb7d3c18ac460af96c994c209007f3f188aa541e9e4,0,0,0,0,0x64f2691c8a3f1e8d466271287bf9f2f87bbd9d8ea73389bebe5eae970b4572b156803f9f8fa7a379b8da68241fb,0,0,0xc1a0702793a9cee57238dbcd56a349a0cf6732d5cac5429d369147a38dc5a22a22,0,0,0x61b0c85c2a110582371accd4fa7924643023e,0x2c84622912882ba4d,0,0,0,0,0,0,0,0x592c846a2912882ba53,0,0,0xc9649219045a2b1080c01fafc7dbe98ac460add6c994c208c4552a25a,0x603007fbf5f8fb7d31588c15f2653082401fcfc622aa72,0,0x627127fbe5f0ec75ba5cce263b197cbd5a2b958ab52a1d007f3f1bcdc6d34a85,0,0,0xc1e070279bc9cee57238dc2d56a34da0cf6732d5cac55aa14ea54da55228f471bcdc6d2d2a0,0,0,0,0,0,0x2ea7338968ae562acde6e342c0,0x17f3ddecbe5d200fe7e3d2ca,0xc86291080c01fcfd7dbe9e0c15f2d9329841200fe7e312d3,0,0xc9e47228fc7a351989c4a1eec75399c4de5eae168ae562acfa6d342e7,0,0,0,0x186c32170a82c11badc6db65accd4fa792e96492ff,0x2c964231148944310,0,0,0,0x186c32170a834160903813cde4ea73b8dbedb6b355a8d26833996c9642b9569f4da592a9248a3d1c8a44a20de6e36b16,0xc1a070272b91c0df6eb71b2d56a349a0cf66b2d92c85429d36974aa49228f47231146f3733f,0x18340e04f3793a9cee36fb75b8d96ab51a4d067b3596c9642b9569b4ba55249147a39188a37b5f,0,0,0,0,0,0,0,0,0,0,0xc7638dd6e3659a9749380,0,0,0xc36190b8541608db6b27d3c9649388,0x192c923b1c8b455fedd6e3659ac96431588c15f2dd6c994c25d248d45209007f3f394,0xc96491d8e45a2aff6eb71b2cd64b218ac460af96eb64ca612e9246a2904803fbb1,0xc96491d8e45a2b017fbf5f8dd6e3659ac9643057cb75b2653097492351482403cd,0,0x64b2490c822d158840600ff7ebf1f6fa62b1182be5bad93298413e9,0,0,0,0,0x2c964235148944400,0xc4e24f97c3b1d6e9733898ec65a2b958ab52c06,0x62712763add2e67131d8cbd5a2b958ab52c16,0x627127fbe5f0ec75ba5cce263b197cbd5a2b958ab52c25,0,0x5d6e6712d15cac55c38,0xbfd8ec65f43f,0x307813cde4eb73b95c8e370b4da0cf6732d5cac55aa14ea54da55228f47443,0x30781bcde4eb73b95c8e370b55a8d067b3996ae562ad50a752a6d2a9147c5d,0,0x30781c09e6f275b9dcae471b85aad469b419ece65ab156a853a95369548c77,0x19347e3d1a89c4a1efe7cbe1eef6763797cba5c491,0,0,0x183c0e04f3793adcee36ab51a6d067b3996ae562ad4a9b4aca2,0xc8e451f8f466271287be5f0ec75399c4de5c2d15cac55cb7,0xbf9eef675399c4be5d2d15cac55ccb,0x643148840600fe7ebedf4f060af96c994c4d7,0x3218a44203007f3f5f6fa783057cb64cce6,0,0x30679bc9d4e57238dc0df6ab51a4d067b3996ae562ad50a74dcf4,0,0,0x32791c8a3f1e8d4661eec75399c4de5eae168ae5650a,0x32791c8a3f1e8d466271287ba9ccbd5c2d15cac55d1c,0,0,0,0,0,0x3038133996c96452e,0,0x18340e04f27539dcae471b79aad4693419ece65ab958a853d34,0x30681c09cae46f355a8d26833d9ccb54549,0,0,0x6170a8441a06f37539dbadb6b355a8d065b255cac55d57,0x6170a8441a06f37539dcae470359aad46832d92ae5656a,0,0x185c2a110679ba9cee572381badb6b349a0c95757d,0,0,0,0,0,0x6170a84375b6d664d8e,0,0x64b248b44200ff7ebf1f6fa62b117cb75b595,0x3259245a21007fbf5f8fb7d31588be5bda4,0xc36190b8541608db6b5b2,0,0x31d8e375b8d966dba,0,0,0xc36190b8536dacc9645c0,0x3259247639168ac05fefd7e375b8d966b2590c15f5c8,0,0,0x301803fdfafc7dbe98ac460dda,0,0,0x64b2490c822d158840600fd7e3edf4c5625e4,0x3259248641168ac4203007ebf1f6fa62df3,0x2c964601,0x2c964603,0x627127fbe5f0ec74e05,0x313893fdf2f8763add2e67160c,0,0x60f03813cde4eb73b95c8e370b419ece65e16,0,0x5fcf77b625,0xc1e070272b91c2d56a34da0cf67628,0x60f0381395c8e16ab51a6d067e34,0x1833cde4ea72b91c6e06fb55a8d26863f,0,0x60cf3793a9cae47037daad46964c,0x30381657,0x30681c09cae471b81bed56a659,0x18340e04e57238dc0df6ae63,0x193c9a47228fc7a351989c4a1ef97c3b1d4e26fe6c,0,0,0x5fcf77b67d,0,0x647228fc7a33138943df2f8763a9cce26fe80,0x5fcf77b68f,0x2fe7bbd9d4e671692,0x182c11cae470698,0x30d8642e15066fe9d,0x1833c9d4e771ea3,0x303816a8,0x6170a846aa,0xc1a06e5726ad,0xc1a0702793a9cee5726b1,0x60d03813c9d4e772eb9,0,0xc0de6ea73ec0,0,0,0x30b854220cf3756c4,0x1816ca,0x30d8642e1505826cb,0,0,0,0,0,0x306816d1,0x60d0279ed3,0,0,0x31d8e6d6,0x31d8e6d8,0x30d8642e1505826da,0x30d8642e1505826e0,0x192c9243208b4562101803f5f8fb7d6e6,0xc9649219045a2b1080c01fafc7def3,0x649219045a2b1080c01fefd7e6ff,0x32590c822d158840600ff7ef0a,0x31d8e714,0x3259245a2b017ff16,0x192c9243208b45621018071c,0x180f25,0x30381726,0x181f28,0x64d1f8f46a271287f29,0x64d1f8f46a271287f30,0x183737,0,0,0,0x64f2691c8a3f1e8d466271287f38,0x64f2691c8a3f1e8d466271287f43,0xc9e4d1f8f46a271287f4e,0xc9e4d1f8f46a271287f56,0,0,0,0,0,0,0,0,0x192c9243208b75e,0,0,0,0,0,0,0,0,0,0x6492190763,0x32590f66,0,0,0x32592768,0x192f6a,0,0]
def nodes0 : List Nat := [58,98,152,153,60,61,146,260,261,205]
def nodes1 : List Nat := [150,151,55,100,158,159,96,97,72,73]
def nodes2 : List Nat := [228,229,167,168,224,225,69,174,234,235]
def nodes3 : List Nat := [180,242,243,172,230,231,226,227,171,39]
def nodes4 : List Nat := [40,41,66,214,266,267,264,284,285,217]
def nodes5 : List Nat := [268,269,219,220,221,35,104,105,210,211]
def nodes6 : List Nat := [212,213,208,262,263,155,222,223,165,109]
def nodes7 : List Nat := [110,111,15,182,183,248,249,189,272,288]
def nodes8 : List Nat := [289,276,277,240,278,292,293,286,287,271]
def nodes9 : List Nat := [233,236,274,275,128,190,254,255,126,127]
def nodes10 : List Nat := [23,136,137,140,141,49,52,206,207,149]
def nodes11 : List Nat := [142,143,130,250,251,193,252,253,256,257]
def nodes12 : List Nat := [196,197,84,85,184,282,294,295,290,291]
def nodes13 : List Nat := [281,125,122,186,246,247,198,199,135,81]
def nodes14 : List Nat := [26,138,200,201,87,90,258,259,203,145]
def nodes := (((nodes0 ++ (nodes1 ++ nodes2)) ++ ((nodes3 ++ nodes4) ++ (nodes5 ++ nodes6))) ++ (((nodes7 ++ nodes8) ++ (nodes9 ++ nodes10)) ++ ((nodes11 ++ nodes12) ++ (nodes13 ++ nodes14))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def paths : PLift (dropped tree [] = nodes.map cube) := ⟨by decide +kernel⟩

def loc (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  let r := (routes[lo]?).getD 0
  r%2048+(unpack 9 (r>>>11)).idxOf hi

def matched (n m : Nat) : Bool :=
  let i := loc n m
  let e := record i
  decide (i < 1899) && ((left e == n && right e == m) || (left e == m && right e == n))

def ruled (n m : Nat) : Bool := incompatible (cube n) (cube m) || matched n m

theorem matched_target {n m : Nat} (ok : matched n m = true) (passes : Passed) {h : Coloring}
    (p : Holds h (cube n)) (q : Holds (mirror h) (cube m)) : Target h := by
  obtain ⟨lo,sg⟩ := Bool.and_eq_true_iff.mp ok
  have valid : loc n m < 1899 := of_decide_eq_true lo
  rcases Bool.or_eq_true_iff.mp sg with dir | rev
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp dir
    have l : left (record (loc n m)) = n := eq_of_beq hl
    have r : right (record (loc n m)) = m := eq_of_beq hr
    exact pair_target valid passes (l.symm ▸ p) (r.symm ▸ q)
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp rev
    have l : left (record (loc n m)) = m := eq_of_beq hl
    have r : right (record (loc n m)) = n := eq_of_beq hr
    apply target_mirror h
    apply pair_target valid passes (l.symm ▸ q)
    rw [r,mirror_twice]
    exact p

def symbols : Array Nat := #[36,7135,37,7134,38,6623,39,6622,138,5503,139,5502,582,6589,583,6588,584,6077,585,6076,586,5565,587,5564,588,5053,589,5052,616,6045,617,6044,652,4989,653,4988,1128,6043,1129,6042,1130,5531,1131,5530,1132,5019,1133,5018,1164,4987,1165,4986,1166,4475,1167,4474,1196,4955,1197,4954,1674,5497,1675,5496,1676,4985,1677,4984,1678,4473,1679,4472,1708,4953,1709,4952,1710,4441,1711,4440,1742,4409,1743,4408,1746,3385,1747,3384,2220,4951,2221,4950,2222,4439,2223,4438,2226,3415,2227,3414,2254,4407,2255,4406,2258,3383,2259,3382,2288,3863,2289,3862,2290,3351,2291,3350,2768,3893,2769,3892,2770,3381,2771,3380,2800,3861,2801,3860,2802,3349,2803,3348,2804,2837,2805,2836]
def directMasks : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x800008000000000002001,0,0,0,0,0,0,0,0x200000800000000000000008002,0,0,0x800000002000000000000008008,0,0,0,0,0,0,0,0,0x80000800000000000200c,0,0,0,0x10000000000800002000000000002001,0x8000004000002006,0x8000001000002006,0,0,0,0,0,0,0,0x20000000000000080000000800c,0,0,0x200000002000000000000008009,0,0,0x8000000000200000000002200c,0,0,0x20000000000000002000000000002046,0,0x80000000000000402000000000002006,0x80000000000000102000000000002006,0,0,0,0,0x20000800000000400200c,0,0,0x40000000000000002000000000002809,0,0,0x40000000000000002000000000006003,0x40000000000000002000000000003003,0,0,0,0,0,0,0,0x800000000000000010000009003,0,0,0x880000000000000004000008006,0x880000000000000001000008006,0,0x80000000800000000800000800c,0,0,0x800000008000004000000008009,0,0,0,0,0,0x200000100008600c,0x200000100008300c,0x20000000000020002000000000002016,0,0x2000000000000200000400008200c,0,0,0,0x20200008000000000006003,0x20200008000000000003003,0,0,0,0x80000000080200008000002000002001,0x20000000080200008000008000002001,0x80000000080200008000008000002001,0,0,0,0,0,0,0,0,0,0,0x80200000000000000800000c003,0,0,0x88000000000000000200000c003,0x80000200020200000000008000008002,0x80000200080200000000008000008002,0x20000200200200000000008000008002,0,0x822000000020000000000008006,0,0,0,0,0x800800000000000000040000009003,0x20000000000000020400002800c,0x20000000000000020400008800c,0x80000000800000200200000800c,0,0x20000000000000020100000c00c,0x20000000000000020100000900c,0x4000200008008000000000000008009,0x1000200008008000000000000008009,0,0x880000008000001000000008009,0x2000002000000002200000000002200c,0,0,0x80000200002008000000000000008009,0x8000002000000000200000400002200c,0x8000002000000000200000100002200c,0x20000000000080002000000040002016,0x20000000000080002000000010002016,0,0x8000020200808000000000002009,0,0,0x4008000000000000200000400008200c,0x1008000000000000200000400008200c,0,0,0,0,0,0x20000000080200008000002000003001,0,0x40000080000000002000000000022209,0x60000000000000002000000000082209,0,0,0x91000000000200002000000000102001,0x11000000040200002000000000402001,0,0x14000000000200002002000000022001,0,0,0,0,0,0x14000000000200002000000000082003,0,0x200000200004000002000028006,0x200000200001000002000028006,0x82000000000000040200000c003,0,0x200080800000000000000800000c003,0,0,0x200000200000000002000038003,0x20000200800220000000008000008002,0,0,0x828000000020000001000008006,0,0,0x10000820020000080000000000008006,0x10000820080000080000000000008006,0x200800004000000000040000009003,0x200800001000000000040000009003,0x2000080000000800000800200000800c,0x8000080000000800000800200000800c,0,0x1820000008000001000000008009,0,0x2000002000000008200000100002200c,0x20000200002008000000004000008009,0x20000200002008000000001000008009,0x8200020200208000000000002009,0,0x2002000020200008000000000006009,0x2002000020200008000000000003009,0x8002000020200008200000000002009,0x8002000020200008800000000002009,0x2020020800000400100200c,0,0,0x2020000900000100100200c,0,0x8000000008020000800000400100200c,0x2000000008020000800000100100200c,0x8000000008020000800000100100200c,0x2000000008020000c000002000006001,0x20000000080200009000002000006001,0xc0000000000000002000000000086209,0xc0000000000000002000000000083209,0x31000000000200002000000000102003,0x31000000000200002000000000102009,0x2040000020000000002000000000022209,0x8040000020000000002000000000022209,0x11000000010200002000000000402003,0x11000000010200002000000000402009,0,0x2200000200000000002000089003,0x14000000000200002008000000026001,0x14000000000200002008000000023001,0x20008200000200000000002000088003,0,0,0,0x820000020000000000200008c006,0,0x34000000000200002000000000082009,0x94000000000200002000000000082009,0,0,0x800480800000000000000800000c003,0x800180800000000000000800000c003,0x200000200000000022000068003,0x200000200000000082000068003,0x828000000020000004200008006,0x828000000020000004800008006,0x440000820000000080000000000008026,0x440000820000000080000000000008086,0x2000020080028000000000800000c002,0x20000200800280000000008000009002,0x140000820000000080000004000008006,0x140000820000000080000001000008006,0x2004820000008000001000000008009,0x8004820000008000001000000008009,0x22000002000000008200000400002200c,0x82000002000000008200000400002200c,0x8800020200208000000000006009,0x8800020200208000000000003009,0x2020000c00000100100600c,0,0x2020080820000400100200c,0x2020080880000400100200c,0x2000000028020000800000400100200c,0x2000000088020000800000400100200c,0,0x220080020000000000200008c003,0x22000002000000000060000c8006,0,0x82008200000200000000002000088003,0x88008200000200000000002000088003,0x220000020000000000300008c006,0x2200000200000000003000089006,0x8200000204000000002000089006,0,0,0x1100082000000000000010200000c003,0x4000082000000000000010204000c003,0,0x4002020000c00000100100300c,0x1002020000c00000100100300c,0x220020020000002000200008c003,0x220020020000008000200008c003,0x2200000200000000006000098026,0x2200000200000000006000098086,0x1400082000000000000010200002c003,0x1400082000000000000010200008c003,0x8200000201000000002000089046,0x8200000201000000002000089016,0x4000082000000000000010201004c003,0x4000082000000000000010201001c003]
def evenBits : Nat := 0x5555555555555555555555555555555555
def direct (n : Nat) := (directMasks[n]?).getD 0
def reversed (n : Nat) :=
  let d := direct n
  ((d &&& evenBits) <<< 1) ||| ((d >>> 1) &&& evenBits)
def token (i : Nat) := W40PairData.label ((symbols[i]?).getD 0)
def opposite (k : W40Reflection.Label) : W40Reflection.Label := (turn k.1,!k.2)

def genuine (n : Nat) :=
  decide (reversed n < 2^symbols.size) &&
    (List.range symbols.size).all fun i =>
      (!((direct n).testBit i) || (cube n).contains (token i)) &&
      (!((reversed n).testBit i) || (cube n).contains (opposite (token i)))

def fast (n m : Nat) : Bool := (reversed n &&& direct m) != 0 || matched n m

theorem fast_sound {n m : Nat} (gn : genuine n = true) (gm : genuine m = true)
    (ok : fast n m = true) : ruled n m = true := by
  obtain ⟨bn,pn⟩ := Bool.and_eq_true_iff.mp gn
  obtain ⟨_,pm⟩ := Bool.and_eq_true_iff.mp gm
  rcases Bool.or_eq_true_iff.mp ok with yes | yes
  · apply Bool.or_eq_true_iff.mpr (Or.inl ?_)
    have nz : reversed n &&& direct m ≠ 0 := by simpa using yes
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero nz
    rw [Nat.testBit_and] at hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hi
    have bound := of_decide_eq_true bn
    have ib : i < symbols.size := by
      apply Nat.lt_of_not_ge
      intro le
      have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
      have q := Nat.ge_two_pow_of_testBit ha
      omega
    have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pn i (List.mem_range.mpr ib))).2
    have b := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pm i (List.mem_range.mpr ib))).1
    simp only [ha,Bool.not_true,Bool.false_or] at a
    simp only [hb,Bool.not_true,Bool.false_or] at b
    exact List.any_eq_true.mpr ⟨token i,List.contains_iff_mem.mp b,a⟩
  · exact Bool.or_eq_true_iff.mpr (Or.inr yes)

def rowFast (n : Nat) := nodes.all (fast n)
private theorem joinAll {p : Nat → Bool} {a b : List Nat} (x : a.all p = true) (y : b.all p = true) : (a++b).all p = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g0 : PLift (nodes0.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f0 : PLift (nodes0.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g1 : PLift (nodes1.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f1 : PLift (nodes1.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g2 : PLift (nodes2.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f2 : PLift (nodes2.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g3 : PLift (nodes3.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f3 : PLift (nodes3.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g4 : PLift (nodes4.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f4 : PLift (nodes4.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g5 : PLift (nodes5.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f5 : PLift (nodes5.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g6 : PLift (nodes6.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f6 : PLift (nodes6.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g7 : PLift (nodes7.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f7 : PLift (nodes7.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g8 : PLift (nodes8.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f8 : PLift (nodes8.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g9 : PLift (nodes9.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f9 : PLift (nodes9.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g10 : PLift (nodes10.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f10 : PLift (nodes10.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g11 : PLift (nodes11.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f11 : PLift (nodes11.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g12 : PLift (nodes12.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f12 : PLift (nodes12.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g13 : PLift (nodes13.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f13 : PLift (nodes13.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g14 : PLift (nodes14.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f14 : PLift (nodes14.all rowFast = true) := ⟨by decide +kernel⟩
theorem gAll : nodes.all genuine = true := (joinAll (joinAll (joinAll g0.down (joinAll g1.down g2.down)) (joinAll (joinAll g3.down g4.down) (joinAll g5.down g6.down))) (joinAll (joinAll (joinAll g7.down g8.down) (joinAll g9.down g10.down)) (joinAll (joinAll g11.down g12.down) (joinAll g13.down g14.down))))
theorem fAll : nodes.all rowFast = true := (joinAll (joinAll (joinAll f0.down (joinAll f1.down f2.down)) (joinAll (joinAll f3.down f4.down) (joinAll f5.down f6.down))) (joinAll (joinAll (joinAll f7.down f8.down) (joinAll f9.down f10.down)) (joinAll (joinAll f11.down f12.down) (joinAll f13.down f14.down))))
theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro m hm
  exact fast_sound (List.all_eq_true.mp gAll n hn) (List.all_eq_true.mp gAll m hm)
    (List.all_eq_true.mp (List.all_eq_true.mp fAll n hn) m hm)
theorem cover (passes : Passed) (h : Coloring) : Target h := by
  have emptyHolds (g : Coloring) : Holds g [] := by intro e he; cases he
  rcases classify h Target tree [] emptyTree (emptyHolds h) with yes | ⟨p,hp,sp⟩
  · exact yes
  rcases classify (mirror h) Target tree [] emptyTree (emptyHolds _) with yes | ⟨q,hq,sq⟩
  · exact target_mirror h yes
  rw [paths.down] at hp hq
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  have r := List.all_eq_true.mp (List.all_eq_true.mp all_ruled n hn) m hm
  rcases Bool.or_eq_true_iff.mp r with bad | good
  · exact False.elim (exclude sp sq bad)
  · exact matched_target good passes sp sq

end W40FullCover
theorem W40FullCover.exactTarget (passes : W40FullPairs.Passed) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40FullCover.cover passes
namespace W40Joint
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def checked : PLift (closed = true) := ⟨by decide +kernel⟩
end W40Joint
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget W40Joint.checked.down
