import CoreMathlib
import Mathlib.Tactic

namespace A154258.Bits.CoordinatePanels

abbrev Row := Nat × Nat × Nat
abbrev Panel := List Row × List Row × List Row

structure Witness where
  p : Nat
  s : Nat
  t : Nat

def Original (n : Nat) (w : Witness) : Prop :=
  w.p.Prime ∧ Odd w.p ∧ 1 < w.s ∧ 1 < w.t ∧ (Odd (Nat.fib w.s) ∨ Odd (Nat.fib w.t)) ∧
    w.p + Nat.fib w.s + (Nat.fib w.t)^2 = n

def Distinct (x y : Witness) : Prop := x.p ≠ y.p ∧ x.s ≠ y.s ∧ x.t ≠ y.t
def Three (n : Nat) : Prop := ∃ x y z : Witness, Original n x ∧ Original n y ∧ Original n z ∧
  Distinct x y ∧ Distinct x z ∧ Distinct y z

instance (n : Nat) (w : Witness) : Decidable (Original n w) := by unfold Original; infer_instance
instance (x y : Witness) : Decidable (Distinct x y) := by unfold Distinct; infer_instance

def cross (a b : Row) : Bool := decide (a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2)
def apart (xs ys : List Row) : Bool := xs.all fun x => ys.all (cross x)
def valid (g : Panel) : Bool := decide (
  g.1.all Core.rowTest = true ∧ g.2.1.all Core.rowTest = true ∧ g.2.2.all Core.rowTest = true ∧
  apart g.1 g.2.1 = true ∧ apart g.1 g.2.2 = true ∧ apart g.2.1 g.2.2 = true)
def groupMask (P : Nat) (l : List Row) := shiftedUnion P (l.map Prod.fst)
def panelMask (P : Nat) (g : Panel) :=
  groupMask P g.1 &&& (groupMask P g.2.1 &&& groupMask P g.2.2)
def unionPanels (P : Nat) : List Panel → Nat
  | [] => 0
  | g :: gs => panelMask P g ||| unionPanels P gs

def toWitness (n : Nat) (a : Row) : Witness := ⟨n-a.1,a.2.1,a.2.2⟩

private theorem recover {P n B qs : Nat} {xs : List Row}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B < qs^2) (checks : (List.range qs).all (factorTest P B) = true) (hn : n ≤ B)
    (ok : xs.all Core.rowTest = true) (hit : (groupMask P xs).testBit n = true) :
    ∃ a ∈ xs, a.1 ≤ n ∧ Original n (toWitness n a) := by
  obtain ⟨u,member,le,bit⟩ := witness_of_shiftedUnion hit
  obtain ⟨⟨v,s,t⟩,hm,eq⟩ := List.mem_map.mp member
  change v = u at eq
  subst v
  have hr := List.all_eq_true.mp ok (u,s,t) hm
  change decide (1<s ∧ 1<t ∧ ((Core.fibPair s).1%2=1 ∨ (Core.fibPair t).1%2=1) ∧
    (Core.fibPair s).1+(Core.fibPair t).1^2=u) = true at hr
  obtain ⟨hs,ht,par,sumval⟩ := of_decide_eq_true hr
  let p := n-u
  change P.testBit p = true at bit
  have hp2 : 2 ≤ p := by
    by_contra! small
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · simp [e,h0] at bit
    · simp [e,h1] at bit
  have pp : p.Prime := (Core.prime_iff_unit_factors p).2
    ⟨hp2, unit_factor_of_mark hp2 cut checks (by dsimp [p]; omega) bit⟩
  have ne : p ≠ 2 := by intro e; simp [e,h2] at bit
  refine ⟨(u,s,t),hm,le,pp,pp.odd_of_ne_two ne,hs,ht,?_,?_⟩
  · simpa only [toWitness,Core.fibPair_eq,Nat.odd_iff] using par
  · change n-u+Nat.fib s+(Nat.fib t)^2=n
    simp only [Core.fibPair_eq] at sumval
    omega

private theorem separated {n : Nat} {xs ys : List Row} {a b : Row}
    (ap : apart xs ys = true) (ha : a ∈ xs) (hb : b ∈ ys) (al : a.1 ≤ n) (bl : b.1 ≤ n) :
    Distinct (toWitness n a) (toWitness n b) := by
  have l := List.all_eq_true.mp ap a ha
  have r := List.all_eq_true.mp l b hb
  obtain ⟨diff,ds,dt⟩ := of_decide_eq_true (show decide (a.1≠b.1 ∧ a.2.1≠b.2.1 ∧ a.2.2≠b.2.2) = true from r)
  exact ⟨by change n-a.1≠n-b.1; omega,ds,dt⟩

theorem panel_sound {P n B qs : Nat} {g : Panel}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B < qs^2) (checks : (List.range qs).all (factorTest P B) = true) (hn : n ≤ B)
    (ok : valid g = true) (hit : (panelMask P g).testBit n = true) : Three n := by
  unfold valid at ok
  obtain ⟨ox,oy,oz,xy,xz,yz⟩ := of_decide_eq_true ok
  simp only [panelMask,Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨a,ha,al,wa⟩ := recover h0 h1 h2 cut checks hn ox hit.1
  obtain ⟨b,hb,bl,wb⟩ := recover h0 h1 h2 cut checks hn oy hit.2.1
  obtain ⟨c,hc,cl,wc⟩ := recover h0 h1 h2 cut checks hn oz hit.2.2
  exact ⟨_,_,_,wa,wb,wc,separated xy ha hb al bl,separated xz ha hc al cl,separated yz hb hc bl cl⟩

theorem union_sound {P n B qs : Nat} {gs : List Panel}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B < qs^2) (checks : (List.range qs).all (factorTest P B) = true) (hn : n ≤ B)
    (ok : gs.all valid = true) (hit : (unionPanels P gs).testBit n = true) : Three n := by
  induction gs with
  | nil => simp [unionPanels] at hit
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [unionPanels,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with here|later
    · exact panel_sound h0 h1 h2 cut checks hn ok.1 here
    · exact ih ok.2 later

#print axioms panel_sound
#print axioms union_sound
end A154258.Bits.CoordinatePanels
