import W51SponsorFiniteInterfaces
import W51SponsorTwoSidedPopulation

/-! Encode the two initial interface streams, starting at the center and
moving outward on each side. Bounded interface count then has a uniform
escape horizon exactly when CQ01 holds. -/
namespace W51.SponsorInterfaceHorizon

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (CQ01 altCol)
open Rule30PeriodTwoSideways (FinConfig)
open Rule30PeriodTwoWidth13 (wtH enc testBit_enc)
open Rule30Realization (evol)
open W51.SponsorFiniteInterfaces (edge cq01_iff_finitely_many_interfaces)
open W51.FinitePopulation

def walk (c : Bool) (y side : Nat) : Nat → Bool
  | 0 => c
  | d+1 => xor (walk c y side d) (y.testBit (2*d+side))

def row (c : Bool) (y : Nat) : Int → Bool
  | .ofNat k => walk c y 1 k
  | .negSucc k => walk c y 0 (k+1)

theorem west (c : Bool) (y k : Nat) : row c y (-(k:Int))=walk c y 0 k := by
  cases k <;> rfl

theorem west_edge (c : Bool) (y k : Nat) : edge (row c y) (.negSucc k)=y.testBit (2*k) := by
  rw [edge,show (.negSucc k : Int)+1=-(k:Int) by omega,west]
  change xor (xor (walk c y 0 k) (y.testBit (2*k))) (walk c y 0 k)=_
  cases walk c y 0 k <;> cases y.testBit (2*k) <;> rfl

theorem east_edge (c : Bool) (y k : Nat) : edge (row c y) (k:Int)=y.testBit (2*k+1) := by
  change xor (walk c y 1 k) (xor (walk c y 1 k) (y.testBit (2*k+1)))=_
  cases walk c y 1 k <;> cases y.testBit (2*k+1) <;> rfl

theorem finite_edges (c : Bool) (y : Nat) : FinConfig (edge (row c y)) := by
  have off (i : Nat) (large : y≤i) : y.testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=y))
      (Nat.pow_le_pow_of_le (by decide) large))
  refine ⟨y+1,fun p far => ?_⟩
  cases p with
  | ofNat k =>
    change edge (row c y) (k:Int)=false
    rw [east_edge]
    exact off _ (by change y+1<k at far; omega)
  | negSucc k => rw [west_edge]; exact off _ (by change y+1<k+1 at far; omega)

private def bitAt (x : Int → Bool) (i : Nat) :=
  if i%2=0 then edge x (.negSucc (i/2)) else edge x ((i/2:Nat):Int)

theorem represent (x : Int → Bool) (finite : FinConfig (edge x)) : ∃ y, row (x 0) y=x := by
  obtain ⟨w,off⟩ := finite
  let y := enc (bitAt x) (2*(w+1))
  have bit (i : Nat) : y.testBit i=bitAt x i := by
    rw [show y=enc (bitAt x) (2*(w+1)) from rfl,testBit_enc]
    by_cases small : i<2*(w+1)
    · simp [small]
    · have zero : bitAt x i=false := by
        unfold bitAt
        split
        · exact off _ (by change w<i/2+1; omega)
        · exact off _ (by change w<i/2; omega)
      simp [zero]
  have L (k : Nat) : walk (x 0) y 0 k=x (-(k:Int)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [walk,ih,bit]
      simp only [Nat.add_zero,bitAt,show 2*k%2=0 by omega,ite_true,show 2*k/2=k by omega,edge,
        show (.negSucc k : Int)+1=-(k:Int) by omega]
      change xor (x (-(k:Int))) (xor (x (.negSucc k)) (x (-(k:Int))))=x (.negSucc k)
      cases x (-(k:Int)) <;> cases x (.negSucc k) <;> rfl
  have E (k : Nat) : walk (x 0) y 1 k=x (k:Int) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [walk,ih,bit]
      simp only [bitAt,ite_eq_right (show (2*k+1)%2≠0 by omega),show (2*k+1)/2=k by omega,edge]
      change xor (x (k:Int)) (xor (x (k:Int)) (x ((k:Int)+1)))=x ((k:Int)+1)
      cases x (k:Int) <;> cases x ((k:Int)+1) <;> rfl
  refine ⟨y,funext fun p => ?_⟩
  cases p with
  | ofNat k => exact E k
  | negSucc k => exact L (k+1)

def Pass (b : Nat → Bool) (y h : Nat) : Prop := ∀ t, t≤h → evol (row (b 0) y) t 0=b t

theorem local_pass (b : Nat → Bool) : Local (Pass b) := by
  intro n y m same pass t inside
  have agreement (side : Nat) (bound : side≤1) (k : Nat) (small : k≤m) :
      walk (b 0) n side k=walk (b 0) y side k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [walk,walk,ih (by omega),same _ (by omega)]
  refine (W51.SponsorTwoSidedPopulation.cone _ _ t 0 ?_).symm.trans (pass t inside)
  intro p lo hi
  cases p with
  | ofNat k =>
    change (k:Int)≤0+(t:Int) at hi
    exact agreement 1 (by decide) k (by omega)
  | negSucc k => exact agreement 0 (by decide) (k+1) (by omega)

theorem cq01_iff_horizon :
    CQ01 ↔ ∃ g : Nat → Nat, ∀ y h, Pass altCol y h → h<g (wtH (2*h) y) := by
  have core : CQ01 ↔ NoSeed (Pass altCol) := by
    rw [cq01_iff_finitely_many_interfaces]
    constructor
    · intro no y all
      exact no ⟨row (altCol 0) y,finite_edges _ _,fun t => all t t (Nat.le_refl _)⟩
    · rintro no ⟨x,finite,trace⟩
      obtain ⟨y,eq⟩ := represent x finite
      have center : x 0=altCol 0 := trace 0
      rw [center] at eq
      exact no y (fun _ t _ => by rw [eq]; exact trace t)
  exact core.trans (no_seed_iff_horizon W51.SponsorTwoSidedPopulation.counts
    (fun _ _ _ le big t small => big t (Nat.le_trans small le)) (local_pass altCol))

#print axioms west_edge
#print axioms east_edge
#print axioms finite_edges
#print axioms represent
#print axioms local_pass
#print axioms cq01_iff_horizon
end W51.SponsorInterfaceHorizon
