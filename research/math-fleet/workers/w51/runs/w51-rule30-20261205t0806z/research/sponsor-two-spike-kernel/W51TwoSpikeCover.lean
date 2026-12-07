module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeGReplay

@[expose] public section
namespace W51.TwoSpikeCover

open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeWindows (cylinder eighteen_white)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeMassUpper (residue_G)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay
  (Tape Valid checkLeaf atTime_sound project)

/-- One bounded physical violation on each reference-length residue. -/
def Cover (q bound a p : Nat) : Prop := ∀ j, ∃ d, d≤bound ∧
  gstep (tr (row (3+a+j*p) q)) (cut (3+a+j*p)+d)=false

theorem tape_leaf (v : Tape) (ok : Valid v) (bound a p d : Nat)
    (hd : d≤bound) (h : checkLeaf v a p d) : Cover v.q bound a p := by
  obtain ⟨lag,ht,hr,tlim,nlim,ret,bad⟩ := h
  have hw : d+1≤44 := by omega
  rw [atTime_sound v ok _ tlim, ←project _ _ _ hw] at ret
  rw [atTime_sound v ok _ nlim, ←project _ _ _ hw] at bad
  exact fun j => ⟨d,hd,residue_G (3+a) v.q (d+1) p d (by omega) (by omega) ht hr ret bad j⟩

theorem branch {q bound a p : Nat} (left : Cover q bound a (2*p))
    (right : Cover q bound (a+p) (2*p)) : Cover q bound a p := by
  intro j
  have id := Nat.div_add_mod j 2
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have eq : 3+a+j*p=3+a+(j/2)*(2*p) := by
      rw [←Nat.mul_assoc, Nat.mul_comm (j/2) 2]; congr 1
      exact congrArg (·*p) (by omega)
    rw [eq]; exact left _
  · have eq : j=1+(2*(j/2)) := by omega
    have z : j*p=p+(j/2)*(2*p) := by
      conv => lhs; rw [eq,Nat.add_mul,Nat.one_mul,Nat.mul_comm 2 (j/2),Nat.mul_assoc]
    simpa only [z,Nat.add_assoc] using right (j/2)

/-- Include the two positive reference lengths that precede the symbolic join. -/
theorem finish {q bound : Nat} (all : Cover q bound 0 1)
    (small : ∀ i : Fin 2, ∃ d : Fin (bound+1),
      gstep (tr (row (i.val+1) q)) (cut (i.val+1)+d.val)=false)
    (n : Nat) (hn : 0<n) :
    ∃ d, d≤bound ∧ gstep (tr (row n q)) (cut n+d)=false := by
  by_cases big : 3≤n
  · simpa only [Nat.add_zero,Nat.mul_one,show 3+(n-3)=n by omega] using all (n-3)
  · obtain ⟨d,hd⟩ := small ⟨n-1,by omega⟩
    refine ⟨d.val,by have h := d.isLt; omega,?_⟩
    simpa only [show n-1+1=n by omega] using hd

/-- A failure at depth d depends only on the first d+1 suffix bits. -/
theorem suffix_deadline {q bound : Nat} (known : ∀ n, 0<n →
    ∃ d, d≤bound ∧ gstep (tr (row n q)) (cut n+d)=false)
    (n tail : Nat) (hn : 0<n) (agree : tail % 2^(bound+1)=q % 2^(bound+1)) :
    ∃ d, d≤bound ∧ gstep (tr (row n tail)) (cut n+d)=false := by
  obtain ⟨d,hd,bad⟩ := known n hn
  exact ⟨d,hd,(cylinder false n tail q (bound+1) d hn (by omega) agree).trans bad⟩

theorem high_bit (q l w : Nat) (outside : w≤l) :
    (q ||| 2^l) % 2^w = q % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<w
  · have b : (2^l : Nat).testBit i=false := by
      rw [Nat.testBit_two_pow]
      apply decide_eq_false
      omega
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_or,b,Bool.or_false]
  · simp only [Nat.testBit_mod_two_pow,decide_eq_false h,Bool.false_and]

theorem far_pair (n k l : Nat) (hn : 0<n) (hk : 18≤k) (hl : k<l) :
    ∃ d, d<18 ∧ gstep (tr (row n ((2^k : Nat) ||| 2^l))) (cut n+d)=false :=
  eighteen_white n _ hn ((high_bit (2^k) l 18 (by omega)).trans
    (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)))

#print axioms suffix_deadline
#print axioms high_bit
#print axioms far_pair
#print axioms tape_leaf
#print axioms branch
#print axioms finish
end W51.TwoSpikeCover
