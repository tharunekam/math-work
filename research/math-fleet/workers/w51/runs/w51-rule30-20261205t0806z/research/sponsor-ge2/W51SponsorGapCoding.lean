import Ruliology.CellularAutomata.Rule30PeriodTwoGE6Exclusions
import Ruliology.CellularAutomata.Rule30PeriodTwoPure35Exclusions
import W51SponsorGapCore

/-! Both sponsor refinements hold alongside arbitrary binary data. The
population lower bound concerns distinct finite seeds at each horizon. -/
namespace W51.SponsorGapCoding

open Ruliology.CellularAutomata W51.SponsorGapCore
open Rule30PeriodTwoWidth13 (tr prefixDet_GE2)
open Rule30PeriodTwoExclusions (kickOfLeft AvoidsWordBefore)
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords thirtyExcludedGapWords)
open Rule30PeriodTwoPure35Exclusions (GE2Pure35Refined thirtyOneExcludedGapWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def words := thirtyExcludedGapWords ++ thirtyOneExcludedGapWords

private def four (a b c d : Bool) (j : Nat) :=
  if j=0 then a else if j=1 then b else if j=2 then c else d

private def sample (a b c d : Bool) (j : Nat) :=
  kick (four a b c d (j/18)) ((2*j)%36)

private def misses (a b c d : Bool) (j : Nat) (w : List Bool) : Bool :=
  (List.range w.length).any fun i => sample a b c d (j+i) != w.getD i false

private theorem length_table : (words.all fun w => decide (w.length≤48))=true := by decide +kernel

private theorem exclusions : ∀ r : Fin 18, ∀ a b c d : Bool,
    (words.all (misses a b c d r.val))=true := by decide +kernel

private theorem localized (a : Nat → Bool) (j i : Nat) (hi : i<48) :
    kickOfLeft (wall a) (j+i)=
      sample (a (j/18)) (a (j/18+1)) (a (j/18+2)) (a (j/18+3)) (j%18+i) := by
  have q : 2*(j+i)/36=j/18+(j%18+i)/18 := by omega
  have phase : 2*(j+i)%36=(2*(j%18+i))%36 := by omega
  simp only [kickOfLeft,wall,Bool.not_not,sample,q,phase]
  have h : (j%18+i)/18=0 ∨ (j%18+i)/18=1 ∨ (j%18+i)/18=2 ∨ (j%18+i)/18=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> rfl

theorem avoids (a : Nat → Bool) (w : List Bool) (hw : w∈words) (m : Nat) :
    AvoidsWordBefore (wall a) m w := by
  intro j _ read
  have len := of_decide_eq_true (List.all_eq_true.mp length_table w hw)
  have witness := List.all_eq_true.mp (exclusions ⟨j%18,Nat.mod_lt _ (by decide)⟩
    (a (j/18)) (a (j/18+1)) (a (j/18+2)) (a (j/18+3))) w hw
  obtain ⟨i,iRange,ne⟩ := List.any_eq_true.mp witness
  have small := List.mem_range.mp iRange
  have eq := read i small
  rw [localized a j i (by omega)] at eq
  exact (bne_iff_ne.mp ne) eq

theorem both (a : Nat → Bool) (m : Nat) : GE2ThirtyWords (wall a) m ∧ GE2Pure35Refined (wall a) m := by
  constructor
  · exact ⟨accepted a m,fun w hw => avoids a w (List.mem_append_left _ hw) m⟩
  · exact ⟨accepted a m,fun w hw => avoids a w (List.mem_append_right _ hw) m⟩

private theorem transfer {b c : Nat → Bool} {m : Nat} (eq : ∀ t, t<2*m → b t=c t)
    (w : List Bool) (ok : AvoidsWordBefore b m w) : AvoidsWordBefore c m w := by
  intro j fit occurs
  apply ok j fit
  intro i small
  have h := occurs i small
  change !b (2*(j+i))=_
  change !c (2*(j+i))=_ at h
  rw [eq _ (by omega)]
  exact h

theorem finite_seed (a : Nat → Bool) (m : Nat) :
    ∃ Y, Y<2^(2*m) ∧ (∀ t, t<2*m → tr Y t=wall a t) ∧
      GE2ThirtyWords (tr Y) m ∧ GE2Pure35Refined (tr Y) m := by
  obtain ⟨Y,small,matchY⟩ := realizes (wall a) (2*m)
  have eq (t : Nat) (ht : t<2*m) : wall a t=tr Y t := (matchY t ht).symm
  have green := both a m
  have ge := prefixDet_GE2 (wall a) (tr Y) m eq (accepted a m)
  exact ⟨Y,small,matchY,⟨ge,fun w hw => transfer eq w (green.1.2 w hw)⟩,
    ⟨ge,fun w hw => transfer eq w (green.2.2 w hw)⟩⟩

theorem many_seeds (k : Nat) :
    ∃ f : Fin (2^k) → Fin (2^(36*k)),
      (∀ a b, f a=f b → a=b) ∧ ∀ a,
        GE2ThirtyWords (tr (f a).val) (18*k) ∧ GE2Pure35Refined (tr (f a).val) (18*k) := by
  classical
  let seed (v : Fin (2^k)) := (finite_seed v.val.testBit (18*k)).choose
  have spec (v : Fin (2^k)) := (finite_seed v.val.testBit (18*k)).choose_spec
  let f (v : Fin (2^k)) : Fin (2^(36*k)) :=
    ⟨seed v,by rw [show 36*k=2*(18*k) by omega]; exact (spec v).1⟩
  refine ⟨f,?_,fun a => (spec a).2.2⟩
  intro a b same
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i<k
  · have hit : 36*i+6<2*(18*k) := by omega
    have va := (spec a).2.1 (36*i+6) hit
    have vb := (spec b).2.1 (36*i+6) hit
    change tr (f a).val (36*i+6)=wall a.val.testBit (36*i+6) at va
    change tr (f b).val (36*i+6)=wall b.val.testBit (36*i+6) at vb
    rw [same,decode] at va
    rw [decode] at vb
    exact va.symm.trans vb
  · have bound : 2^k≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt bound)]

#print axioms avoids
#print axioms both
#print axioms finite_seed
#print axioms many_seeds
end W51.SponsorGapCoding
