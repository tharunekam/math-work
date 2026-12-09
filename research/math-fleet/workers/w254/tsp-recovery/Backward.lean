import RoundChoice
import MachineAdapter
import BlockBudget

namespace OMA.TspRecovery
open OMA.S_mo_515627

abbrev RoundPredicate := Bool → Nat → Nat → List Nat → List Nat → Registers → Prop

def RoundStep (states : RoundPredicate) (prog : List Instruction)
    (input h : Nat → Nat → ℝ) (o : EdgeOracle) (limit n : Nat) : Prop :=
  ∀ first a b U out s, states first a b U out s → U.Nodup → 2≤U.length →
    (first=false → TerminalSeed b U) →
    ∃ k≤W254.roundCost n, ∃ t i terminal,
      W254.Exec prog input o limit k s t ∧ i<U.length ∧ RoundChoice h first a b U i terminal ∧
      states false (labelAt U i) terminal (swapErase U i) (out++[labelAt U i]) t

def RoundFinish (states : RoundPredicate) (prog : List Instruction)
    (input : Nat → Nat → ℝ) (o : EdgeOracle) (limit n : Nat) : Prop :=
  ∀ first a b U out s, states first a b U out s → U.length=1 →
    ∃ k≤104+6*n, ∃ t, W254.Exec prog input o limit k s t ∧ t.pc=217 ∧
      (List.range n).map t.natReg=out++U

variable {states : RoundPredicate} {prog : List Instruction} {input h : Nat → Nat → ℝ}
  {o : EdgeOracle} {limit n : Nat}

private theorem uncons_seed {U suffix : List Nat} {x b i : Nat} (hi : i<U.length)
    (labels : (x::suffix).Perm U) (hx : x=labelAt U i) (last : (x::suffix).getLast?=some b)
    (size : 2≤U.length) : TerminalSeed b (swapErase U i) := by
  subst x
  refine ⟨suffix,swapErase_perm_tail hi labels,?_⟩
  cases suffix with
  | nil =>
    have len := labels.length_eq
    simp only [List.length_cons,List.length_nil] at len
    omega
  | cons y tail => exact last

/-- Starting from a known terminal, compose all physical rounds and keep the actual list they emit. -/
theorem pinned_rounds (advanceRound : RoundStep states prog input h o limit n)
    (finish : RoundFinish states prog input o limit n) :
    ∀ (m : Nat) (U : List Nat) (a b : Nat) (out : List Nat) (s : Registers),
      U.length=m → 0 < m → U.Nodup → TerminalSeed b U → states false a b U out s →
      ∃ k t suffix, W254.Exec prog input o limit k s t ∧
        k≤(m-1)*W254.roundCost n+(104+6*n) ∧ t.pc=217 ∧
        (List.range n).map t.natReg=out++suffix ∧ TailTrace h b a U suffix := by
  intro m
  induction m with
  | zero => intro U a b out s len pos; omega
  | succ m ih =>
    intro U a b out s len pos nodup seed initial
    by_cases empty : m=0
    · subst m
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
      obtain ⟨suffix,perm,last⟩ := seed
      have equal := singleton_terminal perm last
      subst x
      obtain ⟨k,kb,t,trace,halt,output⟩ := finish false a b [b] out s initial rfl
      exact ⟨k,t,[b],trace,by simpa using kb,halt,output,.single a⟩
    · have size : 2≤U.length := by omega
      obtain ⟨k,kb,t,i,terminal,first,hi,choice,mid⟩ :=
        advanceRound false a b U out s initial nodup size (fun _ => seed)
      change terminal=b ∧ ∃ suffix, PinnedOptimal h a b U (labelAt U i::suffix) at choice
      obtain ⟨eq,suffix,best⟩ := choice
      subst terminal
      have live := swapErase_nodup hi nodup
      have nextSeed := uncons_seed hi best.1 rfl best.2.1 size
      have smaller : (swapErase U i).length=m := by rw [swapErase_length,len]; omega
      obtain ⟨j,z,tail,last,jb,halt,eql,history⟩ :=
        ih (swapErase U i) (labelAt U i) b (out++[labelAt U i]) t smaller (by omega) live nextSeed mid
      have arith : m*W254.roundCost n=(m-1)*W254.roundCost n+W254.roundCost n := by
        conv => lhs; rw [show m=(m-1)+1 by omega,Nat.succ_mul]
      refine ⟨k+j,z,labelAt U i::tail,first.trans last,?_,halt,?_,.take i hi size ⟨suffix,best⟩ history⟩
      · simp only [Nat.add_sub_cancel] 
        omega
      · simpa only [List.append_assoc,List.singleton_append] using eql

/-- The first answer may choose both endpoints. All later tie choices are independent. -/
theorem first_rounds (advanceRound : RoundStep states prog input h o limit n)
    (finish : RoundFinish states prog input o limit n)
    {U out : List Nat} {a b : Nat} {s : Registers} (size : 2≤U.length) (nodup : U.Nodup)
    (initial : states true a b U out s) :
    ∃ k t suffix, W254.Exec prog input o limit k s t ∧
      k≤(U.length-1)*W254.roundCost n+(104+6*n) ∧ t.pc=217 ∧
      (List.range n).map t.natReg=out++suffix ∧ PathOptimal h U suffix := by
  obtain ⟨k,kb,t,i,b',first,hi,choice,mid⟩ :=
    advanceRound true a b U out s initial nodup size (by intro h; cases h)
  change ∃ suffix, PathOptimal h U (labelAt U i::suffix) ∧ suffix.getLast?=some b' at choice
  obtain ⟨suffix,best,terminal⟩ := choice
  have seed : TerminalSeed b' (swapErase U i) := ⟨suffix,swapErase_perm_tail hi best.1,terminal⟩
  obtain ⟨j,z,tail,last,jb,halt,eql,history⟩ :=
    pinned_rounds advanceRound finish (U.length-1) (swapErase U i) (labelAt U i) b'
      (out++[labelAt U i]) t (swapErase_length _ _) (by omega) (swapErase_nodup hi nodup) seed mid
  have arith : (U.length-1)*W254.roundCost n=((U.length-1)-1)*W254.roundCost n+W254.roundCost n := by
    conv => lhs; rw [show U.length-1=((U.length-1)-1)+1 by omega,Nat.succ_mul]
  refine ⟨k+j,z,labelAt U i::tail,first.trans last,by omega,halt,?_,
    recover_first hi best terminal history⟩
  simpa only [List.append_assoc,List.singleton_append] using eql

#print axioms pinned_rounds
#print axioms first_rounds
end OMA.TspRecovery
