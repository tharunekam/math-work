prelude
import MachineAdapter
import BlockBudget
import Init.Data.List.Nat.Perm
import Init.RCases
import Init.ByCases
import Init.TacticsExtra
namespace OMA.S_mo_515627
def pathCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => w x y + pathCost w (y :: xs)


end OMA.S_mo_515627
namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- Cost optimality after a predecessor has been emitted and the final vertex is fixed. -/
def PinnedOptimal (w : Nat → Nat → ℝ) (a b : Nat) (U t : List Nat) : Prop :=
  t.Perm U ∧ t.getLast? = some b ∧ ∀ s : List Nat,
    s.Perm U → s.getLast? = some b → pathCost w (a :: t) ≤ pathCost w (a :: s)

def PathOptimal (w : Nat → Nat → ℝ) (U t : List Nat) : Prop :=
  t.Perm U ∧ ∀ s : List Nat, s.Perm U → pathCost w t ≤ pathCost w s

private theorem last_cons_nonempty (a : Nat) {s : List Nat} (hs : s ≠ []) :
    (a::s).getLast? = s.getLast? := by
  cases s with
  | nil => contradiction
  | cons b s => rfl

/-- Replacing the un-emitted part by any optimum produces another optimum.
This is the inductive tie-handling step for successive independent oracle answers. -/
theorem extend_pinned {w : Nat → Nat → ℝ} {a b c : Nat} {U V s t : List Nat}
    (prior : PinnedOptimal w a b U (c :: s)) (hs : s ≠ []) (live : V.Perm s)
    (next : PinnedOptimal w c b V t) : PinnedOptimal w a b U (c :: t) := by
  have same : t.Perm s := next.1.trans live
  have ht : t ≠ [] := fun h => hs (List.Perm.nil_eq (h ▸ same)).symm
  have last : s.getLast? = some b := (last_cons_nonempty c hs).symm.trans prior.2.1
  refine ⟨(same.cons c).trans prior.1, (last_cons_nonempty c ht).trans next.2.1, ?_⟩
  intro q hq lastq
  apply Int.le_trans _ (prior.2.2 q hq lastq)
  change w a c + pathCost w (c :: t) ≤ w a c + pathCost w (c :: s)
  exact Int.add_le_add_left (next.2.2 s live.symm last) _

/-- The first unrestricted oracle call supplies both endpoints; the remaining calls
may return any tied optimum with that terminal vertex. -/
theorem extend_first {w : Nat → Nat → ℝ} {a b : Nat} {U V s t : List Nat}
    (prior : PathOptimal w U (a :: s)) (last : s.getLast? = some b) (live : V.Perm s)
    (next : PinnedOptimal w a b V t) : PathOptimal w U (a :: t) := by
  refine ⟨((next.1.trans live).cons a).trans prior.1, ?_⟩
  intro q hq
  exact Int.le_trans (next.2.2 s live.symm last) (prior.2 q hq)

theorem last_pinned (w : Nat → Nat → ℝ) (a b : Nat) :
    PinnedOptimal w a b [b] [b] := by
  refine ⟨.refl _, rfl, ?_⟩
  intro s hs _
  have eq : s = [b] := List.perm_singleton.mp hs
  subst s
  exact Int.le_refl _

end OMA.TspRecovery
namespace OMA.TspRecovery

/-- The label buffer after swapping the selected slot with the last valid slot. -/
def swapSlots (U : List Nat) (i : Nat) : List Nat :=
  let last := U.length - 1
  (U.set i (U[last]?.getD 0)).set last (U[i]?.getD 0)

/-- The new active buffer, after the selected slot is filled and the size decreases. -/
def swapErase (U : List Nat) (i : Nat) : List Nat := (swapSlots U i).dropLast

@[simp] theorem swapSlots_length (U : List Nat) (i : Nat) : (swapSlots U i).length = U.length := by
  simp [swapSlots]

@[simp] theorem swapErase_length (U : List Nat) (i : Nat) :
    (swapErase U i).length = U.length - 1 := by simp [swapErase]

theorem swapSlots_perm {U : List Nat} {i : Nat} (hi : i < U.length) :
    (swapSlots U i).Perm U := by
  have last : U.length - 1 < U.length := by omega
  simpa only [swapSlots, List.getElem?_eq_getElem last, List.getElem?_eq_getElem hi,
    Option.getD_some] using List.set_set_perm hi last

theorem swapSlots_last {U : List Nat} {i : Nat} (hi : i < U.length) :
    (swapSlots U i).getLast? = some (U[i]?.getD 0) := by
  have last : U.length - 1 < (U.set i (U[U.length-1]?.getD 0)).length := by
    simp only [List.length_set]
    omega
  rw [List.getLast?_eq_getElem?, swapSlots_length]
  exact List.getElem?_set_self last

theorem swapErase_cons_perm {U : List Nat} {i : Nat} (hi : i < U.length) :
    ((U[i]?.getD 0) :: swapErase U i).Perm U := by
  obtain ⟨ys, repr⟩ := List.getLast?_eq_some_iff.mp (swapSlots_last hi)
  have hperm := swapSlots_perm hi
  rw [repr] at hperm
  rw [swapErase, repr, List.dropLast_concat]
  exact (List.perm_append_singleton _ _).symm.trans hperm

theorem swapErase_perm_tail {U s : List Nat} {i : Nat} (hi : i < U.length)
    (hs : ((U[i]?.getD 0)::s).Perm U) : s.Perm (swapErase U i) :=
  List.Perm.cons_inv (hs.trans (swapErase_cons_perm hi).symm)

theorem swapErase_nodup {U : List Nat} {i : Nat} (hi : i < U.length)
    (hn : U.Nodup) : (swapErase U i).Nodup :=
  (List.nodup_cons.mp ((swapErase_cons_perm hi).nodup_iff.mpr hn)).2

theorem swapErase_selected_not_mem {U : List Nat} {i : Nat} (hi : i < U.length)
    (hn : U.Nodup) : U[i]?.getD 0 ∉ swapErase U i :=
  (List.nodup_cons.mp ((swapErase_cons_perm hi).nodup_iff.mpr hn)).1

theorem swapErase_read (U : List Nat) (i j : Nat) (hj : j < U.length - 1) :
    (swapErase U i)[j]?.getD 0 =
      if j = i then U[U.length - 1]?.getD 0 else U[j]?.getD 0 := by
  have hne : U.length - 1 ≠ j := by omega
  have jbound : j < U.length := by omega
  simp only [swapErase, List.getElem?_dropLast, swapSlots_length, if_pos hj]
  simp only [swapSlots, List.getElem?_set_ne hne]
  by_cases eq : j = i
  · subst i
    simp [List.getElem?_set_self jbound]
  · simp [eq, List.getElem?_set_ne (Ne.symm eq)]

end OMA.TspRecovery
namespace OMA.TspRecovery
open OMA.S_mo_515627
abbrev labelAt (U : List Nat) (i : Nat) : Nat := U[i]?.getD 0

/-- A sequence of selections after the first endpoint has been emitted. Each
query may make its own choice among optimal paths on the current active set. -/
inductive TailTrace (w : Nat → Nat → ℝ) (b : Nat) : Nat → List Nat → List Nat → Prop where
  | single (a : Nat) : TailTrace w b a [b] [b]
  | take {a : Nat} {U t : List Nat} (i : Nat) (hi : i < U.length) (hk : 2 ≤ U.length)
      (answer : ∃ s, PinnedOptimal w a b U (labelAt U i :: s))
      (next : TailTrace w b (labelAt U i) (swapErase U i) t) :
      TailTrace w b a U (labelAt U i :: t)

theorem TailTrace.optimal {w : Nat → Nat → ℝ} {b a : Nat} {U t : List Nat}
    (trace : TailTrace w b a U t) : PinnedOptimal w a b U t := by
  induction trace with
  | single a => exact last_pinned w a b
  | @take a U t i hi hk answer next ih =>
    obtain ⟨s,best⟩ := answer
    have hs : s ≠ [] := by
      intro e
      have len := best.1.length_eq
      rw [e] at len
      simp only [List.length_cons,List.length_nil] at len
      omega
    exact extend_pinned best hs (swapErase_perm_tail hi best.1).symm ih

theorem recover_first {w : Nat → Nat → ℝ} {U s t : List Nat} {i b : Nat}
    (hi : i < U.length) (first : PathOptimal w U (labelAt U i :: s))
    (last : s.getLast?=some b) (trace : TailTrace w b (labelAt U i) (swapErase U i) t) :
    PathOptimal w U (labelAt U i :: t) :=
  extend_first first last (swapErase_perm_tail hi first.1).symm trace.optimal

/-- If the physical deletion leaves only one active label, that label is
the preserved endpoint of the oracle witness. -/
theorem singleton_terminal {x b : Nat} {s : List Nat}
    (live : s.Perm [x]) (last : s.getLast?=some b) : x=b := by
  have e := List.perm_singleton.mp live
  subst s
  exact Option.some.inj last

end OMA.TspRecovery
namespace OMA.TspRecovery

/-- A query identifies a first vertex of an optimum, possibly after reversing
the oracle's witness so that it has the saved terminal as its final vertex. -/
def RoundChoice (w : Nat → Nat → ℝ) (first : Bool) (a b : Nat) (U : List Nat)
    (i terminal : Nat) : Prop :=
  if first then ∃ suffix, PathOptimal w U (labelAt U i :: suffix) ∧ suffix.getLast?=some terminal
  else terminal=b ∧ ∃ suffix, PinnedOptimal w a b U (labelAt U i :: suffix)

def TerminalSeed (b : Nat) (U : List Nat) : Prop :=
  ∃ t : List Nat, t.Perm U ∧ t.getLast?=some b

end OMA.TspRecovery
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
