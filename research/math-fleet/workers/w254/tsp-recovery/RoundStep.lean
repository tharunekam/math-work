import PrepareQuery
import Remove

namespace OMA.TspRecovery
open OMA.S_mo_515627

private theorem label_append_left (U : List Nat) (x j : Nat) (hj : j<U.length) :
    labelAt (U++[x]) j=labelAt U j := by
  unfold labelAt
  rw [List.getElem?_append_left hj]

private theorem label_append_last (U : List Nat) (x : Nat) :
    labelAt (U++[x]) U.length=x := by simp [labelAt,List.getElem?_append_right]

variable {tour first : Bool} {n a b : Nat} {w : Nat → Nat → ℝ}
  {U out : List Nat} {s t : Registers}

theorem regs_after_ask (o : EdgeOracle) (limit : Nat)
    (reg : RoundRegs tour n w first a b U out s) (post : AskFinished o limit s t)
    (label : answerLabel s (selectedIndex o limit s)=labelAt U (selectedIndex o limit s)) :
    RoundRegs tour n w false (labelAt U (selectedIndex o limit s))
      (if first then answerLabel s (answerPair o limit s).2 else b) U out t := by
  obtain ⟨_,idx,prev,term,flag,rr,_,keep⟩ := post
  have stable (r : Nat) (hr : r<9 ∨ r=18 ∨ 19<r) : t.natReg r=s.natReg r :=
    keep r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,reg.total⟩
  · exact (stable 0 (by decide)).trans reg.n0
  · exact (stable 1 (by decide)).trans reg.n1
  · exact (stable 2 (by decide)).trans reg.n2
  · exact (stable 3 (by decide)).trans reg.n3
  · exact (stable 4 (by decide)).trans reg.n4
  · exact (stable 5 (by decide)).trans reg.n5
  · exact (stable 6 (by decide)).trans reg.n6
  · cases first <;> simpa [reg.n19,reg.n1,reg.n15] using term
  · exact prev.trans label
  · exact (stable 18 (by decide)).trans reg.n18
  · exact flag
  · exact (stable 20 (by decide)).trans reg.n20
  · rw [rr]; exact reg.r1
  · rw [rr]; exact reg.r3
  · rw [rr]; exact reg.r4
  · rw [rr]; exact reg.r7
  · intro i hi
    exact (stable _ (by omega)).trans (reg.active i hi)
  · intro i hi
    exact (stable _ (by omega)).trans (reg.output i hi)

theorem regs_after_remove (i : Nat) (hi : i<U.length) (hk : 2≤U.length)
    (reg : RoundRegs tour n w false a b U out s) (which : s.natReg 14=i) (chosen : a=labelAt U i)
    (post : RemoveFinished s t) : RoundState tour n w false a b (swapErase U i) (out++[a]) t := by
  obtain ⟨pc,dec,inc,rcount,_,rr,keep,heap⟩ := post
  have total := reg.total
  have stable (r : Nat) (small : r<32) (hr : r≠6 ∧ r≠9 ∧ r≠17 ∧ r≠18) : t.natReg r=s.natReg r :=
    keep r small hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  have heap' (r : Nat) (large : 32≤r) : t.natReg r =
    if r=n+64+i then labelAt U (U.length-1) else if r=n+64+n+out.length then a else s.natReg r := by
    simpa only [reg.n4,reg.n6,reg.n5,reg.n18,which,reg.n16,reg.active _ (show U.length-1<U.length by omega)] using heap r large
  refine ⟨pc,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (stable 0 (by decide) (by decide)).trans reg.n0
  · exact (stable 1 (by decide) (by decide)).trans reg.n1
  · exact (stable 2 (by decide) (by decide)).trans reg.n2
  · exact (stable 3 (by decide) (by decide)).trans reg.n3
  · exact (stable 4 (by decide) (by decide)).trans reg.n4
  · exact (stable 5 (by decide) (by decide)).trans reg.n5
  · simpa [reg.n6] using dec
  · exact (stable 15 (by decide) (by decide)).trans reg.n15
  · exact (stable 16 (by decide) (by decide)).trans reg.n16
  · simpa [reg.n18] using inc
  · exact (stable 19 (by decide) (by decide)).trans reg.n19
  · exact (stable 20 (by decide) (by decide)).trans reg.n20
  · exact (rr 1 (by decide)).trans reg.r1
  · rw [rcount,reg.r3,reg.r1,swapErase_length,Nat.cast_sub (by omega : 1≤U.length),Nat.cast_one]
  · exact (rr 4 (by decide)).trans reg.r4
  · exact (rr 7 (by decide)).trans reg.r7
  · intro j hj
    rw [swapErase_length] at hj
    change t.natReg (n+64+j)=(swapErase U i)[j]?.getD 0
    rw [heap' _ (by omega),swapErase_read U i j hj]
    have sep : n+64+j ≠ n+64+n+out.length := by omega
    by_cases eq : j=i
    · subst j
      simp
    · have neq : n+64+j ≠ n+64+i := by omega
      simp only [if_neg neq,if_neg sep,if_neg eq]
      exact reg.active j (by omega)
  · intro j hj
    have ub : j<out.length+1 := by simpa using hj
    rw [heap' _ (by omega)]
    have sep : n+64+n+j ≠ n+64+i := by omega
    rw [if_neg sep]
    by_cases eq : j=out.length
    · subst j
      rw [if_pos rfl,label_append_last]
    · have ne : n+64+n+j ≠ n+64+n+out.length := by omega
      rw [if_neg ne,label_append_left _ _ _ (by omega)]
      exact reg.output j (by omega)
  · simp only [List.length_append,List.length_singleton,swapErase_length]
    omega

theorem round_step (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (valid : validEndpoints o) (hp : endpointStep) (limit : Nat) (cap : n≤limit)
    (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (state : RoundState tour n w first a b U out s) (hu : U.Nodup) (hk : 2≤U.length)
    (seed : first=false → TerminalSeed b U) :
    ∃ k≤W254.roundCost n, ∃ t i terminal,
      W254.Exec (program tour) (inputWeight n w) o limit k s t ∧ i<U.length ∧
      RoundChoice (logicalWeight tour n w) first a b U i terminal ∧
      RoundState tour n w false (labelAt U i) terminal (swapErase U i) (out++[labelAt U i]) t := by
  obtain ⟨j,hj,u,make,pc,reg,mat⟩ := prepare_query tour n w o limit first a b U out s state hk
  obtain ⟨p,hp',v,ask,post⟩ := ask_select tour (inputWeight n w) o limit u pc (by rw [reg.n4]; omega) reg.n1
  obtain ⟨hi,sel,answer⟩ := choose_query tour n w o valid hp limit cap first a b U out u reg hu hk seed mat
  let i := selectedIndex o limit u
  let terminal := if first then answerLabel u (answerPair o limit u).2 else b
  have rv := regs_after_ask o limit reg post sel
  have sep : v.natReg 4+(v.natReg 6-1) ≠ v.natReg 5+v.natReg 18 := by
    rw [rv.n4,rv.n5,rv.n6,rv.n18]
    have := rv.total
    omega
  obtain ⟨t,erase,done⟩ := remove_selected tour (inputWeight n w) o limit v post.1 rv.n2
    (by rw [rv.n4]; omega) (by rw [rv.n5]; omega) sep
  refine ⟨j+p+10,?_,t,i,terminal,(make.trans ask).trans erase,hi,answer,?_⟩
  · apply Nat.le_trans _ (W254.roundCost_mono (show U.length≤n by have := reg.total; omega))
    unfold W254.roundCost
    omega
  · exact regs_after_remove i hi hk rv post.2.1 rfl done

end OMA.TspRecovery
