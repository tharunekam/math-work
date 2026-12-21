import RoundRegs
import Ask

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem prepare_query (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (state : AtRound tour n w first a b U out s) (hk : 2≤U.length) :
    ∃ k≤U.length*W254.rowCost U.length+6, ∃ t,
      W254.Exec (program tour) (inputWeight n w) o limit k s t ∧
      t.pc=83 ∧ RoundRegs tour n w first a b U out t ∧
      MatrixFor U (fun i j => t.query (i,j)) (roundWeight tour n w first a b U.length) := by
  obtain ⟨pc,reg⟩ := state
  have more := outer_more tour (inputWeight n w) o limit s pc (by rw [reg.n6,reg.n2]; omega)
  let v := {s with pc:=40}
  have setup := matrix_start tour (inputWeight n w) o limit v rfl
  let z : Registers := {s with pc:=44, natReg:=Function.update s.natReg 7 0, realReg:=Function.update s.realReg 6 ((s.realReg 7*s.realReg 3+s.realReg 1)*s.realReg 4)}
  have nz (i : Nat) (ne : i≠7) : z.natReg i=s.natReg i := Function.update_of_ne ne ..
  have rz (i : Nat) (ne : i≠6) : z.realReg i=s.realReg i := Function.update_of_ne ne ..
  have zreg : RoundRegs tour n w first a b U out z :=
    reg.transfer (fun i hi => nz i (by omega)) (fun i hi => rz i (by omega))
  have penalty : z.realReg 6=(6*(U.length:ℝ)+1)*(commonMagnitude n w+1) := by
    simp [z,reg.r7,reg.r3,reg.r1,reg.r4]
  obtain ⟨j,t,fill,price,f,tdone,entries⟩ := complete_matrix tour (inputWeight n w) o limit z rfl
    (by rw [zreg.n4]; omega) zreg.n2 (by simp [z])
  refine ⟨1+4+j,?_,t,(more.trans setup).trans fill,tdone,zreg.matrixTransfer f,?_⟩
  · rw [zreg.n6] at price
    unfold W254.rowCost
    omega
  · intro i j hi hj
    dsimp only
    rw [entries i j (by rw [zreg.n6]; exact hi) (by rw [zreg.n6]; exact hj)]
    exact zreg.matrixValue penalty i j hi hj

theorem choose_query (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (valid : validEndpoints o) (hp : endpointStep) (limit : Nat) (cap : n≤limit)
    (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (reg : RoundRegs tour n w first a b U out s) (hu : U.Nodup) (hk : 2≤U.length)
    (seed : first=false → TerminalSeed b U)
    (mat : MatrixFor U (fun i j => s.query (i,j)) (roundWeight tour n w first a b U.length)) :
    let i := selectedIndex o limit s
    let terminal := if first then answerLabel s (answerPair o limit s).2 else b
    i<U.length ∧ answerLabel s i=labelAt U i ∧ RoundChoice (logicalWeight tour n w) first a b U i terminal := by
  let q := fun i j => s.query (i,j)
  let ans := o U.length q
  have le : U.length≤limit := by have := reg.total; omega
  have actual : answerPair o limit s=ans := by simp [answerPair,ans,q,reg.n6,Nat.min_eq_right le]
  have label (i : Nat) (hi : i<U.length) : answerLabel s i=labelAt U i := by
    simpa [answerLabel,reg.n4] using reg.active i hi
  cases first with
  | true =>
    have e := first_query o valid U hu hk q (logicalWeight tour n w) (logical_symmetric tour n w) mat
    obtain ⟨hi,hj,suffix,best,last⟩ := e
    have sel : selectedIndex o limit s=ans.1 := by simp [selectedIndex,reg.n19,reg.n1,actual]
    simp only [sel,actual,if_true,RoundChoice,label ans.2 hj]
    exact ⟨hi,label ans.1 hi,suffix,best,last⟩
  | false =>
    obtain ⟨v,hv,tv⟩ := seed rfl
    obtain ⟨r,hr,he⟩ := seed_from_previous hk hv tv
    obtain ⟨p1,p2,hu0,hr1,hr2,hr3⟩ := oracle_route o valid U hu hk q _
      (symmetric_shifted _ (logical_symmetric tour n w) _) mat
    have sel : selectedIndex o limit s =
        (if labelAt U ans.1=b then ans.2 else ans.1) := by
      simp [selectedIndex,actual,reg.n19,reg.n1,reg.n15]
      rw [label ans.1 p1]
    obtain ⟨hi,suffix,best⟩ := oracle_pinned o valid hp U hu hk (logicalWeight tour n w)
      (logical_symmetric tour n w) a b (commonMagnitude n w) (shiftedMagnitude_nonneg n w)
      (logical_bounded tour n w) r hr he q mat
    simp only [sel,Bool.false_eq_true,if_false,RoundChoice]
    exact ⟨hi,label _ hi,trivial,suffix,best⟩

end OMA.TspRecovery
