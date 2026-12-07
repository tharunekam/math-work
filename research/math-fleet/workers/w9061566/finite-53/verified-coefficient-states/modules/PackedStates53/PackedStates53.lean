import RightSide53

namespace Erdos28.Sparse53.Cert53

/-- A page contains 32 signed residual coefficients in leaf traversal order. -/
def signedWord (k : Nat) : ℤ :=
  if k%2=0 then (k/2 : Nat) else -((k/2:Nat):ℤ)-1

def page (width : Nat) : (depth : Nat) → Nat → Tree depth
  | 0,p => .leaf (signedWord p)
  | n+1,p =>
    if p=0 then Tree.zero (n+1) else
    let shift := width*2^n
    .branch (page width n (p % (2^shift))) (page width n (p >>> shift))

def treeSame : {n : Nat} → Tree n → Tree n → Bool
  | 0,.leaf x,.leaf y => decide (x=y)
  | _+1,.branch l r,.branch l' r' => treeSame l l' && treeSame r r'

theorem eq_of_treeSame {n : Nat} (t u : Tree n) (h : treeSame t u = true) : t=u := by
  induction t with
  | leaf v =>
    cases u with
    | leaf w =>
      have eq : v=w := of_decide_eq_true h
      rw [eq]
  | branch l r il ir =>
    cases u with
    | branch l' r' =>
      have both : treeSame l l'=true ∧ treeSame r r'=true := by
        simpa only [treeSame,Bool.and_eq_true] using h
      rw [il _ both.1,ir _ both.2]

def sameState (a b : State) : Bool := decide (a.rhs=b.rhs) && treeSame a.coeff b.coeff

theorem eq_of_sameState (a b : State) (h : sameState a b = true) : a=b := by
  cases a with
  | mk atree ar =>
    cases b with
    | mk btree br =>
      have hh : ar=br ∧ treeSame atree btree=true := by
        simpa only [sameState,Bool.and_eq_true,decide_eq_true_eq] using h
      rw [hh.1,eq_of_treeSame atree btree hh.2]

def batch (start count : ℕ) : List Record := (ledger.drop start).take count

end Erdos28.Sparse53.Cert53
