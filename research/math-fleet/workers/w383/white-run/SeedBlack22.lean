prelude
import EdgeMarkers

/-! Finite black-center reconstruction, following Condrey's checkerboard fiber. -/
namespace Rule30BlackGap

private def rule (l c r : Bool) := xor l (c || r)
def correct (x : Nat → Int → Bool) := ∀t i,
  x (t+1) i=xor (x t (i-1)) (x t i || x t (i+1))
def single (x : Nat → Int → Bool) := ∀i : Int, x 0 i=decide (i=0)

private theorem invert (l c r : Bool) : xor (rule l c r) (c || r)=l := by
  cases l <;> cases c <;> cases r <;> rfl

theorem forced (x : Nat → Int → Bool) (u : correct x) (a n : Nat)
    (blacks : ∀k<n, x (a+k) 0=true) (m k : Nat) (hk : m+k<n) :
    x (a+k) (-(m:Int))=decide (m%2=0) ∧
    (m≠0 → x (a+k) (1-(m:Int))=decide ((m-1)%2=0)) := by
  induction m generalizing k with
  | zero =>
    constructor
    · exact blacks k (by omega)
    · intro h
      exact False.elim (h rfl)
  | succ m ih =>
    have cur := ih k (by omega)
    have later := ih (k+1) (by omega)
    have source : (x (a+k) (-(m:Int)) || x (a+k) (1-(m:Int)))=true := by
      by_cases e : m%2=0
      · rw [cur.1]
        simp [e]
      · have nz : m≠0 := by omega
        rw [cur.2 nz]
        simp [show (m-1)%2=0 by omega]
    have inv := invert (x (a+k) (-(m:Int)-1)) (x (a+k) (-(m:Int))) (x (a+k) (-(m:Int)+1))
    have up : x (a+k+1) (-(m:Int)) = rule (x (a+k) (-(m:Int)-1)) (x (a+k) (-(m:Int))) (x (a+k) (-(m:Int)+1)) := u _ _
    rw [←up, show a+k+1=a+(k+1) by omega,later.1,
      show -(m:Int)+1=1-(m:Int) by omega,source] at inv
    have toggle : xor (decide (m%2=0)) true=decide ((m+1)%2=0) := by
      by_cases e : m%2=0
      · simp [e,show (m+1)%2≠0 by omega]
      · simp [e,show (m+1)%2=0 by omega]
    constructor
    · rw [show -((m+1:Nat):Int)= -(m:Int)-1 by omega]
      exact inv.symm.trans toggle
    · intro _
      rw [show 1-((m+1:Nat):Int)= -(m:Int) by omega,show m+1-1=m by omega]
      exact cur.1

theorem no_black_pair (x : Nat → Int → Bool) (u : correct x) (a n : Nat)
    (blacks : ∀k<n, x (a+k) 0=true) (m : Nat) (hm : m+1<n)
    (b : x a (-(m:Int))=true) (c : x a (-((m+1:Nat):Int))=true) : False := by
  have l := (forced x u a n blacks m 0 (by omega)).1
  have r := (forced x u a n blacks (m+1) 0 (by omega)).1
  rw [Nat.add_zero,b] at l
  rw [Nat.add_zero,c] at r
  have le := of_decide_eq_true l.symm
  have re := of_decide_eq_true r.symm
  omega

theorem black_run_le_sub_twenty_two (x : Nat → Int → Bool) (u : correct x) (h : single x)
    (a n : Nat) (ha : 33≤a) (blacks : ∀k<n, x (a+k) 0=true) : n≤a-22 := by
  by_cases len : n≤a-22
  · exact len
  obtain ⟨_,k,_,_,lo,hi,_,_,p,q⟩ := Rule30EdgeMarkers.orbit_marks x h u a ha
  let m := a-(k+1)
  have e₁ : -(m:Int)=(k:Int)+1-(a:Int) := by dsimp [m]; omega
  have e₂ : -((m+1:Nat):Int)=(k:Int)-(a:Int) := by dsimp [m]; omega
  apply False.elim (no_black_pair x u a n blacks m (by dsimp [m]; omega) ?_ ?_)
  · rwa [e₁]
  · rwa [e₂]

end Rule30BlackGap
#print axioms Rule30BlackGap.forced
#print axioms Rule30BlackGap.no_black_pair
#print axioms Rule30BlackGap.black_run_le_sub_twenty_two
