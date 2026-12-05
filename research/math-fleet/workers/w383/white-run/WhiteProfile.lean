import Init

/-! Finite zero-trace reconstruction using the left-half description of David Condrey,
arXiv:2609.09431, Theorem 2. Time zero is included in the length of a run. -/
namespace Rule30WhiteProfile

def rule (l c r : Bool) := xor l (c || r)

theorem invert (l c r : Bool) : xor (rule l c r) (c || r) = l := by
  cases l <;> cases c <;> cases r <;> rfl

def retreat (d : Nat) := if d=1 then 1 else d-1

def front (d : Nat) : Nat → Nat
  | 0 => d
  | k+1 => retreat (front d k)

theorem front_pos {d : Nat} (hd : 0<d) (k : Nat) : 0<front d k := by
  induction k with
  | zero => exact hd
  | succ k ih =>
    change 0<retreat (front d k)
    unfold retreat
    split <;> omega

/-- Index zero is site 1, and index m+1 is site −m. -/
def pattern (d : Nat) : Nat → Bool
  | 0 => if d=1 then true else false
  | m+1 => if m=d ∨ (d<m ∧ m%2=1) then true else false

theorem pattern_step (d j : Nat) (hd : 0<d) :
    pattern d (j+2) = xor (pattern (retreat d) (j+1)) (pattern d (j+1) || pattern d j) := by
  cases j <;> simp only [pattern,retreat] <;> (repeat' split) <;> first | rfl | omega

def FrontState (r : Nat → Bool) (d : Nat) :=
  (∀ j<d, r j=false) ∧ r d=true

theorem front_step {f g : Nat → Bool} {d : Nat} (hd : 0<d) (h : FrontState f d)
    (u : ∀j, g (j+1) = rule (f j) (f (j+1)) (f (j+2))) (h0 : g 0=false) :
    FrontState g (retreat d) := by
  by_cases he : d=1
  · subst d
    change (∀j<1, g j=false) ∧ g 1=true
    constructor
    · intro j hj
      have ej : j=0 := by omega
      rw [ej]
      exact h0
    · have e := u 0
      change g 1=rule (f 0) (f 1) (f 2) at e
      rw [h.1 0 (by omega),h.2] at e
      exact e
  · have eg : retreat d=d-1 := if_neg he
    rw [eg]
    constructor
    · intro j hj
      cases j with
      | zero => exact h0
      | succ j =>
        rw [u j,h.1 j (by omega),h.1 (j+1) (by omega),h.1 (j+2) (by omega)]
        rfl
    · have e := u (d-2)
      rw [show d-2+1=d-1 by omega,show d-2+2=d by omega,
        h.1 (d-2) (by omega),h.1 (d-1) (by omega),h.2] at e
      exact e

theorem right_front (x : Nat → Int → Bool)
    (u : ∀t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1)))
    {a d n : Nat} (hd : 0<d) (start : FrontState (fun j : Nat => x a (j:Int)) d)
    (zeros : ∀k<n, x (a+k) 0=false) (k : Nat) (hk : k<n) :
    FrontState (fun j : Nat => x (a+k) (j:Int)) (front d k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    apply front_step (front_pos hd k) (ih (by omega))
    · intro j
      rw [show a+(k+1)=a+k+1 by omega, u,
        show ((j+1:Nat):Int)-1=(j:Int) by omega,
        show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]
    · exact zeros (k+1) hk

theorem forced (x : Nat → Int → Bool)
    (u : ∀t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1)))
    {a d n : Nat} (hd : 0<d) (start : FrontState (fun j : Nat => x a (j:Int)) d)
    (zeros : ∀k<n, x (a+k) 0=false) (m k : Nat) (hm : m+k<n) :
    x (a+k) (-(m:Int))=pattern (front d k) (m+1) ∧
    x (a+k) (1-(m:Int))=pattern (front d k) m := by
  induction m generalizing k with
  | zero =>
    have sf := right_front x u hd start zeros k (by omega)
    have hpos := front_pos hd k
    constructor
    · have e := zeros k (by omega)
      simpa [pattern,show front d k≠0 by omega,show 0≠front d k by omega] using e
    · by_cases de : front d k=1
      · have e := sf.2
        rw [de] at e
        simpa [de,pattern] using e
      · have e := sf.1 1 (by omega)
        simpa [de,pattern] using e
  | succ m ih =>
    have cp := ih k (by omega)
    have later := ih (k+1) (by omega)
    have e := u (a+k) (-(m:Int))
    have i := invert (x (a+k) (-(m:Int)-1)) (x (a+k) (-(m:Int))) (x (a+k) (-(m:Int)+1))
    rw [←e,show a+k+1=a+(k+1) by omega,later.1,cp.1,
      show -(m:Int)+1=1-(m:Int) by omega,cp.2] at i
    have law := pattern_step (front d k) m (front_pos hd k)
    constructor
    · rw [show -((m+1:Nat):Int)= -(m:Int)-1 by omega,law]
      exact i.symm
    · rw [show 1-((m+1:Nat):Int)= -(m:Int) by omega]
      exact cp.1

/-- Finite form of the zero-trace fiber, at time a in an arbitrary orbit. -/
theorem forced_initial (x : Nat → Int → Bool)
    (u : ∀t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1)))
    {a d n : Nat} (hd : 0<d) (start : FrontState (fun j : Nat => x a (j:Int)) d)
    (zeros : ∀k<n, x (a+k) 0=false) (m : Nat) (hm : m<n) :
    x a (-(m:Int))=pattern d (m+1) := by
  exact (forced x u hd start zeros m 0 (by omega)).1

end Rule30WhiteProfile
#print axioms Rule30WhiteProfile.pattern_step
#print axioms Rule30WhiteProfile.front_step
#print axioms Rule30WhiteProfile.right_front
#print axioms Rule30WhiteProfile.forced_initial
