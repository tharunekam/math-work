import Init

/-! Period propagation for the left-moving Rule 30 stencil, as in Rowland §5. -/
namespace Rule30LeftClocks

def PeriodicFrom (f : Nat → Bool) (T P : Nat) := ∀ t, T≤t → f (t+P)=f t
def Update (a b c : Nat → Bool) := ∀t, c (t+1)=xor (a t) (b t || c t)

theorem from_equal {a b c : Nat → Bool} {T P s : Nat}
    (u : Update a b c) (ha : PeriodicFrom a T P) (hb : PeriodicFrom b T P)
    (hs : T≤s) (e : c (s+P)=c s) : PeriodicFrom c s P := by
  have aux : ∀n, c ((s+n)+P)=c (s+n) := by
    intro n
    induction n with
    | zero => exact e
    | succ n ih =>
      rw [show s+(n+1)+P=(s+n+P)+1 by omega,show s+(n+1)=(s+n)+1 by omega,
        u,u,ha (s+n) (by omega),hb (s+n) (by omega),ih]
  intro t ht
  have eq : s+(t-s)=t := by omega
  simpa only [eq] using aux (t-s)

theorem reset {a b c : Nat → Bool} {T P r : Nat} (u : Update a b c)
    (ha : PeriodicFrom a T P) (hb : PeriodicFrom b T P)
    (hr : T≤r) (pulse : b r=true) : PeriodicFrom c (r+1) P := by
  apply from_equal u ha hb (by omega)
  rw [show r+1+P=(r+P)+1 by omega,u,u,ha r hr,hb r hr,pulse]
  rfl

theorem cancel_pair (a x y : Bool) : xor (xor a x) (xor a y)=xor x y := by
  cases a <;> cases x <;> cases y <;> rfl

theorem double_diff (x y z : Bool) (h : xor z y=xor y x) : z=x := by
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

theorem toggle {a b c : Nat → Bool} {T P : Nat} (u : Update a b c)
    (ha : PeriodicFrom a T P) (zero : ∀t, T≤t → b t=false) :
    PeriodicFrom c T (2*P) := by
  let diff := fun t => xor (c (t+P)) (c t)
  have step : ∀t, T≤t → diff (t+1)=diff t := by
    intro t ht
    dsimp [diff]
    rw [show t+1+P=(t+P)+1 by omega,u,u,ha t ht,zero t ht,zero (t+P) (by omega)]
    exact cancel_pair _ _ _
  have fixed : ∀n, diff (T+n)=diff T := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show T+(n+1)=(T+n)+1 by omega,step (T+n) (by omega),ih]
  have fd : ∀t, T≤t → diff t=diff T := by
    intro t ht
    simpa only [show T+(t-T)=t by omega] using fixed (t-T)
  intro t ht
  have h : diff (t+P)=diff t := (fd (t+P) (by omega)).trans (fd t ht).symm
  rw [show t+2*P=t+P+P by omega]
  exact double_diff _ _ _ h

theorem latch {a b c : Nat → Bool} {T r : Nat} (u : Update a b c)
    (zero : ∀t, T≤t → a t=false) (hr : T≤r) (pulse : b r=true) :
    ∀t, r+1≤t → c t=true := by
  have z : c (r+1)=true := by rw [u,zero r hr,pulse]; rfl
  have aux : ∀n, c ((r+1)+n)=true := by
    intro n
    induction n with
    | zero => exact z
    | succ n ih =>
      rw [show r+1+(n+1)=(r+1+n)+1 by omega,u,zero _ (by omega),ih]
      cases b (r+1+n) <;> rfl
  intro t ht
  simpa only [show (r+1)+(t-(r+1))=t by omega] using aux (t-(r+1))

end Rule30LeftClocks
#print axioms Rule30LeftClocks.from_equal
#print axioms Rule30LeftClocks.reset
#print axioms Rule30LeftClocks.toggle
#print axioms Rule30LeftClocks.latch
