import Init

namespace Rule30RightClocks

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity f n ^^ f n

private theorem xor_commute_four (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem join (f : Nat → Bool) (a n : Nat) :
    parity f (a+n)=(parity f a ^^ parity (fun i=>f (a+i)) n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    change (parity f (a+n) ^^ f (a+n)) =
      (parity f a ^^ (parity (fun i=>f (a+i)) n ^^ f (a+n)))
    rw [ih,Bool.xor_assoc]

private theorem combine (f g : Nat → Bool) (n : Nat) :
    parity (fun i=>f i ^^ g i) n=(parity f n ^^ parity g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,ih]
    exact xor_commute_four _ _ _ _

theorem halves (f : Nat → Bool) (n : Nat) :
    parity f (2*n)=parity (fun i=>f i ^^ f (i+n)) n := by
  rw [show 2*n=n+n by omega,join,combine]
  have eq : (fun i=>f (n+i))=(fun i=>f (i+n)) :=
    funext fun i=>congrArg f (Nat.add_comm _ _)
  rw [eq]

theorem pairs (f : Nat → Bool) (n : Nat) :
    parity f (2*n)=parity (fun i=>f (2*i) ^^ f (2*i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    change ((parity f (2*n) ^^ f (2*n)) ^^ f (2*n+1)) =
      (parity (fun i=>f (2*i) ^^ f (2*i+1)) n ^^ (f (2*n) ^^ f (2*n+1)))
    rw [ih,Bool.xor_assoc]

private theorem parity_false (n : Nat) : parity (fun _=>false) n=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [parity,ih]

private theorem parity_true_even (n : Nat) : parity (fun _=>true) (2*n)=false := by
  rw [pairs]
  exact parity_false n

private theorem neg_even (f : Nat→Bool) (n : Nat) :
    parity (fun i=> !(f i)) (2*n)=parity f (2*n) := by
  rw [pairs,pairs f]
  have eq : (fun i=> !(f (2*i)) ^^ !(f (2*i+1))) =
      (fun i=>f (2*i) ^^ f (2*i+1)) := by
    funext i
    cases f (2*i) <;> cases f (2*i+1) <;> decide
  exact congrArg (fun v=>parity v n) eq

private theorem or_halves (a b : Bool) : ((b || a) ^^ ((!b) || a))= !a := by
  cases a <;> cases b <;> decide

private theorem anti_pair (a : Bool) : (a ^^ !a)=true := by cases a <;> decide

/-- After two complementary prefix doublings, the next driver has even parity. -/
theorem no_three {a b : Nat→Bool} {p : Nat} (even : p%2=0)
    (ha : ∀t, a (t+p)= !a t) (hb : ∀t, b (t+2*p)= !b t) :
    parity (fun i=> b i || a i) (4*p)=false := by
  have aa (t : Nat) : a (t+2*p)=a t := by
    rw [show t+2*p=t+p+p by omega,ha,ha,Bool.not_not]
  rw [show 4*p=2*(2*p) by omega,halves]
  have outer : (fun i=>((b i || a i) ^^ (b (i+2*p) || a (i+2*p)))) =
      (fun i=> !(a i)) := by
    funext i
    rw [hb,aa,or_halves]
  rw [outer,neg_even,halves]
  have inner : (fun i=>a i ^^ a (i+p))=(fun _=>true) := by
    funext i
    rw [ha,anti_pair]
  rw [inner,show p=2*(p/2) by omega,parity_true_even]

private theorem middle_step (a b c d : Bool) :
    ((c ^^ d) ^^ ((c ^^ (b || a)) ^^ (d ^^ ((!b) || a))))= !a := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The middle row after two successive doublings has even full-period weight
when the initial prefix period is divisible by four. -/
theorem middle_even {a b c : Nat→Bool} {p : Nat} (four : p%4=0)
    (ha : ∀t, a (t+p)= !a t) (hb : ∀t, b (t+2*p)= !b t)
    (hc : ∀t, c (t+1)=(c t ^^ (b t || a t))) :
    parity c (4*p)=false := by
  have aa (t : Nat) : a (t+2*p)=a t := by
    rw [show t+2*p=t+p+p by omega,ha,ha,Bool.not_not]
  rw [show 4*p=2*(2*p) by omega,halves,pairs]
  have delta : (fun i=>(c (2*i) ^^ c (2*i+2*p)) ^^
      (c (2*i+1) ^^ c (2*i+1+2*p)))=(fun i=> !(a (2*i))) := by
    funext i
    rw [show 2*i+1+2*p=(2*i+2*p)+1 by omega,hc,hc,hb,aa,middle_step]
  rw [delta,show p=2*(p/2) by omega,halves]
  have inner : (fun i=> !(a (2*i)) ^^ !(a (2*(i+p/2))))=(fun _=>true) := by
    funext i
    rw [show 2*(i+p/2)=2*i+p by omega,ha]
    cases a (2*i) <;> decide
  rw [inner,show p/2=2*(p/4) by omega,parity_true_even]

/-- A putative 11011 block cannot end in a jump. The complete final driver
has even parity under precisely the previous four phase hypotheses. -/
theorem no_11011 {a b c d : Nat→Bool} {p : Nat} (four : p%4=0)
    (ha : ∀t, a (t+p)= !a t) (hb : ∀t, b (t+2*p)= !b t)
    (hc : ∀t, c (t+1)=(c t ^^ (b t || a t)))
    (period : ∀t, c (t+4*p)=c t)
    (hd : ∀t, d (t+4*p)= !d t) :
    parity (fun i=>d i || c i) (8*p)=false := by
  rw [show 8*p=2*(4*p) by omega,halves]
  have outer : (fun i=>(d i || c i) ^^ (d (i+4*p) || c (i+4*p)))=
      (fun i=> !(c i)) := by
    funext i
    rw [hd,period,or_halves]
  rw [outer,show 4*p=2*(2*p) by omega,neg_even]
  rw [show 2*(2*p)=4*p by omega]
  exact middle_even four ha hb hc

end Rule30RightClocks
#print axioms Rule30RightClocks.halves
#print axioms Rule30RightClocks.pairs
#print axioms Rule30RightClocks.no_three
#print axioms Rule30RightClocks.middle_even
#print axioms Rule30RightClocks.no_11011
