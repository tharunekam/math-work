import W51ForcedPrefixes
import W51ForcedPacked

/-! Exhaustive population bounds for the sponsor's open width-free
NoSeedGE2. The digit and gap constraints below are the GValid and E2Run
definitions of Rule30PeriodTwoWidth13 at mode one, with the same
initial automaton state 10. A tree branches on actual initial bits;
light-cone locality proves completeness even for arbitrary higher bits.
Reference: WolframInstitute/Rule30PrizeKit @ 86e18fa1a764f0b208cb6de174422dfcc345dfdd. -/
namespace W51.WallMassSearch

open W51.ForcedPacked W51.ForcedPrefixes

def bit (n t : Nat) := cells (fun _ => false) n t 0
def weight (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => weight n t+(n.testBit t).toNat

def pairOK (p g : Nat) :=
  ([(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)] : List (Nat × Nat)).contains (p,g)
def delta (q : Nat) (kick : Bool) : Option Nat :=
  if q<10 then (if kick then some 10 else if q<9 then some (q+1) else none)
  else if q<60 then
    let age := (q-10)%10
    let gap := (age+1)/2
    if kick then
      if age%2==1 && decide (3≤age) then
        if (decide (2≤gap) && decide (gap≤5)) && ((q-10)/10==0 || pairOK ((q-10)/10+1) gap)
        then some (10+10*(gap-1)) else none
      else none
    else if age<9 then some (q+1) else none
  else none
def run (n : Nat) : Nat → Option Nat
  | 0 => some 10
  | t+1 => (run n t).bind (fun q => delta q (decide ((t+1)%2=0) && !bit n (t+1)))
def GE2 (n m : Nat) :=
  ((0<m → bit n 0=false) ∧ (∀ j, j<m → bit n (2*j+1)=true) ∧
    (∀ j, j+1<m → (bit n (2*j) || bit n (2*j+2))=true)) ∧
  ∀ t, t<2*m → (run n t).isSome=true

def move (t q : Nat) (v : Bool) : Option Nat :=
  if t=0 then (if v then none else some 10)
  else if t%2=1 ∧ v=false then none else delta q (decide (t%2=0) && !v)

def continues (n t q : Nat) : Nat → Prop
  | 0 => True
  | k+1 => ∃ r, move t q (bit n t)=some r ∧ continues n (t+1) r k

private theorem continued_from (n m : Nat) (valid : GE2 n m) (t k q : Nat)
    (active : run n t=some q) (room : t+1+k≤2*m) : continues n (t+1) q k := by
  induction k generalizing t q with
  | zero => trivial
  | succ k ih =>
    have present := valid.2 (t+1) (by omega)
    cases rq : run n (t+1) with
    | none => rw [rq] at present; contradiction
    | some r =>
      have old := rq
      rw [run,active] at old
      change delta q (decide ((t+1)%2=0) && !bit n (t+1))=some r at old
      have guard : ¬((t+1)%2=1 ∧ bit n (t+1)=false) := by
        rintro ⟨odd,off⟩
        have half := Nat.mod_add_div (t+1) 2
        have tEq : 2*((t+1)/2)+1=t+1 := by omega
        have on := valid.1.2.1 ((t+1)/2) (by omega)
        rw [tEq,off] at on
        contradiction
      refine ⟨r,?_,ih (t+1) r rq (by omega)⟩
      simpa only [move,show ¬t+1=0 by omega,if_false,guard] using old

theorem ge2_continues (n m K : Nat) (valid : GE2 n m) (room : K≤2*m) : continues n 0 10 K := by
  cases K with
  | zero => trivial
  | succ k =>
    refine ⟨10,?_,continued_from n m valid 0 k 10 rfl (by omega)⟩
    simp only [move,if_true,valid.1.1 (by omega),Bool.false_eq_true,if_false]

def put (x t : Nat) (b : Bool) := if b then 2^t+x else x
def Prefix (x n t : Nat) := x<2^t ∧ ∀ j, j<t → x.testBit j=n.testBit j

theorem extend_prefix (x n t : Nat) (p : Prefix x n t) : Prefix (put x t (n.testBit t)) n (t+1) := by
  have bound := p.1
  constructor
  · unfold put
    rw [Nat.pow_succ]
    split <;> omega
  · intro j hj
    by_cases small : j<t
    · unfold put
      split
      · rw [Nat.testBit_two_pow_add_gt small]
        exact p.2 j small
      · exact p.2 j small
    · obtain rfl : j=t := by omega
      cases h : n.testBit t with
      | false => exact Nat.testBit_lt_two_pow bound
      | true =>
        change (2^t+x).testBit t=true
        rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow bound] <;> rfl

theorem same_bit (x n t : Nat) (p : Prefix x n (t+1)) : bit x t=bit n t :=
  prefix_local (W51.ForcedPacked.physical (fun _ => false) x)
    (W51.ForcedPacked.physical (fun _ => false) n) (t+1) p.2 t 0 (by omega)

private theorem weight_mono (n t K : Nat) (h : t≤K) : weight n t≤weight n K := by
  induction K with
  | zero => obtain rfl : t=0 := by omega; exact Nat.le_refl _
  | succ K ih =>
    by_cases eq : t=K+1
    · rw [eq]
    · have earlier := ih (by omega)
      rw [weight]
      omega

def rejects (cap : Nat) : (fuel t q x used : Nat) → Bool
  | 0,_,_,_,_ => false
  | k+1,t,q,x,used =>
    let branch := fun b : Bool =>
      let y := put x t b
      let count := used+b.toNat
      if cap<count then true else
        match move t q (bit y t) with
        | none => true
        | some r => rejects cap k (t+1) r y count
    branch false && branch true

theorem rejects_sound (cap k t q x n : Nat) (p : Prefix x n t)
    (tree : rejects cap k t q x (weight n t)=true) (limit : weight n (t+k)≤cap) :
    ¬continues n t q k := by
  intro live
  induction k generalizing t q x with
  | zero => exact Bool.noConfusion tree
  | succ k ih =>
    obtain ⟨r,active,tail⟩ := live
    let b := n.testBit t
    let y := put x t b
    have next : Prefix y n (t+1) := extend_prefix x n t p
    have count : weight n t+b.toNat=weight n (t+1) := rfl
    have within : weight n t+b.toNat≤cap :=
      Nat.le_trans (weight_mono n (t+1) (t+(k+1)) (by omega)) limit
    let branch := fun v : Bool =>
      if cap<weight n t+v.toNat then true else
        match move t q (bit (put x t v) t) with
        | none => true
        | some r => rejects cap k (t+1) r (put x t v) (weight n t+v.toNat)
    change (branch false && branch true)=true at tree
    have pair := Bool.and_eq_true_iff.mp tree
    have chosen : branch b=true := by cases b <;> first | exact pair.1 | exact pair.2
    have moveNext : move t q (bit y t)=some r := by rw [same_bit y n t next,active]
    change (if cap<weight n t+b.toNat then true else
      match move t q (bit y t) with
      | none => true
      | some r => rejects cap k (t+1) r y (weight n t+b.toNat))=true at chosen
    rw [if_neg (by omega),moveNext,count] at chosen
    exact ih (t+1) r y next chosen (by rwa [show t+1+k=t+(k+1) by omega]) tail

theorem population_obstruction (cap K : Nat) (certificate : rejects cap K 0 10 0 0=true)
    (n m : Nat) (room : K≤2*m) (limit : weight n K≤cap) : ¬GE2 n m := by
  intro valid
  have p : Prefix 0 n 0 := ⟨by decide,fun _ hj => by omega⟩
  exact rejects_sound cap K 0 10 0 n p certificate (by simpa only [Nat.zero_add] using limit)
    (ge2_continues n m K valid room)

#print axioms ge2_continues
#print axioms extend_prefix
#print axioms same_bit
#print axioms rejects_sound
#print axioms population_obstruction
end W51.WallMassSearch
