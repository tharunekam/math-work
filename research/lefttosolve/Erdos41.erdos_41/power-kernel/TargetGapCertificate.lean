module
prelude
public import Init

@[expose] public section
namespace Erdos41.TargetGapCertificate

structure Config where
  numerator : Nat
  denominator : Nat
  perSign : Option Nat
  deriving Repr, DecidableEq

structure State where
  remaining : Nat
  gap : Nat
  value : Int
  positive : Nat
  negative : Nat
  lastPlus : Bool
  deriving Repr, DecidableEq

def margin (c : Config) (s : State) : Nat :=
  c.denominator*s.value.natAbs-c.numerator*3^s.gap

def opposite (c : Config) (s : State) : Nat :=
  match c.perSign with
  | none => s.remaining
  | some k => if 0<s.value then k-s.negative else k-s.positive

def far (c : Config) (s : State) (e : Nat) : Bool :=
  decide (opposite c s * 2^e * c.denominator ≤ margin c s * 3^(e-s.gap))

def allowed (c : Config) (s : State) (e : Nat) (plus : Bool) : Bool :=
  match c.perSign with
  | none => true
  | some k =>
    (if plus then decide (s.positive<k) else decide (s.negative<k)) &&
      (decide (s.gap<e) || (s.lastPlus==plus))

def next (s : State) (e : Nat) (plus : Bool) : State :=
  ⟨s.remaining-1,e,s.value * ((3^(e-s.gap) : Nat) : Int) +
    (if plus then ((2^e : Nat) : Int) else -((2^e : Nat) : Int)),
   s.positive+(if plus then 1 else 0),s.negative+(if plus then 0 else 1),plus⟩

def envelope (c : Config) (s : State) (stop : Nat) (children : List State) : Bool :=
  decide (0<margin c s) &&
    (decide (s.remaining=0) ||
      (decide (s.gap≤stop) && far c s stop &&
      (List.range (stop-s.gap)).all (fun d =>
        let e := s.gap+d
        far c s e || [false,true].all (fun sign =>
          !(allowed c s e sign) || decide ((next s e sign).value=0) ||
          decide (next s e sign ∈ children)))))

/-- Every nonterminal branch outside the dominance region goes to its
own certified child, unless its raw partial sum has just vanished. -/
inductive Certified (c : Config) : State → Prop
  | node (s : State) (stop : Nat) (children : List State)
      (arithmetic : envelope c s stop children=true)
      (descendants : ∀ t∈children, Certified c t) : Certified c s

theorem far_persists (c : Config) (s : State) (e d : Nat)
    (base : s.gap≤e) (after : e≤d) (done : far c s e=true) : far c s d=true := by
  simp only [far,decide_eq_true_eq] at done ⊢
  induction d with
  | zero =>
    have e0 : e=0 := by omega
    subst e
    exact done
  | succ d ih =>
    by_cases endAt : e=d+1
    · subst e; exact done
    have step := ih (by omega)
    have eq : d+1-s.gap=(d-s.gap)+1 := by omega
    rw [eq,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (opposite c s*2^d*c.denominator)*2 := by ac_rfl
      _ ≤ (margin c s*3^(d-s.gap))*2 := Nat.mul_le_mul_right 2 step
      _ ≤ (margin c s*3^(d-s.gap))*3 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by ac_rfl

theorem margin_positive {c : Config} {s : State} (h : Certified c s) :
    0<margin c s := by
  cases h with
  | node _ _ _ checked _ => exact of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1

/-- Beyond the finite table's stopping gap the exact arithmetic dominance
condition is monotone. This step theorem therefore treats all natural gaps. -/
theorem follow {c : Config} {s : State} (h : Certified c s) (e : Nat) (plus : Bool)
    (remaining : 0<s.remaining) (ord : s.gap≤e) (near : far c s e=false)
    (legal : allowed c s e plus=true) (nonzero : (next s e plus).value≠0) :
    Certified c (next s e plus) := by
  cases h with
  | node _ stop children checked descendants =>
    simp only [envelope,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      List.all_eq_true] at checked
    rcases checked.2 with exhausted|⟨⟨after,done⟩,gaps⟩
    · omega
    have lt : e<stop := by
      by_cases small : e<stop
      · exact small
      · have bad := far_persists c s stop e after (by omega) done
        simp [near] at bad
    have mem : e-s.gap∈List.range (stop-s.gap) := List.mem_range.mpr (by omega)
    have branch := gaps (e-s.gap) mem
    have back : s.gap+(e-s.gap)=e := by omega
    rw [back] at branch
    rcases branch with ended|options
    · simp [near] at ended
    have acceptance := options plus (by cases plus <;> simp)
    rcases acceptance with (forbidden|zero)|inList
    · simp [legal] at forbidden
    · contradiction
    · exact descendants _ inList

end Erdos41.TargetGapCertificate
#print axioms Erdos41.TargetGapCertificate.follow
