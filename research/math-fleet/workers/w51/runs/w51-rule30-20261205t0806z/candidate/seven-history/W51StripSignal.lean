import W51WideStrip

/-! Two equal-duration strip paths with a common starting and ending
row can be concatenated in any order. If their east bits differ at one
internal white phase, an arbitrary binary signal is realized there.
The block-coding method and its extension obstruction already appear for
an eight-white clock in Rule30PrizeKit's Rule30EasternRealizability
(7523eff8, blob add46903). The four companion files treat the specific
two-, three-, four-, and five-white clocks of periods 23, 47, 81, and 138. -/
namespace W51.StripSignal

structure Blocks where
  n : Nat
  length : Nat
  period : Nat
  offset : Nat
  word : Nat
  initial : Nat
  rows : Bool → Nat
  exterior : Bool → Nat

def value (d : Blocks) (b : Bool) (j : Nat) : Nat :=
  (d.rows b >>> ((d.n+1)*j))%2^(d.n+1)

def color (d : Blocks) (t : Nat) : Bool := d.word.testBit (t%d.period)

def atTime (d : Blocks) (signal : Nat → Bool) (t : Nat) : Nat :=
  value d (signal (t/d.length)) (t%d.length)

def boundary (d : Blocks) (signal : Nat → Bool) (t : Nat) : Bool :=
  (d.exterior (signal (t/d.length))).testBit (t%d.length)

structure Checked (d : Blocks) : Prop where
  length_pos : 0<d.length
  divides : d.period ∣ d.length
  at_lt : d.offset<d.length
  starts : ∀ b, value d b 0=d.initial
  ends : ∀ b, value d b d.length=d.initial
  moves : ∀ b, ∀ j : Fin d.length,
    value d b (j.val+1)=W51.WideStrip.next d.n (color d j.val)
      ((d.exterior b).testBit j.val) (value d b j.val)
  white : color d d.offset=false
  reads : ∀ b, (value d b d.offset).testBit 0=b

theorem within (d : Blocks) (signal : Nat → Bool) (q i : Nat) (positive : 0<d.length)
    (inside : i<d.length) :
    atTime d signal (d.length*q+i)=value d (signal q) i ∧
    boundary d signal (d.length*q+i)=(d.exterior (signal q)).testBit i := by
  simp [atTime,boundary,Nat.mul_add_div positive,Nat.div_eq_of_lt inside,Nat.mod_eq_of_lt inside]

theorem driven (d : Blocks) (ok : Checked d) (q i : Nat) :
    color d (d.length*q+i)=color d i := by
  obtain ⟨m,h⟩ := ok.divides
  simp only [color,h,Nat.mul_assoc,Nat.mul_add_mod_self_left]

theorem realizes (d : Blocks) (ok : Checked d) (signal : Nat → Bool) :
    (∀ t, atTime d signal (t+1)=W51.WideStrip.next d.n (color d t)
      (boundary d signal t) (atTime d signal t)) ∧
    (∀ q, color d (d.length*q+d.offset)=false ∧
      (atTime d signal (d.length*q+d.offset)).testBit 0=signal q) := by
  constructor
  · intro t
    let q := t/d.length
    let i := t%d.length
    have inside : i<d.length := Nat.mod_lt _ ok.length_pos
    have decompose : d.length*q+i=t := Nat.div_add_mod t d.length
    have initial := within d signal q i ok.length_pos inside
    have nextrow : atTime d signal (d.length*q+i+1)=value d (signal q) (i+1) := by
      by_cases more : i+1<d.length
      · rw [Nat.add_assoc]
        exact (within d signal q (i+1) ok.length_pos more).1
      · have last : i+1=d.length := by omega
        have step : d.length*q+i+1=d.length*(q+1)+0 := by rw [Nat.mul_succ]; omega
        rw [step,(within d signal (q+1) 0 ok.length_pos ok.length_pos).1,last,
          ok.starts,ok.ends]
    rw [←decompose,nextrow,driven d ok,initial.1,initial.2]
    exact ok.moves (signal q) ⟨i,inside⟩
  · intro q
    rw [driven d ok,(within d signal q d.offset ok.length_pos ok.at_lt).1]
    exact ⟨ok.white,ok.reads (signal q)⟩

/-- At a black boundary cell its next value must complement its western
neighbor, independently of the next eastern cell. -/
def Blocked (d : Blocks) (b : Bool) (j : Nat) : Prop :=
  (d.exterior b).testBit j=true ∧
  (d.exterior b).testBit (j+1) ≠ !((value d b j).testBit d.n)

instance (d : Blocks) (b : Bool) (j : Nat) : Decidable (Blocked d b j) := by
  unfold Blocked
  infer_instance

theorem no_next_column (d : Blocks) (b : Bool) (j : Nat) (bad : Blocked d b j)
    (far : Bool) :
    (d.exterior b).testBit (j+1)≠xor ((value d b j).testBit d.n)
      ((d.exterior b).testBit j || far) := by
  rw [bad.1,Bool.true_or]
  cases cell : (value d b j).testBit d.n <;> simpa [cell] using bad.2

#print axioms no_next_column

def EventuallyPeriodic (f : Nat → Bool) : Prop :=
  ∃ T P, 0<P ∧ ∀ t, T≤t → f (t+P)=f t

def masked (d : Blocks) (signal : Nat → Bool) (t : Nat) : Bool :=
  color d t || (atTime d signal t).testBit 0

theorem preserves_aperiodicity (d : Blocks) (ok : Checked d) (signal : Nat → Bool)
    (aperiodic : ¬EventuallyPeriodic signal) : ¬EventuallyPeriodic (masked d signal) := by
  rintro ⟨T,P,positive,clock⟩
  apply aperiodic
  refine ⟨T,P,positive,?_⟩
  intro q late
  let u := d.length*q+d.offset
  have after : T≤u := by
    have above := Nat.le_mul_of_pos_left q ok.length_pos
    dsimp only [u]
    omega
  have many (k : Nat) : masked d signal (u+P*k)=masked d signal u := by
    induction k with
    | zero => simp
    | succ k prior =>
      rw [Nat.mul_succ,←Nat.add_assoc,clock _ (by omega)]
      exact prior
  have observed (j : Nat) : masked d signal (d.length*j+d.offset)=signal j := by
    obtain ⟨off,read⟩ := (realizes d ok signal).2 j
    simp only [masked,off,Bool.false_or,read]
  have shift : d.length*(q+P)+d.offset=u+P*d.length := by
    dsimp only [u]
    rw [Nat.mul_add,Nat.mul_comm P d.length]
    omega
  calc
    signal (q+P) = masked d signal (d.length*(q+P)+d.offset) := (observed _).symm
    _ = masked d signal (u+P*d.length) := congrArg (masked d signal) shift
    _ = masked d signal u := many d.length
    _ = signal q := observed q

/-- Black at the positive powers of two, white everywhere else. -/
noncomputable def powers (n : Nat) : Bool := by
  classical
  exact decide (∃ k : Nat, n=2^k)

theorem powers_aperiodic : ¬EventuallyPeriodic powers := by
  classical
  rintro ⟨T,P,pos,per⟩
  let k := T+P
  have large : k<2^k := Nat.lt_two_pow_self
  have on : powers (2^k)=true := by
    simpa only [powers,decide_eq_true_eq] using (show ∃ j : Nat, 2^k=2^j from ⟨k,rfl⟩)
  have repeated : powers (2^k+P)=true := (per (2^k) (by dsimp only [k] at *; omega)).trans on
  obtain ⟨j,eq⟩ : ∃ j : Nat, 2^k+P=2^j := by
    simpa only [powers,decide_eq_true_eq] using repeated
  by_cases small : j≤k
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) small
    omega
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
    rw [Nat.pow_succ] at bound
    have gap : P<2^k := by dsimp only [k] at *; omega
    omega

#print axioms preserves_aperiodicity
#print axioms powers_aperiodic

#print axioms within
#print axioms driven
#print axioms realizes
end W51.StripSignal
