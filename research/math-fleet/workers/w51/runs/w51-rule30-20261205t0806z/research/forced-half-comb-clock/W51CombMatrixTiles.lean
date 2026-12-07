import W51CombFront

/-! A bit position in a time bitmap is one physical tick. The numerical verifier
checks complete Boolean wave equations simultaneously, using only Nat bit operations. -/
namespace W51.CombMatrix
open W51.CanonicalComb W51.Rule30Line

def cap (n : Nat) := 1 <<< n

theorem cap_eq (n : Nat) : cap n=2^n := by
  unfold cap
  rw [Nat.shiftLeft_eq,Nat.one_mul]

def Tiled (period step bits pattern : Nat) : Prop :=
  bits % cap step = pattern ∧ (bits >>> step) % cap (period-step) = bits % cap (period-step)

instance (P d b a : Nat) : Decidable (Tiled P d b a) := by unfold Tiled;infer_instance

theorem tiled_bit {P d bits pattern : Nat} (positive : 0<d) (tile : Tiled P d bits pattern)
    (t : Nat) (bound : t<P) : bits.testBit t=pattern.testBit (t%d) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases early : t<d
    · have e := congrArg (fun n : Nat => n.testBit t) tile.1
      simpa only [cap_eq,Nat.testBit_mod_two_pow,decide_eq_true early,Bool.true_and,Nat.mod_eq_of_lt early] using e
    · let k := t-d
      have idx : t=d+k := by dsimp [k];omega
      have inside : k<P-d := by dsimp [k];omega
      have e := congrArg (fun n : Nat => n.testBit k) tile.2
      simp only [cap_eq,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,Nat.testBit_shiftRight] at e
      have rec := ih k (by dsimp [k];omega) (by omega)
      have same : t%d=k%d := by rw [idx,Nat.add_mod];simp
      exact (congrArg (fun z : Nat => bits.testBit z) idx).trans
        (e.trans (rec.trans (congrArg (fun z : Nat => pattern.testBit z) same.symm)))

def Wave (P cell near older : Nat) (initial : Bool) : Prop :=
  cell < cap P ∧ cell.testBit 0 = initial ∧
    (((cell ||| (initial.toNat <<< P)) >>> 1) % cap P) = (cell ^^^ (near ||| older)) % cap P

instance (P cell a b : Nat) (z : Bool) : Decidable (Wave P cell a b z) := by
  unfold Wave
  infer_instance

private theorem bool_bit (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> decide

theorem wave_bit {P c a b : Nat} {z : Bool} (hp : 0<P) (wave : Wave P c a b z)
    (t : Nat) (bound : t<P) :
    c.testBit ((t+1)%P) = rule (c.testBit t) (a.testBit t) (b.testBit t) := by
  have e := congrArg (fun x : Nat => x.testBit t) wave.2.2
  simp only [cap_eq,Nat.testBit_mod_two_pow,decide_eq_true bound,Bool.true_and,Nat.testBit_shiftRight,
    Nat.testBit_xor,Nat.testBit_or,show 1+t=t+1 by omega,Nat.testBit_shiftLeft] at e
  have xor_rule (x y z : Bool) : (x ^^ (y || z)) = rule x y z := by cases x <;> cases y <;> cases z <;> rfl
  by_cases endpt : t+1=P
  · have noHigh : c.testBit P=false := Nat.testBit_lt_two_pow (by simpa only [cap_eq] using wave.1)
    simpa only [endpt,Nat.mod_self,Nat.sub_self,Nat.le_refl,decide_true,Bool.true_and,
      noHigh,Bool.false_or,bool_bit,wave.2.1,xor_rule] using e
  · have before : t+1<P := by omega
    simpa only [Nat.mod_eq_of_lt before,decide_eq_false (show ¬P≤t+1 by omega),Bool.false_and,
      Bool.or_false,xor_rule] using e

structure Tape where
  period : Nat
  width : Nat
  initial : Nat
  gate1 : Nat
  gate2 : Nat
  odd : Nat
  even : Nat
  cuts : Nat
  cells : List Nat

def col (m : Tape) (j : Nat) := m.cells.getD j 0

private def near (m : Tape) : Nat → Nat
  | 0 => m.gate1
  | j+1 => col m j

private def older (m : Tape) : Nat → Nat
  | 0 => m.gate2
  | 1 => m.gate1
  | j+2 => col m j

def gate1Pattern : Nat := 0xcf4a8a8
def gate2Pattern : Nat := 0xa8cf4a8

def Accepted (m : Tape) : Prop :=
  28≤m.period ∧ m.period%28=0 ∧ m.width=m.cells.length ∧
  Tiled m.period 28 m.gate1 gate1Pattern ∧ Tiled m.period 28 m.gate2 gate2Pattern ∧
  Tiled m.period 2 m.odd 2 ∧ Tiled m.period 2 m.even 1 ∧ Tiled m.period 7 m.cuts 1 ∧
  ∀ j : Fin m.width, Wave m.period (col m j.val) (near m j.val) (older m j.val) (m.initial.testBit j.val)

instance (m : Tape) : Decidable (Accepted m) := by unfold Accepted;infer_instance

def view (m : Tape) (t j : Nat) := (col m j).testBit (t%m.period)

def sample (f : Nat → Nat → Bool) (t : Nat) (i : Int) :=
  if i= -2 then gateB t else if i= -1 then gateA t else f t i.toNat

def Front (width : Nat) (f : Nat → Nat → Bool) : Prop := ∀ t j, j<width →
  f (t+1) j = rule (f t j) (sample f t ((j:Int)-1)) (sample f t ((j:Int)-2))

private theorem gates_period (n t : Nat) (p4 : n%4=t%4) (p7 : n%7=t%7) :
    gateA n=gateA t ∧ gateB n=gateB t := by
  constructor
  · simp only [gateA,ether,p4,show (n:Int)%7=(t:Int)%7 by omega]
  · simp only [gateB,ether,p4,show ((n:Int)+1)%7=((t:Int)+1)%7 by omega]

private theorem gate_basis : ∀ t : Fin 28,
    gate1Pattern.testBit t.val=gateA t.val ∧ gate2Pattern.testBit t.val=gateB t.val := by decide +kernel

private theorem rem_period (P t : Nat) (periodic : P%28=0) : (t%P)%28=t%28 := by
  apply Nat.mod_mod_of_dvd
  exact Nat.dvd_of_mod_eq_zero periodic

private theorem gate_reads (m : Tape) (ok : Accepted m) (t : Nat) :
    m.gate1.testBit (t%m.period)=gateA t ∧ m.gate2.testBit (t%m.period)=gateB t := by
  have hp : 0<m.period := by have ge:=ok.1;omega
  have mod := rem_period m.period t ok.2.1
  have small := Nat.mod_lt t hp
  have b := gate_basis ⟨t%28,by omega⟩
  have g := gates_period (t%28) t (by omega) (by omega)
  constructor
  · rw [tiled_bit (by decide) ok.2.2.2.1 _ small,mod]
    exact b.1.trans g.1
  · rw [tiled_bit (by decide) ok.2.2.2.2.1 _ small,mod]
    exact b.2.trans g.2

theorem view_front (m : Tape) (ok : Accepted m) : Front m.width (view m) := by
  intro t j bound
  have hp : 0<m.period := by have ge:=ok.1;omega
  have check := ok.2.2.2.2.2.2.2.2 ⟨j,bound⟩
  have h := wave_bit hp check (t%m.period) (Nat.mod_lt _ hp)
  have idx : (t%m.period+1)%m.period=(t+1)%m.period := by
    rw [Nat.add_mod_mod]
  rw [idx] at h
  have gates := gate_reads m ok t
  cases j with
  | zero => simpa only [view,near,older,sample,gates.1,gates.2] using h
  | succ j =>
    cases j with
    | zero => simpa only [view,near,older,sample,gates.1] using h
    | succ j =>
      have a : ((j+1+1:Nat):Int)-1=((j+1:Nat):Int) := by omega
      have b : ((j+1+1:Nat):Int)-2=(j:Int) := by omega
      have sample_nat (k : Nat) : sample (view m) t k=view m t k := by
        simp only [sample,if_neg (show (k:Int)≠ -2 by omega),if_neg (show (k:Int)≠ -1 by omega)]
      simpa only [view,near,older,a,b,sample_nat] using h

theorem view_zero (m : Tape) (ok : Accepted m) (j : Nat) (bound : j<m.width) :
    view m 0 j=m.initial.testBit j := by
  have w := ok.2.2.2.2.2.2.2.2 ⟨j,bound⟩
  simpa only [view,Nat.zero_mod] using w.2.1

#print axioms tiled_bit
#print axioms wave_bit
#print axioms view_front
#print axioms view_zero
end W51.CombMatrix
