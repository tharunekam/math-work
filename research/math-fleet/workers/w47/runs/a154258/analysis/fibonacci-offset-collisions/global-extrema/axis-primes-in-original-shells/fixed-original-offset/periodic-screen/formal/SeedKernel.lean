import AxisDoubling

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling

def binaryValue : List Bool → ℕ
  | [] => 0
  | false::bs => 2*binaryValue bs
  | true::bs => 2*binaryValue bs+1

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => if n=0 then [] else decide (n%2=1)::digits k (n/2)

theorem digits_value {k n : ℕ} (small : n < 2^k) : binaryValue (digits k n)=n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simpa only [pow_zero, Nat.lt_one_iff] using small
    subst n
    rfl
  | succ k ih =>
    have sm : n/2 < 2^k := by rw [pow_succ] at small; omega
    by_cases z : n=0
    · simp [digits,z,binaryValue]
    · by_cases o : n%2=1
      · simp only [digits,if_neg z,o,decide_true,binaryValue,ih sm]
        omega
      · simp only [digits,if_neg z,decide_eq_false o,binaryValue,ih sm]
        omega

def modularPair (R : Type*) [CommRing R] : List Bool → R × R
  | [] => (0,1)
  | b::bs =>
    let w := modularPair R bs
    let x := w.1*(2*w.2-w.1)
    let y := w.2^2+w.1^2
    if b then (y,x+y) else (x,y)

theorem double0 (R : Type*) [CommRing R] (n : ℕ) :
    fibR R (2*n)=fibR R n*(2*fibR R (n+1)-fibR R n) := by
  have h := Nat.fib_mono (Nat.le_succ n)
  have safe : Nat.fib n ≤ 2*Nat.fib (n+1) := by omega
  simp [fibR,Nat.fib_two_mul,Nat.cast_sub safe]

theorem double1 (R : Type*) [CommRing R] (n : ℕ) :
    fibR R (2*n+1)=(fibR R (n+1))^2+(fibR R n)^2 := by
  simp [fibR,Nat.fib_two_mul_add_one]

theorem modularPair_correct (R : Type*) [CommRing R] (bs : List Bool) :
    modularPair R bs=(fibR R (binaryValue bs),fibR R (binaryValue bs+1)) := by
  induction bs with
  | nil => simp [modularPair,binaryValue,fibR_zero,fibR_one]
  | cons b bs ih =>
    cases b with
    | false => simp only [modularPair,ih,binaryValue,Bool.false_eq_true,if_false,double0,double1]
    | true =>
      simp only [modularPair,ih,binaryValue,if_true]
      rw [show 2*binaryValue bs+1+1=2*binaryValue bs+2 by omega,
        fibR_step R (2*binaryValue bs),double0,double1]

def fastPair (q n : ℕ) : ZMod q × ZMod q := modularPair (ZMod q) (digits 25 n)

theorem fastPair_correct (q n : ℕ) (small : n < 2^25) :
    fastPair q n=(fibR (ZMod q) n,fibR (ZMod q) (n+1)) := by
  rw [fastPair,modularPair_correct,digits_value small]

structure Gate where
  q : ℕ
  m2 : ℕ
  period : ℕ
deriving DecidableEq, Repr

def Gate.Valid (g : Gate) : Prop :=
  0 < g.period ∧ g.period < 2^25 ∧ fastPair g.q g.period=(0,1)

instance (g : Gate) : Decidable g.Valid := by unfold Gate.Valid; infer_instance

theorem Gate.reduce (g : Gate) (good : g.Valid) (n : ℕ) :
    fibR (ZMod g.q) n=(fastPair g.q (n%g.period)).1 := by
  obtain ⟨pos,small,c⟩ := good
  rw [fastPair_correct _ _ small] at c
  have h0 := congrArg Prod.fst c
  have h1 := congrArg Prod.snd c
  have cycle (j : ℕ) : fibR (ZMod g.q) (j+g.period)=fibR (ZMod g.q) j := by
    have res := (shift_scalar g.period (1:ZMod g.q) h0 h1 j).1
    simpa only [Nat.add_comm j g.period, one_mul] using res
  rw [period_reduce (fibR (ZMod g.q)) g.period cycle n,
    fastPair_correct _ _ (lt_trans (Nat.mod_lt _ pos) small)]

def Gate.term (g : Gate) (squared : Bool) (v : ZMod g.q) : ZMod g.q :=
  if squared then (g.m2:ZMod g.q)+9-v^2 else (g.m2:ZMod g.q)+2-v

def Gate.admits (g : Gate) (squared : Bool) (n : ℕ) : Prop :=
  g.term squared (fibR (ZMod g.q) n) ≠ 0

def Gate.accepts (g : Gate) (squared : Bool) (r : ℕ) : Bool :=
  decide (g.term squared (fastPair g.q (r%g.period)).1 ≠ 0)

theorem Gate.accepts_of_admits (g : Gate) (good : g.Valid) (sq : Bool)
    (n U : ℕ) (dv : g.period∣U) (allowed : g.admits sq n) :
    g.accepts sq (n%U)=true := by
  unfold Gate.accepts
  apply decide_eq_true
  rw [Nat.mod_mod_of_dvd n dv,← g.reduce good n]
  exact allowed

def liftIndices (D e : ℕ) (old : List ℕ) : List ℕ :=
  (List.range e).flatMap (fun j => old.map (fun r=>r+D*j))

theorem residue_in_lifts {D e n : ℕ} {old : List ℕ} (hd : 0 < D) (he : 0 < e)
    (prev : n%D∈old) : n%(D*e)∈liftIndices D e old := by
  let r := n%(D*e)
  have bound : r < D*e := Nat.mod_lt _ (Nat.mul_pos hd he)
  have jbound : r/D < e := (Nat.div_lt_iff_lt_mul hd).2 (by simpa only [Nat.mul_comm e D] using bound)
  have residue : r%D=n%D := Nat.mod_mod_of_dvd n (dvd_mul_right D e)
  apply List.mem_flatMap.mpr
  refine ⟨r/D,List.mem_range.mpr jbound,?_⟩
  apply List.mem_map.mpr
  refine ⟨n%D,prev,?_⟩
  change n%D+D*(r/D)=r
  rw [←residue,Nat.mod_add_div]

theorem filtered_step {D e n : ℕ} {old next : List ℕ} (hd : 0 < D) (he : 0 < e)
    (g : Gate) (good : g.Valid) (dv : g.period ∣ D*e) (sq : Bool)
    (checked : (liftIndices D e old).filter (g.accepts sq)=next)
    (prev : n%D∈old) (allowed : g.admits sq n) : n%(D*e)∈next := by
  rw [←checked]
  exact List.mem_filter.mpr ⟨residue_in_lifts hd he prev,g.accepts_of_admits good sq n _ dv allowed⟩

#print axioms modularPair_correct
#print axioms filtered_step
end A154258.AxisDoubling
