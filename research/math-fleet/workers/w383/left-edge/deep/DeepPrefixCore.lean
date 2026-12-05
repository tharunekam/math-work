import PackedOrbit

namespace Rule30DeepPrefix

open Rule30Packed

def iterate (W : Nat) : Nat → Nat → Nat
  | 0,x => x
  | t+1,x => iterate W t (next x % 2^W)

theorem iterate_add (W m n x : Nat) :
    iterate W (m+n) x=iterate W n (iterate W m x) := by
  induction m generalizing x with
  | zero => simp [iterate]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih _

def bounded (W t : Nat) := iterate W t 1

theorem link {W t s a b : Nat} (old : bounded W t=a) (step : iterate W s a=b) :
    bounded W (t+s)=b := by
  unfold bounded at old ⊢
  rw [iterate_add,old,step]

theorem after_cycle {W T P : Nat} (cycle : bounded W (T+P)=bounded W T)
    (k : Nat) : bounded W (T+k+P)=bounded W (T+k) := by
  have eq : T+k+P=(T+P)+k := by omega
  unfold bounded at cycle ⊢
  rw [eq,iterate_add W (T+P) k,iterate_add W T k,cycle]

theorem phase {W T P a : Nat} (cycle : bounded W (T+P)=bounded W T)
    (lo : T≤a) : bounded W a=bounded W (T+(a-T)%P) := by
  let k := (a-T)%P
  have many (d : Nat) : bounded W (T+k+P*d)=bounded W (T+k) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ,show T+k+(P*d+P)=T+(k+P*d)+P by omega,
        after_cycle cycle (k+P*d),show T+(k+P*d)=T+k+P*d by omega,ih]
  have e := Nat.mod_add_div (a-T) P
  have eq : a=T+k+P*((a-T)/P) := by dsimp [k]; omega
  calc
    bounded W a = bounded W (T+k+P*((a-T)/P)) := congrArg (bounded W) eq
    _ = bounded W (T+(a-T)%P) := many ((a-T)/P)

end Rule30DeepPrefix
#print axioms Rule30DeepPrefix.iterate_add
#print axioms Rule30DeepPrefix.link
#print axioms Rule30DeepPrefix.after_cycle
#print axioms Rule30DeepPrefix.phase
