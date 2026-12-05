module

prelude
public import DecimalBinaryClasses
public import DecimalQuinaryClasses
import Init.Data.Nat.Mod
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

public section
namespace A154258.Decimal

private theorem translated_five_power (k a z u : Nat) (hu : u%5≠0) :
    ∃ j, (a+j*u)%(5^k)=z%(5^k) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    let d := 5^k
    let x := a+i*u
    have hd : 0<d := Nat.pow_pos (by decide)
    obtain ⟨j,hj⟩ := quinary_translate_digit (x/d) (z/d) u hu
    refine ⟨i+d*j,?_⟩
    have eq : a+(i+d*j)*u=x+d*(j*u) := by dsimp [x]; grind
    rw [eq,Nat.pow_succ]
    change (x+d*(j*u))%(d*5)=z%(d*5)
    calc
      _ = (x+d*(j*u))%d+d*((x+d*(j*u))/d%5) := Nat.mod_mul
      _ = z%d+d*(z/d%5) := by
        rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hd,hj]
        exact congrArg (fun a => a+d*(z/d%5)) hi
      _ = _ := Nat.mod_mul.symm

private theorem unit_three_times_pow_two (k : Nat) : (3*2^k)%5≠0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

private theorem repeat_period (f : Nat → Nat) (M L : Nat)
    (step : ∀ n, f (n+L)%M=f n%M) (n j : Nat) : f (n+j*L)%M=f n%M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc n (j*L) L,step,ih]

private theorem index_congruence (f : Nat → Nat) (M L : Nat)
    (step : ∀ n, f (n+L)%M=f n%M) (a b : Nat) (h : a%L=b%L) :
    f a%M=f b%M := by
  have expand (x : Nat) : x%L+(x/L)*L=x := by
    simpa only [Nat.mul_comm (x/L) L] using Nat.mod_add_div x L
  have ha := repeat_period f M L step (a%L) (a/L)
  have hb := repeat_period f M L step (b%L) (b/L)
  rw [expand a] at ha
  rw [expand b] at hb
  exact ha.trans ((congrArg (fun i => f i%M) h).trans hb.symm)

private theorem first_binary_period (k n : Nat) :
    (fibPair (n+6*2^k)).1%(4*2^k)=(fibPair n).1%(4*2^k) := by
  obtain ⟨a,b,h⟩ := binary_block_coefficients k
  rw [h]
  let x := (fibPair n).1
  let y := (fibPair n).2
  have e : (1+4*2^k+8*2^k*a)*x+(8*2^k*b)*y =
      x+(4*2^k)*((1+2*a)*x+2*b*y) := by grind
  change ((1+4*2^k+8*2^k*a)*x+(8*2^k*b)*y)%(4*2^k)=x%(4*2^k)
  rw [e,Nat.add_mul_mod_self_left]

private theorem first_quinary_period (k n : Nat) :
    (fibPair (n+20*5^k)).1%(5*5^k)=(fibPair n).1%(5*5^k) := by
  obtain ⟨a,b,h⟩ := quinary_block_coefficients k
  rw [h]
  let x := (fibPair n).1
  let y := (fibPair n).2
  have e : (1+5*5^k+25*5^k*a)*x+(15*5^k+25*5^k*b)*y =
      x+(5*5^k)*((1+5*a)*x+(3+5*b)*y) := by grind
  change ((1+5*5^k+25*5^k*a)*x+(15*5^k+25*5^k*b)*y)%(5*5^k)=x%(5*5^k)
  rw [e,Nat.add_mul_mod_self_left]

/-- Every odd binary residue and every independently specified quinary
residue occur at a common Fibonacci index. Taking both targets equal
gives the odd residue classes of every modulus 2^a 5^b. -/
theorem binary_quinary_residues (a b v w : Nat) (hv : v%2=1) :
    ∃ n, (fibPair n).1%(4*2^a)=v%(4*2^a) ∧ (fibPair n).1%(5*5^b)=w%(5*5^b) := by
  obtain ⟨i,hi⟩ := every_odd_binary_residue a v hv
  obtain ⟨t,ht4,ht⟩ := every_quinary_residue_with_index b w i
  let u := 3*2^a
  let e := 5*5^b
  obtain ⟨j,hj⟩ := translated_five_power (b+1) (i/4) (t/4) u (unit_three_times_pow_two a)
  have eqpow : 5^(b+1)=e := by simp [e,Nat.pow_succ,Nat.mul_comm]
  rw [eqpow] at hj
  let n := i+4*(j*u)
  refine ⟨n,?_,?_⟩
  · have eq : n=i+(2*j)*(6*2^a) := by dsimp [n,u]; grind
    rw [eq]
    exact (repeat_period (fun x => (fibPair x).1) (4*2^a) (6*2^a)
      (first_binary_period a) i (2*j)).trans hi
  · have eqperiod : 20*5^b=4*e := by dsimp [e]; omega
    have congr : n%(20*5^b)=t%(20*5^b) := by
      rw [eqperiod]
      calc
        n%(4*e) = n%4+4*(n/4%e) := Nat.mod_mul
        _ = t%4+4*(t/4%e) := by
          dsimp [n]
          rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),hj,ht4]
        _ = t%(4*e) := Nat.mod_mul.symm
    exact (index_congruence (fun x => (fibPair x).1) (5*5^b) (20*5^b)
      (first_quinary_period b) n t congr).trans ht

end A154258.Decimal

#print axioms A154258.Decimal.binary_quinary_residues
