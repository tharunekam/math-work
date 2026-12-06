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
  | zero => exact ⟨0,by simp [Nat.mod_one]⟩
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

private theorem representative_in_interval (L target start : Nat) (hL : 0<L) :
    ∃ n, start≤n ∧ n<start+L ∧ n%L=target%L := by
  have ht := Nat.mod_lt target hL
  have hs := Nat.mod_lt start hL
  have hd := Nat.mod_add_div start L
  rcases Nat.lt_or_ge (target%L) (start%L) with h | h
  · refine ⟨target%L+L*(start/L+1),?_,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [Nat.mul_succ]
      omega
    · simp only [Nat.add_mul_mod_self_left,Nat.mod_mod]
  · refine ⟨target%L+L*(start/L),by omega,by omega,?_⟩
    simp only [Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem binary_residue_in_window (a v start : Nat) (hv : v%2=1) :
    ∃ n, start≤n ∧ n<start+6*2^a ∧ (fibPair n).1%(4*2^a)=v%(4*2^a) := by
  obtain ⟨i,hi⟩ := every_odd_binary_residue a v hv
  have hp : 0<6*2^a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨n,lo,up,hn⟩ := representative_in_interval _ i start hp
  exact ⟨n,lo,up,(index_congruence (fun x => (fibPair x).1) _ _ (first_binary_period a) n i hn).trans hi⟩

theorem quinary_residue_in_window (b w start : Nat) :
    ∃ n, start≤n ∧ n<start+20*5^b ∧ (fibPair n).1%(5*5^b)=w%(5*5^b) := by
  obtain ⟨i,_,hi⟩ := every_quinary_residue_with_index b w 0
  have hp : 0<20*5^b := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨n,lo,up,hn⟩ := representative_in_interval _ i start hp
  exact ⟨n,lo,up,(index_congruence (fun x => (fibPair x).1) _ _ (first_quinary_period b) n i hn).trans hi⟩

/-- The independent residues recur in every complete common-period block,
including blocks with an arbitrary left endpoint. -/
theorem binary_quinary_residues_in_window (a b v w start : Nat) (hv : v%2=1) :
    ∃ n, start≤n ∧ n<start+60*2^a*5^b ∧
      (fibPair n).1%(4*2^a)=v%(4*2^a) ∧ (fibPair n).1%(5*5^b)=w%(5*5^b) := by
  let L := 60*2^a*5^b
  have hL : 0<L := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))
  obtain ⟨i,hi,ht⟩ := binary_quinary_residues a b v w hv
  obtain ⟨n,lo,up,hn⟩ := representative_in_interval L i start hL
  have hb (x : Nat) : (fibPair (x+L)).1%(4*2^a)=(fibPair x).1%(4*2^a) := by
    have he : L=(10*5^b)*(6*2^a) := by dsimp [L]; grind
    rw [he]
    exact repeat_period (fun x => (fibPair x).1) _ _ (first_binary_period a) x (10*5^b)
  have hq (x : Nat) : (fibPair (x+L)).1%(5*5^b)=(fibPair x).1%(5*5^b) := by
    have he : L=(3*2^a)*(20*5^b) := by dsimp [L]; grind
    rw [he]
    exact repeat_period (fun x => (fibPair x).1) _ _ (first_quinary_period b) x (3*2^a)
  exact ⟨n,lo,up,(index_congruence (fun x => (fibPair x).1) _ _ hb n i hn).trans hi,
    (index_congruence (fun x => (fibPair x).1) _ _ hq n i hn).trans ht⟩

end A154258.Decimal

#print axioms A154258.Decimal.binary_quinary_residues

#print axioms A154258.Decimal.binary_quinary_residues_in_window
