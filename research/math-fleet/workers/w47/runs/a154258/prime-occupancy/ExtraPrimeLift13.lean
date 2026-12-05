module

prelude
public import ExtraPrimeSeeds
public import ExtraPrimeHensel
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.Nat.Mod
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Decimal

def thirteenDerivative (n : Nat) : Nat := 15109*(fibPair n).1+24447*(fibPair n).2

private theorem derivative_mod (n : Nat) :
    thirteenDerivative n%13=(3*(fibPair n).1+7*(fibPair n).2)%13 := by
  have h : thirteenDerivative n = 3*(fibPair n).1+7*(fibPair n).2+
      13*(1162*(fibPair n).1+1880*(fibPair n).2) := by
    dsimp [thirteenDerivative]
    grind
  rw [h,Nat.add_mul_mod_self_left]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem digit_table :
    (List.range 13).all (fun b =>
      (List.range 13).all (fun a =>
        (List.range 12).all (fun u =>
          (List.range 13).any (fun j => (a+j*(u+1))%13 == b)))) = true := by decide

private theorem translate_digit (a b u : Nat) (hu : u%13≠0) :
    ∃ j, j<13 ∧ (a+j*u)%13=b%13 := by
  have hb := List.all_eq_true.mp digit_table (b%13)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ha := List.all_eq_true.mp hb (a%13)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hu' : u%13<13 := Nat.mod_lt _ (by decide)
  have bound : u%13-1<12 := by omega
  have h := List.all_eq_true.mp ha (u%13-1) (List.mem_range.mpr bound)
  obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp h
  have hj' := List.mem_range.mp hj
  have unit : u%13-1+1=u%13 := by omega
  have eq : ((a%13)+j*(u%13))%13=b%13 := by simpa [unit] using ok
  refine ⟨j,hj',?_⟩
  calc
    (a+j*u)%13 = (a%13+(j*u)%13)%13 := Nat.add_mod _ _ _
    _ = ((a%13)+j*(u%13))%13 := by
      rw [Nat.mul_mod j u 13,Nat.mod_eq_of_lt hj']
      omega
    _ = b%13 := eq

private theorem single_block (k n : Nat) :
    ∃ a b : Nat,
      (fibPair (n+28*13^k)).1=(fibPair n).1+(13*13^k)*thirteenDerivative n+169*13^k*a ∧
      thirteenDerivative (n+28*13^k)=thirteenDerivative n+13*b := by
  obtain ⟨a,b,h⟩ := thirteen_fibonacci_block_lift k
  let x := (fibPair n).1
  let y := (fibPair n).2
  let u := a*x+b*y
  let v := a*y+b*(x+y)
  let D := 15109*x+24447*y
  let E := 15109*y+24447*(x+y)
  refine ⟨u,13^k*(15109*D+24447*E)+13*13^k*(15109*u+24447*v),?_⟩
  dsimp only [thirteenDerivative]
  rw [h]
  dsimp [actPair,u,v,D,E,x,y]
  constructor <;> grind

private theorem many_blocks (k n j : Nat) :
    ∃ a b : Nat,
      (fibPair (n+j*(28*13^k))).1=(fibPair n).1+(13*13^k)*(j*thirteenDerivative n)+169*13^k*a ∧
      thirteenDerivative (n+j*(28*13^k))=thirteenDerivative n+13*b := by
  induction j with
  | zero => exact ⟨0,0,by simp⟩
  | succ j ih =>
    obtain ⟨a,b,hx,hd⟩ := ih
    obtain ⟨u,v,hu,hv⟩ := single_block k (n+j*(28*13^k))
    have s : n+(j+1)*(28*13^k)=(n+j*(28*13^k))+28*13^k := by grind
    refine ⟨a+b+u,b+v,?_⟩
    rw [s,hu,hv,hx,hd]
    constructor <;> grind

private theorem sum_digit (k n C z : Nat)
    (hn : ((fibPair n).1+C)%(13*13^k)=z%(13*13^k))
    (hu : thirteenDerivative n%13≠0) :
    ∃ n', n'≤n+12*(28*13^k) ∧ n'%28=n%28 ∧ thirteenDerivative n'%13≠0 ∧
      ((fibPair n').1+C)%(13*(13*13^k))=z%(13*(13*13^k)) := by
  let d := 13*13^k
  let x := (fibPair n).1+C
  have hd : 0<d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨j,hjlt,hj⟩ := translate_digit (x/d) (z/d) (thirteenDerivative n) hu
  obtain ⟨a,b,ha,hb⟩ := many_blocks k n j
  refine ⟨n+j*(28*13^k),Nat.add_le_add_left (Nat.mul_le_mul_right _ (show j≤12 by omega)) n,?_,?_,?_⟩
  · rw [show j*(28*13^k)=28*(j*13^k) by grind,Nat.add_mul_mod_self_left]
  · rw [hb,Nat.add_mul_mod_self_left]
    exact hu
  · have form : (fibPair (n+j*(28*13^k))).1+C =
        x+d*(j*thirteenDerivative n)+(d*13)*a := by
      rw [ha]
      dsimp [x,d]
      grind
    change ((fibPair (n+j*(28*13^k))).1+C)%(13*d)=z%(13*d)
    rw [Nat.mul_comm 13 d,form,Nat.add_mul_mod_self_left]
    calc
      (x+d*(j*thirteenDerivative n))%(d*13) =
          (x+d*(j*thirteenDerivative n))%d+d*((x+d*(j*thirteenDerivative n))/d%13) := Nat.mod_mul
      _ = z%d+d*(z/d%13) := by
        rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hd,hj]
        exact congrArg (fun b => b+d*(z/d%13)) hn
      _ = z%(d*13) := Nat.mod_mul.symm

theorem thirteen_shifted_seed_lifts (k seed C z : Nat) (hs : seed<28)
    (h : ((fibPair seed).1+C)%13=z%13) (hu : thirteenDerivative seed%13≠0) :
    ∃ n, n<28*13^k ∧ n%28=seed%28 ∧ thirteenDerivative n%13≠0 ∧
      ((fibPair n).1+C)%(13*13^k)=z%(13*13^k) := by
  induction k with
  | zero => exact ⟨seed,by simpa using hs,rfl,hu,by simpa using h⟩
  | succ k ih =>
    obtain ⟨n,hnlt,hi,hd,hn⟩ := ih
    obtain ⟨m,hmle,hm,hv,hz⟩ := sum_digit k n C z hn hd
    have bound : m<28*13^(k+1) := by
      rw [Nat.pow_succ]
      omega
    exact ⟨m,bound,hm.trans hi,hv,by simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hz⟩

/-- Every residue modulo every positive power of 13 is a Fibonacci
number plus a Fibonacci square. The square index is at most 27, while
both index classes may be specified modulo four as in the local table. -/
theorem every_thirteen_power_is_covered (k z c d : Nat) (hc : c<2) (hd : d<4) :
    ∃ n t, n<28*13^k ∧ t<28 ∧ n%4=2*c ∧ t%4=d ∧
      ((fibPair n).1+(fibPair t).1^2)%(13*13^k)=z%(13*13^k) := by
  obtain ⟨s,t,hs,ht,hs4,ht4,hu,hz⟩ := thirteen_cover_with_unit c d (z%13) hc hd
    (Nat.mod_lt _ (by decide))
  have unit : thirteenDerivative s%13≠0 := by rwa [derivative_mod]
  obtain ⟨n,hnlt,hn,_,h⟩ := thirteen_shifted_seed_lifts k s ((fibPair t).1^2) z hs hz unit
  exact ⟨n,t,hnlt,ht,by omega,ht4,h⟩

end A154258.Decimal

#print axioms A154258.Decimal.thirteen_shifted_seed_lifts
#print axioms A154258.Decimal.every_thirteen_power_is_covered
