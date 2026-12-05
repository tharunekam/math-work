module

prelude
public import DecimalQuinaryLift
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.Nat.Mod
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

public section
namespace A154258.Decimal

def quinaryDerivative (n : Nat) : Nat := (fibPair n).1+3*(fibPair n).2

/-- The derivative is a unit at every index, including indices beyond the first period. -/
theorem quinary_derivative_unit (n : Nat) : quinaryDerivative n % 5 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases e : fibPair n with
    | mk x y =>
      simp only [quinaryDerivative,e] at ih
      simp only [quinaryDerivative,fibPair,e]
      omega

private theorem finite_digit_table :
    (List.range 5).all (fun b =>
      (List.range 5).all (fun a =>
        (List.range 4).all (fun u =>
          (List.range 5).any (fun j => (a+j*(u+1))%5 == b)))) = true := by decide

theorem quinary_translate_digit (a b u : Nat) (hu : u%5≠0) :
    ∃ j, (a+j*u)%5=b%5 := by
  have hb := List.all_eq_true.mp finite_digit_table (b%5)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ha := List.all_eq_true.mp hb (a%5)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hu' : u%5<5 := Nat.mod_lt _ (by decide)
  have hu0 : u%5-1 < 4 := by omega
  have h := List.all_eq_true.mp ha (u%5-1) (List.mem_range.mpr hu0)
  obtain ⟨j,hj,jok⟩ := List.any_eq_true.mp h
  have hj5 := List.mem_range.mp hj
  have unit : u%5-1+1=u%5 := by omega
  have h0 : ((a%5)+j*(u%5))%5=b%5 := by simpa [unit] using jok
  refine ⟨j,?_⟩
  calc
    (a+j*u)%5 = (a%5+(j*u)%5)%5 := Nat.add_mod _ _ _
    _ = ((a%5)+j*(u%5))%5 := by
      rw [Nat.mul_mod j u 5,Nat.mod_eq_of_lt hj5]
      omega
    _ = b%5 := h0

private theorem block_step (k n : Nat) :
    ∃ a b : Nat,
      (fibPair (n+20*5^k)).1 =
        (fibPair n).1+(5*5^k)*quinaryDerivative n+25*5^k*a ∧
      quinaryDerivative (n+20*5^k) = quinaryDerivative n+5*b := by
  obtain ⟨a,b,h⟩ := quinary_block_coefficients k
  let x := (fibPair n).1
  let y := (fibPair n).2
  let u := a*x+b*y
  let v := a*y+b*(x+y)
  refine ⟨u,5^k*((x+3*y)+3*(y+3*(x+y)))+5*5^k*(u+3*v), ?_⟩
  dsimp [quinaryDerivative]
  rw [h]
  dsimp [actPair,u,v,x,y]
  constructor <;> grind

private theorem repeated_block (k n j : Nat) :
    ∃ a b : Nat,
      (fibPair (n+j*(20*5^k))).1 =
        (fibPair n).1+(5*5^k)*(j*quinaryDerivative n)+(25*5^k)*a ∧
      quinaryDerivative (n+j*(20*5^k)) = quinaryDerivative n+5*b := by
  induction j with
  | zero => exact ⟨0,0,by simp⟩
  | succ j ih =>
    obtain ⟨a,b,hx,hd⟩ := ih
    obtain ⟨u,v,hu,hv⟩ := block_step k (n+j*(20*5^k))
    have s : n+(j+1)*(20*5^k)=(n+j*(20*5^k))+20*5^k := by grind
    refine ⟨a+b+u,b+v, ?_⟩
    rw [s,hu,hv,hx,hd]
    constructor <;> grind

private theorem lift_digit (k n z : Nat)
    (hn : (fibPair n).1%(5*5^k) = z%(5*5^k)) :
    ∃ n', n'%4=n%4 ∧ (fibPair n').1%(5*(5*5^k))=z%(5*(5*5^k)) := by
  let d := 5*5^k
  let x := (fibPair n).1
  have hd : 0<d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨j,hj⟩ := quinary_translate_digit (x/d) (z/d) (quinaryDerivative n) (quinary_derivative_unit n)
  obtain ⟨a,_,ha,_⟩ := repeated_block k n j
  refine ⟨n+j*(20*5^k),?_,?_⟩
  · have e : j*(20*5^k)=4*(j*(5*5^k)) := by grind
    rw [e,Nat.add_mul_mod_self_left]
  · have eq : 25*5^k=d*5 := by dsimp [d]; omega
    have form : (fibPair (n+j*(20*5^k))).1 = x+d*(j*quinaryDerivative n)+(d*5)*a := by
      simpa only [eq] using ha
    change (fibPair (n+j*(20*5^k))).1%(5*d)=z%(5*d)
    rw [Nat.mul_comm 5 d,form,Nat.add_mul_mod_self_left]
    calc
      (x+d*(j*quinaryDerivative n))%(d*5) =
          (x+d*(j*quinaryDerivative n))%d+d*((x+d*(j*quinaryDerivative n))/d%5) := Nat.mod_mul
      _ = z%d+d*(z/d%5) := by
        rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hd,hj]
        exact congrArg (fun a => a+d*(z/d%5)) hn
      _ = z%(d*5) := Nat.mod_mul.symm

private theorem base_index (c z : Nat) :
    ∃ n, n%4=c%4 ∧ (fibPair n).1%5=z%5 := by
  have hc := List.all_eq_true.mp quinary_base_covers_with_fixed_index_mod_four (c%4)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hz := List.all_eq_true.mp hc (z%5)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  obtain ⟨n,_,hn⟩ := List.any_eq_true.mp hz
  exact ⟨n, by simpa using hn⟩

/-- Every residue modulo every positive power of 5 has a Fibonacci representative
in each of the four index classes modulo 4. -/
theorem every_quinary_residue_with_index (k z c : Nat) :
    ∃ n, n%4=c%4 ∧ (fibPair n).1%(5*5^k)=z%(5*5^k) := by
  induction k with
  | zero => simpa using base_index c z
  | succ k ih =>
    obtain ⟨n,hc,hn⟩ := ih
    obtain ⟨n',hc',hn'⟩ := lift_digit k n z hn
    exact ⟨n',hc'.trans hc,by simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hn'⟩

end A154258.Decimal

#print axioms A154258.Decimal.quinary_derivative_unit
#print axioms A154258.Decimal.every_quinary_residue_with_index
