module
public import ModularDifference98
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Int.ModEq
@[expose] public section
namespace A154258.SignedFibonacci

def E (m : Nat) (x y : Int) : Prop := Int.ModEq (m : Int) (Int.fib x) (Int.fib y)

private theorem previous {m : Nat} {x y : Int} (h1 : E m (x+1) (y+1))
    (h2 : E m (x+2) (y+2)) : E m x y := by
  unfold E at *
  rw [Int.fib_add_two,Int.fib_add_two] at h2
  exact h1.add_right_cancel h2

/-- A positive period of the Fibonacci sequence is a period on all integer
indices, including all negative indices. -/
theorem period (m : Nat) (hm : 0<m) :
    ∃ T : Nat, 0<T ∧ ∀ z : Int, E m (z+(T:Int)) z := by
  obtain ⟨T,hT,ret⟩ := ModularDifference98.period m hm
  have natural (n : Nat) : E m ((n:Int)+(T:Int)) n := by
    unfold E
    rw [← Nat.cast_add,Int.fib_natCast,Int.fib_natCast]
    exact Int.natCast_modEq_iff.mpr (by simpa using ret n 1)
  have left (n : Nat) :
      E m ((T:Int)-(n:Int)) (-(n:Int)) ∧ E m ((T:Int)-(n:Int)+1) (-(n:Int)+1) := by
    induction n with
    | zero =>
      constructor
      · simpa using natural 0
      · simpa [add_comm] using natural 1
    | succ n ih =>
      let x : Int := (T:Int)-((n+1:Nat):Int)
      let y : Int := -((n+1:Nat):Int)
      have e1 : E m (x+1) (y+1) := by
        rw [show x+1=(T:Int)-(n:Int) by dsimp [x]; omega,
            show y+1= -(n:Int) by dsimp [y]; omega]
        exact ih.1
      have e2 : E m (x+2) (y+2) := by
        rw [show x+2=(T:Int)-(n:Int)+1 by dsimp [x]; omega,
            show y+2= -(n:Int)+1 by dsimp [y]; omega]
        exact ih.2
      exact ⟨previous e1 e2,e1⟩
  refine ⟨T,hT,?_⟩
  intro z
  cases z with
  | ofNat n => exact natural n
  | negSucc n =>
    rw [show Int.negSucc n+(T:Int)=(T:Int)-((n+1:Nat):Int) by omega,
        show Int.negSucc n= -((n+1:Nat):Int) by omega]
    exact (left (n+1)).1

/-- Every signed Fibonacci value has representatives at arbitrarily large
positive natural indices modulo the prescribed modulus. -/
theorem represent (m B : Nat) (i : Int) (hm : 0<m) :
    ∃ n : Nat, B<n ∧ Int.ModEq (m:Int) (Nat.fib n:Int) (Int.fib i) := by
  obtain ⟨T,hT,step⟩ := period m hm
  have many (k : Nat) : E m (i+((k*T:Nat):Int)) i := by
    induction k with
    | zero =>
      simp [E]
    | succ k ih =>
      rw [Nat.succ_mul,Nat.cast_add,←add_assoc]
      exact Int.ModEq.trans (step _) ih
  let k := B+(-i).toNat+2
  have scale : k≤k*T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤T by omega)
  let j : Int := i+((k*T:Nat):Int)
  have negbound : -i ≤ ((-i).toNat : Int) := by
    cases (-i) with
    | ofNat n => exact le_rfl
    | negSucc n =>
      change Int.negSucc n ≤ 0
      exact Int.le_of_lt (Int.negSucc_lt_zero n)
  have scaleInt : (B:Int) + ((-i).toNat : Int) + 2 ≤ ((k*T:Nat):Int) := by
    exact_mod_cast (show B + (-i).toNat + 2 ≤ k*T from scale)
  have large : (B:Int)<j := by
    dsimp only [j]
    omega
  have nonneg : 0≤j := by omega
  refine ⟨j.toNat,by omega,?_⟩
  have lifted : Int.fib j=(Nat.fib j.toNat : Int) := Int.fib_of_nonneg nonneg
  rw [←lifted]
  exact many k


/-- Every signed-index identity lifts to arbitrarily large actual positive
differences in the same modulus, with all four original Fibonacci parities. -/
theorem shadow (m B d : Nat) (s t b u : Int) (hm : 0<m)
    (wit : Int.fib s+Int.fib t^2+(d:Int)=Int.fib b+Int.fib u^2) :
    ∃ i j k l D : Nat, 2≤i ∧ 2≤j ∧ 2≤k ∧ 2≤l ∧ B<D ∧ Nat.ModEq m D d ∧
      Int.ModEq 2 (Nat.fib i:Int) (Int.fib s) ∧ Int.ModEq 2 (Nat.fib j:Int) (Int.fib t) ∧
      Int.ModEq 2 (Nat.fib k:Int) (Int.fib b) ∧ Int.ModEq 2 (Nat.fib l:Int) (Int.fib u) ∧
      Nat.fib i+Nat.fib j^2+D=Nat.fib k+Nat.fib l^2 := by
  let M := 2*m
  have pos : 0<M := by dsimp [M]; omega
  have dm : (m:Int)∣(M:Int) := ⟨2,by dsimp [M]; push_cast; ring⟩
  have dt : (2:Int)∣(M:Int) := ⟨(m:Int),by dsimp [M]⟩
  obtain ⟨i,hi,ei⟩ := represent M 1 s pos
  obtain ⟨j,hj,ej⟩ := represent M 1 t pos
  obtain ⟨k,hk,ek⟩ := represent M 1 b pos
  let x := Nat.fib i+Nat.fib j^2
  obtain ⟨l,hl,el⟩ := represent M (B+x+6) u pos
  let y := Nat.fib k+Nat.fib l^2
  have lin : l≤Nat.fib l := Nat.le_fib_self (by omega)
  have sq : Nat.fib l≤Nat.fib l^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Nat.fib l) (show 1≤Nat.fib l by omega)
  have big : x+B<y := by dsimp [y]; omega
  have hx : Int.ModEq (m:Int) (x:Int) (Int.fib s+Int.fib t^2) := by
    dsimp only [x]
    push_cast
    exact (ei.of_dvd dm).add ((ej.of_dvd dm).pow 2)
  have hy : Int.ModEq (m:Int) (y:Int) (Int.fib b+Int.fib u^2) := by
    dsimp only [y]
    push_cast
    exact (ek.of_dvd dm).add ((el.of_dvd dm).pow 2)
  have both : Int.ModEq (m:Int) ((x+d:Nat):Int) (y:Int) := by
    rw [Nat.cast_add]
    have h := hx.add_right (d:Int)
    rw [wit] at h
    exact h.trans hy.symm
  have modn := Int.natCast_modEq_iff.mp both
  have total : x+(y-x)=y := by omega
  rw [←total] at modn
  have gap : Nat.ModEq m d (y-x) := (Nat.ModEq.refl x).add_left_cancel modn
  exact ⟨i,j,k,l,y-x,by omega,by omega,by omega,by omega,by omega,gap.symm,
    ei.of_dvd dt,ej.of_dvd dt,ek.of_dvd dt,el.of_dvd dt,total⟩

#print axioms shadow

#print axioms period
#print axioms represent
end A154258.SignedFibonacci
