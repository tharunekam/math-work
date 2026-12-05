module
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod

public section
namespace A154258.ModularDifference98

private def PairEq (m a b : Nat) : Prop :=
  Nat.ModEq m (Nat.fib a) (Nat.fib b) ∧ Nat.ModEq m (Nat.fib (a+1)) (Nat.fib (b+1))

private theorem forward {m a b : Nat} (h : PairEq m a b) : PairEq m (a+1) (b+1) := by
  refine ⟨h.2,?_⟩
  change Nat.ModEq m (Nat.fib (a+2)) (Nat.fib (b+2))
  rw [Nat.fib_add_two,Nat.fib_add_two]
  exact h.1.add h.2

private theorem backward {m a b : Nat} (h : PairEq m (a+1) (b+1)) : PairEq m a b := by
  have last := h.2
  change Nat.ModEq m (Nat.fib (a+2)) (Nat.fib (b+2)) at last
  rw [Nat.fib_add_two,Nat.fib_add_two] at last
  exact ⟨h.1.add_right_cancel last,h.1⟩

private theorem rewind (m T : Nat) : ∀ a, PairEq m (a+T) a → PairEq m T 0
  | 0,h => by simpa only [Nat.zero_add] using h
  | a+1,h => by
    have h' : PairEq m ((a+T)+1) (a+1) := by
      simpa only [show a+1+T=a+T+1 by omega] using h
    exact rewind m T a (backward h')

private theorem from_repeat {m i j : Nat} (lt : i<j) (h : PairEq m j i) :
    ∃ T, 0<T ∧ PairEq m T 0 := by
  refine ⟨j-i,by omega,rewind m (j-i) i ?_⟩
  simpa only [show i+(j-i)=j by omega] using h

theorem period (m : Nat) (hm : 0<m) :
    ∃ T, 0<T ∧ ∀ n k : Nat, Nat.ModEq m (Nat.fib (n+k*T)) (Nat.fib n) := by
  let state (n : Nat) : Fin m × Fin m :=
    (⟨Nat.fib n%m,Nat.mod_lt _ hm⟩,⟨Nat.fib (n+1)%m,Nat.mod_lt _ hm⟩)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have h : PairEq m i j := ⟨congrArg (fun z : Fin m × Fin m => z.1.val) eq,
    congrArg (fun z : Fin m × Fin m => z.2.val) eq⟩
  have ret : ∃ T, 0<T ∧ PairEq m T 0 := by
    by_cases lt : i<j
    · exact from_repeat lt ⟨h.1.symm,h.2.symm⟩
    · exact from_repeat (show j<i by omega) h
  obtain ⟨T,hT,h₀⟩ := ret
  have one (n : Nat) : PairEq m (n+T) n := by
    induction n with
    | zero => simpa only [Nat.zero_add] using h₀
    | succ n ih =>
      simpa only [show n+1+T=n+T+1 by omega] using forward ih
  refine ⟨T,hT,?_⟩
  intro n k
  induction k with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using (Nat.ModEq.refl (Nat.fib n) : Nat.ModEq m (Nat.fib n) (Nat.fib n))
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (one _).1.trans ih

/-- Arbitrarily large actual positive shift differences are congruent to the missing difference 98
for every positive modulus. Both fixed linear indices, 8 and 10, have odd Fibonacci values. -/
theorem unbounded_representatives (m B : Nat) (hm : 0<m) :
    ∃ t u d : Nat, 2≤t ∧ 2≤u ∧ B<d ∧ Nat.ModEq m d 98 ∧
      Nat.fib 8+Nat.fib t^2+d=Nat.fib 10+Nat.fib u^2 := by
  obtain ⟨T,hT,ret⟩ := period m hm
  let t := 2*T
  let x := Nat.fib 8+Nat.fib t^2
  let u := 6+(B+x+2)*T
  let y := Nat.fib 10+Nat.fib u^2
  have low : Nat.ModEq m (Nat.fib t) (Nat.fib 0) := by
    simpa only [Nat.zero_add] using ret 0 2
  have high : Nat.ModEq m (Nat.fib u) (Nat.fib 6) := ret 6 (B+x+2)
  have xl : Nat.ModEq m x 21 := by
    have z := (low.pow 2).add_left (Nat.fib 8)
    change Nat.ModEq m x (Nat.fib 8+Nat.fib 0^2) at z
    exact z
  have yl : Nat.ModEq m y 119 := by
    have z := (high.pow 2).add_left (Nat.fib 10)
    change Nat.ModEq m y (Nat.fib 10+Nat.fib 6^2) at z
    exact z
  have scale : B+x+2≤(B+x+2)*T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B+x+2) (show 1≤T by omega)
  have ubi : x+B+1≤u := by dsimp [u]; omega
  have ulo : 6≤u := by dsimp [u]; omega
  have lin : u≤Nat.fib u := Nat.le_fib_self (by omega)
  have square : Nat.fib u≤Nat.fib u^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Nat.fib u) (show 1≤Nat.fib u by omega)
  have positive : x+B<y := by dsimp [y]; omega
  have xy : x+(y-x)=y := by omega
  have equiv : Nat.ModEq m (x+(y-x)) (21+98) := by rw [xy]; exact yl
  exact ⟨t,u,y-x,by dsimp [t]; omega,by omega,by omega,xl.add_left_cancel equiv,xy⟩

#print axioms period
#print axioms unbounded_representatives
end A154258.ModularDifference98
