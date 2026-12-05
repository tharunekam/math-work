import SquareProgressionData
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.Squares

private def state (m n : Nat) := (Nat.fib n % m, Nat.fib (n+1) % m)
private def step (m : Nat) (v : Nat × Nat) := (v.2,(v.1+v.2)%m)

private theorem state_step (m n : Nat) : state m (n+1) = step m (state m n) := by
  apply Prod.ext
  · rfl
  · change Nat.fib (n+2)%m = (Nat.fib n %m + Nat.fib (n+1)%m)%m
    rw [Nat.fib_add_two]
    exact Nat.add_mod _ _ _

private theorem reduce_state (m T : Nat) (cycle : state m T = state m 0) (n : Nat) :
    state m n = state m (n%T) := by
  have period (i : Nat) : state m (i+T) = state m i := by
    induction i with
    | zero => simpa using cycle
    | succ i ih =>
      calc
        state m (i+1+T) = step m (state m (i+T)) := by
          rw [show i+1+T = i+T+1 by omega]
          exact state_step m (i+T)
        _ = step m (state m i) := congrArg _ ih
        _ = state m (i+1) := (state_step m i).symm
  have it (i k : Nat) : state m (i+T*k) = state m i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,period,ih]
  simpa only [Nat.mod_add_div] using it (n%T) (n/T)

private def checkDivs (m : Nat) (ps : List Nat) :=
  (List.range (m+1)).all (fun p => decide (p.Prime → p ∣ m → p%m ∈ ps))

private def checkObstruction (m T : Nat) (ps bad : List Nat) :=
  (List.range m).all (fun a => (List.range T).all (fun i =>
    decide (Nat.Coprime a m ∨ a ∈ ps → (a+tab i^2)%m ∉ bad)))

private theorem all_obstructed (m T : Nat) (hm : 0<m) (hT : 0<T) (lim : T≤73)
    (ps bad : List Nat) (cycle : state m T=state m 0)
    (divs : checkDivs m ps=true) (ob : checkObstruction m T ps bad=true)
    (p t : Nat) (prime : p.Prime) : (p+Nat.fib t^2)%m ∉ bad := by
  have eligible : Nat.Coprime (p%m) m ∨ p%m ∈ ps := by
    by_cases h : p ∣ m
    · have mem : p ∈ List.range (m+1) := List.mem_range.mpr (by have := Nat.le_of_dvd hm h; omega)
      exact Or.inr ((of_decide_eq_true (List.all_eq_true.mp divs p mem)) prime h)
    · have cop := (prime.coprime_iff_not_dvd.mpr h).symm
      exact Or.inl ((Nat.gcd_rec m p).symm.trans cop)
  have ar := Nat.mod_lt p hm
  have ix := Nat.mod_lt t hT
  have h := List.all_eq_true.mp (List.all_eq_true.mp ob (p%m) (List.mem_range.mpr ar))
    (t%T) (List.mem_range.mpr ix)
  have forbidden : ((p%m)+tab (t%T)^2)%m ∉ bad := (of_decide_eq_true h) eligible
  have fmod : Nat.fib t ≡ tab (t%T) [MOD m] := by
    rw [tableCorrect _ (by omega)]
    exact congrArg Prod.fst (reduce_state m T cycle t)
  have pmod : p ≡ p%m [MOD m] := by simp [Nat.ModEq]
  have sum : (p+Nat.fib t^2)%m=((p%m)+tab (t%T)^2)%m := pmod.add (fmod.pow 2)
  rw [sum]
  exact forbidden

private theorem c966 : state 966 48 = state 966 0 := by
  change (Nat.fib 48%966,Nat.fib 49%966)=(Nat.fib 0%966,Nat.fib 1%966)
  rw [← tableCorrect 48 (by decide),← tableCorrect 49 (by decide)]
  decide

private theorem c987 : state 987 32 = state 987 0 := by
  change (Nat.fib 32%987,Nat.fib 33%987)=(Nat.fib 0%987,Nat.fib 1%987)
  rw [← tableCorrect 32 (by decide),← tableCorrect 33 (by decide)]
  decide

theorem obstruction966 (p t : Nat) (hp : p.Prime) : (p+Nat.fib t^2)%966 ∉ bad966 :=
  all_obstructed 966 48 (by decide) (by decide) (by decide) [2,3,7,23] bad966 c966
    (by decide +kernel) (by decide +kernel) p t hp

theorem obstruction987 (p t : Nat) (hp : p.Prime) : (p+Nat.fib t^2)%987 ∉ bad987 :=
  all_obstructed 987 32 (by decide) (by decide) (by decide) [3,7,47] bad987 c987
    (by decide +kernel) (by decide +kernel) p t hp

/-- Every supported class has a single fixed index which works with arbitrarily large primes. -/
theorem infinitely_represented {m a : Nat} (hm : 0<m) (bound : m≤987) (ha : a<m)
    (good : missing m a=false) :
    ∃ t, 1<t ∧ t≤72 ∧ ∀ B, ∃ p>B, p.Prime ∧ (p+Nat.fib t^2)%m=a := by
  obtain ⟨t,ht,cap,u,coprime,eqn⟩ := supported_witness (small_class hm bound ha good)
  refine ⟨t,ht,cap,?_⟩
  intro B
  obtain ⟨p,large,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq B hm.ne' coprime
  exact ⟨p,large,hp,(show (p+Nat.fib t^2)%m=(u+Nat.fib t^2)%m from cong.add_right (Nat.fib t^2)).trans eqn⟩

theorem exact_missing {m a : Nat} (hm : 0<m) (bound : m≤987) (ha : a<m) :
    (∀ p t : Nat, p.Prime → 1<t → (p+Nat.fib t^2)%m ≠ a) ↔ missing m a=true := by
  constructor
  · intro all
    cases h : missing m a with
    | false =>
      obtain ⟨t,ht,_,inf⟩ := infinitely_represented hm bound ha h
      obtain ⟨p,_,hp,eqn⟩ := inf 0
      exact (all p t hp ht eqn).elim
    | true => rfl
  · intro h p t hp _ equal
    have casesm : (m=966 ∧ a∈bad966) ∨ (m=987 ∧ a∈bad987) := by simpa [missing] using h
    rcases casesm with ⟨rfl,mem⟩ | ⟨rfl,mem⟩
    · exact obstruction966 p t hp (equal.symm ▸ mem)
    · exact obstruction987 p t hp (equal.symm ▸ mem)

end A154258.Squares
#print axioms A154258.Squares.obstruction966
#print axioms A154258.Squares.obstruction987
#print axioms A154258.Squares.infinitely_represented
#print axioms A154258.Squares.exact_missing
