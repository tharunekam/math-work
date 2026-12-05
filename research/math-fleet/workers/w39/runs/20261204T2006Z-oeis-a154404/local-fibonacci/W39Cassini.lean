import Mathlib

namespace W39Cassini

variable {K : Type*} [Field K]

def state (K : Type*) [Field K] (s : ℕ) : K × K :=
  ((Nat.fib s : K), (Nat.fib (s+1) : K))

def step (K : Type*) [Field K] (z : K × K) : K × K := (z.2,z.1+z.2)

theorem iterate_start (s : ℕ) : (step K)^[s] (0,1) = state K s := by
  induction s with
  | zero => simp [state]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    change ((Nat.fib (s+1):K), (Nat.fib s:K)+(Nat.fib (s+1):K)) = _
    simp [state, Nat.fib_add_two]

theorem step_injective : Function.Injective (step K) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have eb := congrArg Prod.fst he
  have ea := congrArg Prod.snd he
  change b=d at eb
  change a+b=c+d at ea
  exact Prod.ext (by linear_combination ea-eb) eb

noncomputable def period (K : Type*) [Field K] : ℕ := Function.minimalPeriod (step K) (0,1)

theorem period_pos [Finite K] : 0 < period K :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((step_injective (K:=K)).mem_periodicPts (0,1))

theorem state_injective {i j : ℕ} (hi : i < period K) (hj : j < period K)
    (he : state K i = state K j) : i=j := by
  apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp
  simpa only [iterate_start] using he

theorem fib_reduce (s : ℕ) : (Nat.fib (s % period K) : K) = (Nat.fib s : K) := by
  have h : (step K)^[s % period K] (0,1) = (step K)^[s] (0,1) :=
    Function.iterate_mod_minimalPeriod_eq
  rw [iterate_start, iterate_start] at h
  exact congrArg Prod.fst h

theorem cassini (s : ℕ) :
    (Nat.fib (s+1):K)^2 - (Nat.fib s:K)*(Nat.fib (s+1):K) - (Nat.fib s:K)^2 = (-1:K)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    change (Nat.fib (s+2):K)^2 - (Nat.fib (s+1):K)*(Nat.fib (s+2):K) -
      (Nat.fib (s+1):K)^2 = (-1:K)^(s+1)
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

theorem discriminant (s : ℕ) :
    (2*(Nat.fib (s+1):K) - (Nat.fib s:K))^2 =
      5*(Nat.fib s:K)^2 + 4*(-1:K)^s := by
  linear_combination 4*cassini (K:=K) s

theorem pow_sign (s : ℕ) : (-1:K)^s=1 ∨ (-1:K)^s= -1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases ih with h | h
    · exact Or.inr (by rw [pow_succ, h]; simp)
    · exact Or.inl (by rw [pow_succ, h]; simp)

theorem one_square (s : ℕ) : IsSquare (5*(Nat.fib s:K)^2+4) ∨ IsSquare (5*(Nat.fib s:K)^2-4) := by
  have h := discriminant (K:=K) s
  rcases pow_sign (K:=K) s with hp | hn
  · apply Or.inl
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨_, by simpa [hp] using h.symm⟩
  · apply Or.inr
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨_, by simpa [hn, sub_eq_add_neg] using h.symm⟩

theorem forbidden {a c : K} (hp : ¬ IsSquare (5*(a-c)^2+4))
    (hn : ¬ IsSquare (5*(a-c)^2-4)) (s : ℕ) : a ≠ (Nat.fib s:K)+c := by
  intro he
  have e : a-c=(Nat.fib s:K) := by rw [he]; ring
  rw [e] at hp hn
  exact (one_square (K:=K) s).elim hp hn

theorem forbidden_translates {S : Finset K} {a : K}
    (h : ∀ c ∈ S, ¬ IsSquare (5*(a-c)^2+4) ∧ ¬ IsSquare (5*(a-c)^2-4)) :
    ∀ s : ℕ, ∀ c ∈ S, a ≠ (Nat.fib s:K)+c := by
  intro s c hc
  exact forbidden (h c hc).1 (h c hc).2 s

theorem quadratic_card (Y : Finset K) (x v : K)
    (h : ∀ y ∈ Y, y^2-x*y-x^2=v) : Y.card ≤ 2 := by
  classical
  by_cases ne : Y.Nonempty
  · obtain ⟨a,ha⟩ := ne
    have sub : Y ⊆ {a,x-a} := by
      intro b hb
      have e : (b-a)*(b+a-x)=0 := by linear_combination h b hb - h a ha
      rcases mul_eq_zero.mp e with e | e
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp e))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination e)))
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp

section Count

variable [DecidableEq K]

noncomputable def hits (K : Type*) [Field K] [DecidableEq K] (S : ℕ) (x : K) : Finset ℕ :=
  (Finset.range S).filter (fun s => (Nat.fib s:K)=x)

theorem full_period_fiber (x : K) : (hits K (period K) x).card ≤ 4 := by
  classical
  let J := hits K (period K) x
  let Y := J.image (fun s => (Nat.fib (s+1):K))
  have eqc : Y.card=J.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    obtain ⟨bi,ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨bj,ej⟩ := Finset.mem_filter.mp hj
    exact state_injective (Finset.mem_range.mp bi) (Finset.mem_range.mp bj)
      (Prod.ext (ei.trans ej.symm) he)
  let A := Y.filter (fun y => y^2-x*y-x^2=1)
  let B := Y.filter (fun y => y^2-x*y-x^2= -1)
  have ha : A.card ≤ 2 := quadratic_card A x 1 (fun y hy => (Finset.mem_filter.mp hy).2)
  have hb : B.card ≤ 2 := quadratic_card B x (-1) (fun y hy => (Finset.mem_filter.mp hy).2)
  have sub : Y ⊆ A ∪ B := by
    intro y hy
    obtain ⟨i,hi,ey⟩ := Finset.mem_image.mp hy
    have ex : (Nat.fib i:K)=x := (Finset.mem_filter.mp hi).2
    change (Nat.fib (i+1):K)=y at ey
    have e := cassini (K:=K) i
    rw [ey,ex] at e
    rcases pow_sign (K:=K) i with hp | hn
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy,e.trans hp⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy,e.trans hn⟩))
  calc
    J.card = Y.card := eqc.symm
    _ ≤ (A ∪ B).card := Finset.card_le_card sub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 4 := by omega

theorem fiber_window [Finite K] (S : ℕ) (x : K) :
    (hits K S x).card ≤ 4*(S/period K+1) := by
  classical
  let P := period K
  have hp : 0<P := period_pos
  have bound : (hits K S x).card ≤ ((Finset.range (S/P+1)) ×ˢ (hits K P x)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (i/P,i%P))
    · intro i hi
      obtain ⟨bi,ei⟩ := Finset.mem_filter.mp hi
      have hlt : i<S := Finset.mem_range.mp bi
      have hle : i/P ≤ S/P := Nat.div_le_div_right (Nat.le_of_lt hlt)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt i hp), (fib_reduce (K:=K) i).trans ei⟩⟩
    · intro i _ j _ he
      have a := congrArg Prod.fst he
      have b := congrArg Prod.snd he
      change i/P=j/P at a
      change i%P=j%P at b
      have e := Nat.mod_add_div i P
      rw [a,b] at e
      exact e.symm.trans (Nat.mod_add_div j P)
  rw [Finset.card_product, Finset.card_range] at bound
  calc
    _ ≤ (S/P+1)*(hits K P x).card := bound
    _ ≤ (S/P+1)*4 := Nat.mul_le_mul_left _ (full_period_fiber x)
    _ = _ := Nat.mul_comm _ _

theorem prime_fiber_window (p : ℕ) [Fact p.Prime] (S : ℕ) (x : ZMod p) :
    (hits (ZMod p) S x).card ≤ 4*(S/period (ZMod p)+1) := fiber_window S x

end Count

section Resultants

def constant (positive : Bool) : ℤ := if positive then 4 else -4

def obstruction {A : Type*} [CommRing A] (k e f : A) : A :=
  (5*k^2+f-e)^2+20*e*k^2

theorem common_root_forces_obstruction {x c d e f : K}
    (hc : 5*(x-c)^2+e=0) (hd : 5*(x-d)^2+f=0) :
    obstruction (c-d) e f=0 := by
  unfold obstruction
  linear_combination ((5*(c-d)^2+f-e)-10*(c-d)*(x-c))*(hd-hc)+20*(c-d)^2*hc

theorem same_constant (k e : ℤ) : obstruction k e e = (5*k^2)*(5*k^2+4*e) := by
  unfold obstruction
  ring

theorem integer_obstruction_ne_zero (k : ℤ) (a b : Bool) (hd : k≠0 ∨ a≠b) :
    obstruction k (constant a) (constant b) ≠ 0 := by
  by_cases same : a=b
  · subst b
    have hk : k≠0 := hd.resolve_right (fun h => h rfl)
    rw [same_constant]
    apply mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))
    cases a <;> norm_num [constant] <;> omega
  · have e : obstruction k (constant a) (constant b) = (5*k^2)^2+64 := by
      cases a <;> cases b <;> simp_all [constant,obstruction] <;> ring
    rw [e]
    positivity

theorem distinct_roots_of_good_characteristic {c d : ℤ} {a b : Bool}
    (good : ((obstruction (c-d) (constant a) (constant b) : ℤ):K) ≠ 0) (x : K) :
    ¬ (5*(x-(c:K))^2+(constant a:K)=0 ∧ 5*(x-(d:K))^2+(constant b:K)=0) := by
  rintro ⟨hc,hd⟩
  apply good
  simpa [obstruction] using common_root_forces_obstruction hc hd

theorem derivative_nonzero_at_root {x c e : K} (h10 : (10:K)≠0) (he : e≠0)
    (hr : 5*(x-c)^2+e=0) : 10*(x-c)≠0 := by
  intro h
  rcases mul_eq_zero.mp h with h | h
  · exact h10 h
  · exact he (by simpa [h] using hr)

end Resultants

end W39Cassini
