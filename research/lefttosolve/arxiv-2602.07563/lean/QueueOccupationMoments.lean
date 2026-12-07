import Mathlib

noncomputable section
open scoped BigOperators

namespace WastlundQueueOccupationMoments

/-- An ordinary binomial coefficient viewed in the transform's scalar field. -/
def c (q l : ℕ) : ℂ := q.choose l

theorem pascal (q l : ℕ) : c (q+1) (l+1) = c q l + c q (l+1) := by
  simp only [c, Nat.choose_succ_succ', Nat.cast_add]

theorem death (q l : ℕ) : ((q:ℂ)+1) * c q l = ((l:ℂ)+1) * c (q+1) (l+1) := by
  have h := congrArg (fun x : ℕ => (x : ℂ)) (Nat.add_one_mul_choose_eq q l)
  simpa only [c, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((l:ℂ)+1)] using h

theorem population (q l : ℕ) : (q:ℂ) * c q l =
    (l:ℂ) * c q l + ((l:ℂ)+1) * c q (l+1) := by
  have h := death q l
  rw [pascal] at h
  linear_combination h

/-- Binomial moment of positive occupations indexed by population minus one. -/
def occupation (n l : ℕ) (u : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, c (r+1) l * u r

/-- Binomial moment of the incoming distribution, before the new birth. -/
def incoming (n l : ℕ) (e : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, c r l * e r

private theorem telescope (n : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ Finset.range n, (f (r+1)-f r)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem localStep (nu t q l a b v x y e : ℂ)
    (pop : q*a = l*a+(l+1)*v) (up : (q+1)*a=(l+1)*b)
    (flow : (nu+q-q*t)*x=e+(q+1)*y) :
    (nu+l-l*t)*(a*x)-(l+1)*t*(v*x)-a*e = (l+1)*b*y-(l+1)*v*x := by
  linear_combination a*flow - (1-t)*x*pop + y*up

/-- All levels, including level zero and a terminal stage with zero horizon rate. -/
theorem balance (n l : ℕ) (nu t : ℂ) (e u : ℕ → ℂ)
    (flow : ∀ r < n, (nu+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r =
      e r+((r:ℂ)+1+1)*u (r+1)) (ult : u n = 0) :
    (nu+(l:ℂ)-(l:ℂ)*t)*occupation n l u -
      ((l:ℂ)+1)*t*occupation n (l+1) u -
      (∑ r ∈ Finset.range n, c (r+1) l*e r) =
      -(((l:ℂ)+1)*c 1 (l+1)*u 0) := by
  let f (r : ℕ) := ((l:ℂ)+1)*c (r+1) (l+1)*u r
  have eq (r : ℕ) (hr : r ∈ Finset.range n) :
      (nu+(l:ℂ)-(l:ℂ)*t)*(c (r+1) l*u r) -
        ((l:ℂ)+1)*t*(c (r+1) (l+1)*u r) - c (r+1) l*e r =
        f (r+1)-f r := by
    have hpop := population (r+1) l
    have hup := death (r+1) l
    simp only [Nat.cast_add, Nat.cast_one] at hpop hup
    exact localStep nu t ((r:ℂ)+1) l _ _ _ _ _ _ hpop hup (flow r (Finset.mem_range.mp hr))
  unfold occupation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl eq, telescope]
  simp [f, ult]

theorem positiveBalance (n l : ℕ) (nu t : ℂ) (e u : ℕ → ℂ)
    (flow : ∀ r < n, (nu+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r =
      e r+((r:ℂ)+1+1)*u (r+1)) (ult : u n = 0) :
    (nu+((l:ℂ)+1)-((l:ℂ)+1)*t)*occupation n (l+1) u =
      incoming n l e + incoming n (l+1) e +
      ((l:ℂ)+1+1)*t*occupation n (l+1+1) u := by
  have h := balance n (l+1) nu t e u flow ult
  have hz : c 1 (l+1+1) = 0 := by simp [c, Nat.choose_eq_zero_of_lt (show 1 < l+1+1 by omega)]
  simp only [Nat.cast_add, Nat.cast_one, hz, mul_zero, zero_mul, neg_zero] at h
  have hs : (∑ r ∈ Finset.range n, c (r+1) (l+1)*e r) = incoming n l e+incoming n (l+1) e := by
    simp only [pascal, add_mul, Finset.sum_add_distrib, incoming]
  rw [hs] at h
  linear_combination h

theorem totalBalance (n : ℕ) (nu t : ℂ) (e u : ℕ → ℂ)
    (flow : ∀ r < n, (nu+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r =
      e r+((r:ℂ)+1+1)*u (r+1)) (ult : u n = 0) :
    nu*occupation n 0 u + u 0 = incoming n 0 e + t*occupation n 1 u := by
  have h := balance n 0 nu t e u flow ult
  simp [c, incoming] at h ⊢
  linear_combination h

end WastlundQueueOccupationMoments
