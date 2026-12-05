import Mathlib.Data.Nat.Fib.Basic

set_option autoImplicit false

namespace A154258.ModularGap.SieveGrid

open Nat

/-- Once the ordinary index is at least 2T+2, the whole band of square
indices up to T ends below the next ordinary Fibonacci number. -/
theorem separated_rows {T s u t v : ℕ} (hs : 2*T+2≤s) (hsu : s<u) (ht : t≤T) :
    fib s+fib t^2 < fib u+fib v^2 := by
  have hsum := Nat.fib_two_mul_add_one T
  have hp : 0<fib (T+1)^2 := pow_pos (Nat.fib_pos.mpr (by omega)) _
  have hgap : fib T^2 < fib (2*T+1) := by omega
  have hstep := Nat.fib_add_two (n:=s-1)
  rw [show s-1+2=s+1 by omega,show s-1+1=s by omega] at hstep
  have major := Nat.fib_mono (by omega : 2*T+1≤s-1)
  have minor := Nat.pow_le_pow_left (Nat.fib_mono ht) 2
  have upper := Nat.fib_mono (by omega : s+1≤u)
  omega

theorem separated_grid_injective {T s u t v : ℕ}
    (hs : 2*T+2≤s) (hu : 2*T+2≤u) (ht : 2≤t) (htT : t≤T) (hv : 2≤v) (hvT : v≤T)
    (h : fib s+fib t^2=fib u+fib v^2) : s=u ∧ t=v := by
  have su : s=u := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (Nat.ne_of_lt (separated_rows (v:=v) hs lt htT)) h
    · exact (Nat.ne_of_lt (separated_rows (v:=t) hu gt hvT)) h.symm
  subst u
  have heq := Nat.add_left_cancel h
  refine ⟨rfl,?_⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have hpow := Nat.pow_lt_pow_left ((Nat.fib_lt_fib ht).mpr lt) (by decide : 2 ≠ 0)
    omega
  · have hpow := Nat.pow_lt_pow_left ((Nat.fib_lt_fib hv).mpr gt) (by decide : 2 ≠ 0)
    omega

/-- Equal nonnegative residuals in the separated rectangle have exactly
the same two Fibonacci witnesses. -/
theorem residual_injective {n T s u t v : ℕ}
    (hs : 2*T+2≤s) (hu : 2*T+2≤u) (ht : 2≤t) (htT : t≤T) (hv : 2≤v) (hvT : v≤T)
    (hn : fib s+fib t^2≤n) (hn' : fib u+fib v^2≤n)
    (h : n-(fib s+fib t^2)=n-(fib u+fib v^2)) : s=u ∧ t=v :=
  separated_grid_injective hs hu ht htT hv hvT (by omega)

#print axioms separated_rows
#print axioms separated_grid_injective
#print axioms residual_injective

end A154258.ModularGap.SieveGrid
