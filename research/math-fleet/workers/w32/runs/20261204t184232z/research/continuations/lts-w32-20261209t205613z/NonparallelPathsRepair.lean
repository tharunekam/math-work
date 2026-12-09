import Mathlib

namespace Fleet661

/-- The primitive rational rotation recurrence in integer coordinates. -/
theorem nonparallel_rotation_recurrence (q a b x y u v z : ℤ)
    (hq : q ≠ 0) (hnorm : a*a+b*b=q*q)
    (h1 : q*u=a*x-b*y) (h2 : q*v=b*x+a*y)
    (h3 : q*z=a*u-b*v) :
    q*(x+z)=2*a*u := by
  have h : q*(q*(x+z)-2*a*u)=0 := by
    linear_combination q*h3-a*h1-b*h2-x*hnorm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq)

/-- A Bezout relation with q lifts to every power of q. -/
theorem nonparallel_bezout_power (q c u v : ℤ)
    (h : u*c+v*q=1) (k : ℕ) :
    ∃ a b : ℤ, a*c+b*q^k=1 := by
  induction k with
  | zero => exact ⟨0,1,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,hab⟩ := ih
    refine ⟨a+b*q^k*u,b*v,?_⟩
    rw [pow_succ]
    linear_combination hab+b*q^k*h

/-- Adjacent divisible coordinates force one extra power at the midpoint. -/
theorem nonparallel_recurrence_step (q c a b x y z : ℤ) (k : ℕ)
    (hbez : a*c+b*q^(k+1)=1) (hrec : c*y=q*(x+z))
    (hx : q^k ∣ x) (hz : q^k ∣ z) :
    q^(k+1) ∣ y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hz
  refine ⟨a*(u+v)+b*y,?_⟩
  rw [pow_succ] at hbez ⊢
  linear_combination -y*hbez+a*hrec+a*q*hu+a*q*hv

/-- Every coordinate in the interior of a rotation chain gains a power per layer. -/
theorem nonparallel_chain_interior (q c r s : ℤ) (u : ℕ → ℤ) (N : ℕ)
    (hbez : r * c + s * q = 1)
    (hrec : ∀ (j : ℕ), j + 2 ≤ N →
      c * (u (j + 1)) = q * ((u j) + (u (j + 2))))
    (k i : ℕ) (hlo : k ≤ i) (hhi : i + k ≤ N) :
    (q ^ k) ∣ (u i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b, hab⟩ := nonparallel_bezout_power q c r s hbez (k + 1)
    have hleft : q ^ k ∣ u (i - 1) := ih (i - 1) (by omega) (by omega)
    have hright : q ^ k ∣ u (i + 1) := ih (i + 1) (by omega) (by omega)
    have hstep := hrec (i - 1) (by omega)
    have h1 : (i - 1) + 1 = i := by omega
    have h2 : (i - 1) + 2 = i + 1 := by omega
    rw [h1, h2] at hstep
    exact nonparallel_recurrence_step q c a b (u (i - 1)) (u i)
      (u (i + 1)) k hab hstep hleft hright

/-- One integral rotation step forces its denominator to divide the input norm. -/
theorem nonparallel_integral_step_norm (q a b r s x y u v : ℤ)
    (hbez : r*a+s*q=1) (h1 : q*u=a*x-b*y) (h2 : q*v=b*x+a*y) :
    q ∣ x*x+y*y := by
  refine ⟨r*(u*x+v*y)+s*(x*x+y*y),?_⟩
  linear_combination -(x*x+y*y)*hbez-r*x*h1-r*y*h2

end Fleet661
