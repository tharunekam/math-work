import CollisionApproximation
import ScaleDivisibility

/-! A finite certificate for disjoint five-term intervals, with unrestricted starts. -/
namespace JSP550Bounded
open Finset JSP550Collision JSP550Scale

def fastLCM (n : ℕ) : ℕ :=
  (n+1).lcm ((n+2).lcm ((n+3).lcm ((n+4).lcm (n+5))))

private theorem fastLCM_eq (n : ℕ) : lcmInterval n 5 = fastLCM n := by
  unfold lcmInterval
  have h : Ioc n (n+5) = {n+1,n+2,n+3,n+4,n+5} := by
    ext j
    simp only [mem_Ioc, mem_insert, mem_singleton]
    omega
  rw [h]
  simp only [lcm_insert, lcm_singleton, id_eq, normalize_eq]
  rfl

def check (N : ℕ) : Bool :=
  (List.range N).all fun m =>
    (List.range (m-4)).all fun n => fastLCM m != fastLCM n

private theorem check_sound {N n m : ℕ} (hN : check N = true)
    (hm : m < N) (hsep : n+5 ≤ m) :
    lcmInterval m 5 ≠ lcmInterval n 5 := by
  simp only [fastLCM_eq]
  have h := List.all_eq_true.mp hN m (List.mem_range.mpr hm)
  have hn : n < m-4 := by omega
  simpa using List.all_eq_true.mp h n (List.mem_range.mpr hn)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : check 400 = true := by decide +kernel

theorem disjoint_five_of_reduced_den_le_eight {n m : ℕ} (hsep : n+5 ≤ m)
    (hden : (n+3)/((n+3).gcd (m+3)) ≤ 8) :
    lcmInterval m 5 ≠ lcmInterval n 5 := by
  intro heq
  have hnm : n < m := by omega
  have hsq := collision_gcd_sq_lt hnm heq
  let d := (n+3).gcd (m+3)
  let q := (n+3)/d
  change q ≤ 8 at hden
  change d^2 < 48*q at hsq
  have hx : q*d = n+3 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd : d ≤ 20 := by nlinarith
  have hnle : n+3 ≤ 8*20 := by rw [← hx]; exact Nat.mul_le_mul hden hd
  obtain ⟨r, hr, _, hpos, _⟩ := collision_approximation hnm heq
  have hhi := (admissible_root_spec hr).2.2.1
  have hxpos : (0:ℝ) < (n:ℝ)+3 := by positivity
  have hfrac : ((m:ℝ)+3)/((n:ℝ)+3) < 2 := by linarith
  have hcent := (div_lt_iff₀ hxpos).mp hfrac
  have hmle : m+3 < 2*(n+3) := by exact_mod_cast hcent
  exact check_sound checked (by omega) hsep heq

#print axioms check_sound
#print axioms disjoint_five_of_reduced_den_le_eight

end JSP550Bounded
