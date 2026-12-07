import Mathlib

namespace W9061577.LocalCriterion

def cubic (A B C x : ℤ) : ℤ := A*x^3+B*x^2+C*x

def derivative (A B C x : ℤ) : ℤ := 3*A*x^2+2*B*x+C

private theorem lift_step (A B C p t z a b e q : ℤ)
    (hz : cubic A B C z - t = (q*p)*e)
    (hd : 1-a*derivative A B C z = p*b) :
    cubic A B C (z-(q*p)*a*e)-t =
      ((q*p)*p)*(e*b+(3*A*z+B)*q*(a*e)^2-A*p*q^2*(a*e)^3) := by
  simp only [cubic, derivative] at hz hd ⊢
  linear_combination hz + (q*p*e) * hd

/-- A fixed inverse of the initial derivative lifts an integral root to all prime powers.
The algebra also holds for composite p when the displayed inverse exists. -/
theorem lift_cubic (A B C p t x a b e : ℤ)
    (hd : 1-a*derivative A B C x = p*b) (hx : cubic A B C x-t=p*e)
    (k : ℕ) : ∃ z w v : ℤ, z=x+p*w ∧ cubic A B C z-t=p^(k+1)*v := by
  induction k with
  | zero => exact ⟨x,0,e,by ring,by simpa using hx⟩
  | succ k ih =>
    obtain ⟨z,w,v,hz,hv⟩ := ih
    let b' := b-a*w*(3*A*(z+x)+2*B)
    have hb : 1-a*derivative A B C z=p*b' := by
      dsimp [b']
      rw [hz]
      simp only [derivative] at hd ⊢
      linear_combination hd
    refine ⟨z-(p^k*p)*a*v,w-p^k*a*v,
      v*b'+(3*A*z+B)*p^k*(a*v)^2-A*p*(p^k)^2*(a*v)^3,?_,?_⟩
    · rw [hz]; ring
    · simpa only [pow_succ] using
        lift_step A B C p t z a b' v (p^k) (by simpa only [pow_succ] using hv) hb

/-- Every multiple of eight has a lift z = 1 (mod 4) for z³−z. -/
theorem two_chart (v : ℤ) (k : ℕ) :
    ∃ z u q : ℤ, z=1+4*u ∧ z^3-z-8*v=(2:ℤ)^(k+1)*(8*q) := by
  obtain ⟨u,_,q,_,h⟩ := lift_cubic 8 6 1 2 v v 1 (-6*v-12*v^2)
    (3*v^2+4*v^3) (by unfold derivative; ring) (by unfold cubic; ring) k
  refine ⟨1+4*u,u,q,rfl,?_⟩
  unfold cubic at h
  linear_combination 8*h

theorem three_chart (v : ℤ) (k : ℕ) :
    ∃ z q : ℤ, z^3-z-3*v=(3:ℤ)^(k+1)*q := by
  obtain ⟨z,_,q,_,h⟩ := lift_cubic 1 0 (-1) 3 (3*v) 0 (-1) 0 (-v)
    (by norm_num [derivative]) (by unfold cubic; ring) k
  exact ⟨z,q,by simpa [cubic, sub_eq_add_neg] using h⟩

theorem even_target (n s : ℤ) :
    24*n-2*(2*s)^3+2*(2*s)-6*(2*s)*1^2 =
    8*(3*n-2*s^3-s) := by ring

theorem odd_target (n s : ℤ) :
    24*n-2*(2*s+1)^3+2*(2*s+1) =
    8*(3*n-2*s^3-3*s^2-s) := by ring

theorem cancellation {K : Type*} [CommRing K] (a j : K) :
    a^3-a+((2*j-a)^3-(2*j-a))+((a-2*j)^3-(a-2*j))=a^3-a := by ring

theorem simple_partner {K : Type*} [CommRing K] (z : K) (hz : 3*z^2-1=0) :
    (-2*z)^3-(-2*z)=z^3-z ∧ 3*(-2*z)^2-1=3 := by
  constructor
  · linear_combination (-3*z)*hz
  · linear_combination 4*hz

theorem necessary_divisor (N j r z p : ℤ) (hp : p ∣ j)
    (hs : p ∣ z^3-z+6*j*r^2-(N-2*j^3+2*j)) : p ∣ z^3-z-N := by
  obtain ⟨d, rfl⟩ := hp
  obtain ⟨e, he⟩ := hs
  refine ⟨e-6*d*r^2-2*p^2*d^3+2*d,?_⟩
  linear_combination he

/-- The finite criterion encoded without factoring j. Zero has no list witness. -/
def residueTest (j : ℕ) : Bool :=
  (List.range j).any fun z => z^3 % j == (z+210768) % j

def admissibleThrough320 : List ℕ :=
  [1,2,3,4,6,8,9,12,16,18,19,24,27,29,32,36,38,43,48,54,57,58,64,67,72,76,81,86,87,89,96,97,101,103,107,108,114,116,128,129,131,134,137,139,144,149,152,162,163,171,172,174,178,181,192,194,199,201,202,206,211,214,216,227,228,229,232,233,239,241,243,251,256,257,258,261,262,263,267,268,269,274,277,278,283,288,291,293,298,303,304,309,311,317]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked_residues : (List.range 321).filter residueTest = admissibleThrough320 := by
  decide

theorem checked_count : admissibleThrough320.length = 94 := by decide

end W9061577.LocalCriterion
