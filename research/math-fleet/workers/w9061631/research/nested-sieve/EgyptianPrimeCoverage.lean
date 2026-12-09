import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-! Exact two-term representability at a prime, and the universal
three-term congruence construction for every positive numerator. -/

namespace EgyptianPrimeCoverage

def TwoTerms (m p : ℕ) : Prop :=
  ∃ x y : ℕ, 0<x ∧ 0<y ∧ m*x*y=p*(x+y)

/-- Away from primes dividing the numerator, only the residue minus one
permits two positive unit fractions when the numerator exceeds two. -/
theorem two_terms_iff {m p : ℕ} (large : 2 < m) (hp : p.Prime) (cop : m.Coprime p) :
    TwoTerms m p ↔ m∣p+1 := by
  constructor
  · rintro ⟨x,y,hx,hy,eqn⟩
    have ppos := hp.pos
    have lx : p < m*x := by
      by_contra! small
      have bound := Nat.mul_le_mul_right y small
      nlinarith only [bound,eqn,Nat.mul_pos ppos hx]
    have ly : p < m*y := by
      by_contra! small
      have bound := Nat.mul_le_mul_right x small
      nlinarith only [bound,eqn,Nat.mul_pos ppos hy]
    let u := m*x-p
    let v := m*y-p
    have eu : u+p=m*x := Nat.sub_add_cancel lx.le
    have ev : v+p=m*y := Nat.sub_add_cancel ly.le
    have uv : u*v=p^2 := by
      have left : (u+p)*(v+p)=m*(p*(x+y)) := by rw [eu,ev,←eqn]; ring
      have right : p*(u+p)+p*(v+p)=m*(p*(x+y)) := by rw [eu,ev]; ring
      nlinarith only [left,right]
    obtain ⟨a,small,ua⟩ := (Nat.dvd_prime_pow hp).mp (show u∣p^2 from ⟨v,uv.symm⟩)
    interval_cases a
    · simp only [pow_zero] at ua
      exact ⟨x,by omega⟩
    · simp only [pow_one] at ua
      have md : m∣2*p := ⟨x,by omega⟩
      have impossible := Nat.le_of_dvd (by decide : 0<2) (cop.dvd_of_dvd_mul_right md)
      omega
    · have one : v=1 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
        simpa only [ua,mul_one] using uv
      exact ⟨y,by omega⟩
  · rintro ⟨x,eqx⟩
    have hx : 0<x := by
      by_contra! small
      have zero : x=0 := by omega
      simp [zero] at eqx
    exact ⟨x,p*x,hx,Nat.mul_pos hp.pos hx,by rw [←eqx]; ring⟩

/-- The recipes x,t*p*x,t*p*x/q are valid whenever q divides the product
p*x and q+1 is a multiple t of the offset m*x−p. -/
theorem three_term_class {m p f q t x : ℕ} (hp : 0<p) (hx : 0<x) (ht : 0<t)
    (offset : m*x=p+f) (next : f*t=q+1) (div : q∣p*x) :
    ∃z : ℕ, p*x=q*z ∧ 0<t*z ∧
      m*x*(t*(p*x))*(t*z)=p*(x*(t*(p*x))+x*(t*z)+(t*(p*x))*(t*z)) := by
  obtain ⟨z,hz⟩ := div
  have nz : 0<z := by
    by_contra! small
    have zero : z=0 := by omega
    have impossible := Nat.mul_pos hp hx
    simp [zero] at hz
    omega
  refine ⟨z,hz,Nat.mul_pos ht nz,?_⟩
  calc
    _ = p*((t*(p*x))*(t*z))+(f*t)*(p*x)*(t*z) := by rw [offset]; ring
    _ = p*(x*(t*(q*z))+x*(t*z)+(t*(p*x))*(t*z)) := by rw [next]; ring
    _ = _ := by rw [←hz]

end EgyptianPrimeCoverage
