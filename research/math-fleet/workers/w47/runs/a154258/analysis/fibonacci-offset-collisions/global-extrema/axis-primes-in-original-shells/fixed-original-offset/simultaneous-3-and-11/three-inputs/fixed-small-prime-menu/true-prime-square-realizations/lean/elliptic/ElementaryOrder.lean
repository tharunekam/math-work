import EllipticChain
import SmallFactorCurveBound
import KnownOrder

namespace A154258.Elliptic
open KernelPratt Pocklington

theorem prime_of_trace {n q : ℕ} (hn : 2≤n) (hq : q.Prime) (bound : 4*n < (q-1)^2)
    (a b x y w : ZMod n) (eqn : y^2=x^3+a*x+b) (unit : (2*y)*w=1)
    (steps : List (Step (ZMod n))) (checked : CheckedTail a x y q 1 x y steps) : n.Prime := by
  apply prime_of_small_factor_curve_order hn hq bound
  intro l hl divides _
  let : Fact l.Prime := ⟨hl⟩
  let f : ZMod n →+* ZMod l := ZMod.castHom divides (ZMod l)
  obtain ⟨P,dead,live⟩ := survives f eqn unit checked
  exact ⟨shortCurve (f a) (f b),P,dead,live⟩

/-- All prime divisors of the certified order occur among the listed known primes. -/
theorem member_of_dvd_product {q : ℕ} (prime : q.Prime) (ps : List ℕ)
    (known : ∀ p∈ps, p.Prime) (divides : q∣ps.prod) : q∈ps := by
  induction ps with
  | nil =>
    have le : q≤1 := Nat.le_of_dvd (by decide) (by simpa using divides)
    have big := prime.two_le
    omega
  | cons a rest ih =>
    rw [List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left|right
    · have ha := known a (by simp)
      have eq := (Nat.prime_dvd_prime_iff_eq prime ha).mp left
      simp [eq]
    · exact List.mem_cons_of_mem a (ih (fun p h => known p (by simp [h])) right)

theorem prime_from_factor_list {n F w : ℕ} (hn : 1 < n) (positive : 0 < F) (bound : n < F^2)
    (ps : List ℕ) (product : ps.prod=F) (known : ∀ p∈ps, p.Prime)
    (full : (w : ZMod n)^F=1)
    (checks : ∀ q∈ps, ∃ v : ZMod n, ((w : ZMod n)^(F/q)-1)*v=1) : n.Prime := by
  apply prime_of_large_order hn positive bound (w : ZMod n) full
  intro q hq hd
  apply checks q
  exact member_of_dvd_product hq ps known (by simpa only [product] using hd)

#print axioms prime_of_trace
#print axioms prime_from_factor_list
end A154258.Elliptic
