module

public import OccupancyWeights
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Filter Asymptotics Finset
open scoped Topology BigOperators

namespace A154258.Occupancy

/-- Primes in the reduced residual class, translated by one admissible
Fibonacci shift, give distinct genuine Sun inputs throughout a proportional
window. Its endpoints may be any fixed positive reals with positive gap. -/
theorem seed_occupancy {q a R s t : ℕ} (hq : 0<q) (haq : a<q)
    (hs : 1<s) (ht : 1<t) (hpar : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hclass : (a+(Nat.fib s+Nat.fib t^2))%q=R)
    (hw : ∀ u v : ℝ, 0<u → u<v → ∀ᶠ x : ℝ in atTop,
      (v-u)*x/(2*(q.totient:ℝ)) ≤ (primeWindow q a (u*x) (v*x)).card*Real.log (v*x))
    (A B : ℝ) (hA : 0<A) (hAB : A<B) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, ∃ ns : Finset ℕ,
      c*x ≤ ns.card*Real.log (B*x) ∧ ∀ n ∈ ns,
        A*x < (n:ℝ) ∧ (n:ℝ) ≤ B*x ∧ 300<n ∧ n%q=R ∧
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ 1<s ∧ 1<t ∧
          (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p+Nat.fib s+Nat.fib t^2=n := by
  classical
  let S := Nat.fib s + Nat.fib t^2
  let u := (2*A+B)/3
  let v := (A+2*B)/3
  have hAu : A<u := by dsimp [u]; linarith
  have huv : u<v := by dsimp [u,v]; linarith
  have hvB : v<B := by dsimp [v]; linarith
  have hu := hA.trans hAu
  have hv := hu.trans huv
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  refine ⟨(v-u)/(2*(q.totient:ℝ)),div_pos (sub_pos.mpr huv) (mul_pos (by norm_num) hφ),?_⟩
  filter_upwards [hw u v hu huv,eventually_gt_atTop (301/u),
    eventually_ge_atTop ((S:ℝ)/(B-v)),eventually_gt_atTop (0:ℝ)] with x hnum hx301 hxS hx
  let ps := primeWindow q a (u*x) (v*x)
  let ns := ps.image fun p => p+S
  have hcard : ns.card=ps.card := card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)
  have hsum : v*x+(S:ℝ) ≤ B*x := by
    have := (div_le_iff₀ (sub_pos.mpr hvB)).mp hxS
    linarith only [this,sub_mul B v x,mul_comm x (B-v)]
  have hlarge : (301:ℝ)<u*x := by
    simpa [mul_comm] using (div_lt_iff₀ hu).mp hx301
  have hlog : Real.log (v*x) ≤ Real.log (B*x) :=
    Real.log_le_log (mul_pos hv hx) (mul_le_mul_of_nonneg_right hvB.le hx.le)
  refine ⟨ns,?_,?_⟩
  · rw [hcard]
    calc
      (v-u)/(2*(q.totient:ℝ))*x = (v-u)*x/(2*(q.totient:ℝ)) := by ring
      _ ≤ ps.card*Real.log (v*x) := hnum
      _ ≤ ps.card*Real.log (B*x) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hprime,hpmod,hlo,hhi⟩ := mem_primeWindow (mul_nonneg hu.le hx.le) (mul_nonneg hv.le hx.le) hp
    have hbig : 301<p := by exact_mod_cast hlarge.trans hlo
    have residue : (p+S)%q=R := by
      calc
        (p+S)%q = (p%q+S%q)%q := Nat.add_mod .. 
        _ = (a%q+S%q)%q := by rw [hpmod,Nat.mod_eq_of_lt haq]
        _ = R := (Nat.add_mod a S q).symm.trans hclass
    have l := (mul_lt_mul_of_pos_right hAu hx).trans hlo
    refine ⟨?_,?_,by omega,residue,p,hprime,hprime.odd_of_ne_two (by omega),hs,ht,hpar,?_⟩
    · push_cast
      linarith [Nat.cast_nonneg (α := ℝ) S]
    · push_cast
      linarith
    · dsimp [S]
      omega

end A154258.Occupancy

#print axioms A154258.Occupancy.seed_occupancy
