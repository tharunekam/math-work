import MirrorSieve
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The sieve uses only polynomial identities, transported integrally through
the cyclotomic polynomial. No embedding of the complex field in a finite
field is used. Both the genuine row primes and root orders are checked. -/

open Polynomial
open scoped IntermediateField

namespace Erdos132.MirrorSieve

theorem primes {r : Row} (hr : r ∈ rows) : r.p.Prime := by
  have all : rows.all (fun s => decide s.p.Prime) = true := by decide +kernel
  simpa using (List.all_eq_true.mp all r hr)

private theorem cast_power (r : Row) (k : ℕ) :
    (power r k : ZMod r.p) = (r.g : ZMod r.p)^k := by simp [power]

theorem primitive {r : Row} (hr : r ∈ rows) (hn : 0<r.n) :
    IsPrimitiveRoot (r.g : ZMod r.p) r.n := by
  have hp := primes hr
  letI : NeZero r.p := ⟨hp.ne_zero⟩
  have cert := List.all_eq_true.mp actual_orders r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at cert
  apply IsPrimitiveRoot.mk_of_lt _ hn
  · rw [← cast_power,cert.1,Nat.cast_one]
  · intro l l0 ll root
    have mem : l-1 ∈ List.range (r.n-1) := List.mem_range.mpr (by omega)
    have ne := List.all_eq_true.mp cert.2 (l-1) mem
    have add : l-1+1=l := by omega
    have hne : power r l ≠ 1 := by simpa [add] using ne
    apply hne
    rw [← cast_power] at root
    have val := congrArg ZMod.val root
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos),
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, power] using val

/-- Transfer of an integer-polynomial zero by divisibility by Φ_n over ℤ. -/
theorem transfer {K F : Type*} [Field K] [CharZero K] [Field F] {n : ℕ}
    (hn : 0<n) {z : K} {g : F} (hz : IsPrimitiveRoot z n) (hg : IsPrimitiveRoot g n)
    (P : ℤ[X]) (zero : aeval z P = 0) : aeval g P = 0 := by
  have div : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hz hn]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) zero
  obtain ⟨Q,hQ⟩ := div
  have root : aeval g (cyclotomic n ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map,IsRoot.def] using hg.isRoot_cyclotomic hn
  rw [hQ,map_mul,root,zero_mul]

def poly (n a : ℕ) (bar : Bool) : ℤ[X] :=
  X ^ exponent n a bar + X ^ exponent n (3*a) bar -
    X ^ exponent n (2*a) bar - X ^ exponent n (n/6) bar

private theorem field_value (r : Row) (a : ℕ) (bar : Bool) (hp : 0<r.p) :
    (value r a bar : ZMod r.p) = aeval (r.g : ZMod r.p) (poly r.n a bar) := by
  let v (k : ℕ) := power r (exponent r.n k bar)
  have hlt k : v k < r.p := Nat.mod_lt _ hp
  have h1 : v (2*a) ≤ v a + v (3*a) + 2*r.p := by have := hlt (2*a); omega
  have h2 : v (r.n/6) ≤ v a + v (3*a) + 2*r.p - v (2*a) := by
    have := hlt (r.n/6); have := hlt (2*a); omega
  change (((v a + v (3*a) + 2*r.p - v (2*a) - v (r.n/6)) % r.p : ℕ) : ZMod r.p) = _
  simp [ZMod.natCast_mod,Nat.cast_sub h1,Nat.cast_sub h2,v,cast_power,poly]

/-- A torsion quotient of the two mirror polynomial values inside Q(ζ_n)
has order dividing 2n. This bound works without the even-conductor sharpening. -/
theorem torsion_equation {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0<n)
    {z : K} (hz : IsPrimitiveRoot z n) (P Q : ℤ[X])
    (nonzero : aeval z Q ≠ 0) {l : ℕ} (hl : l ≠ 0)
    (ht : IsPrimitiveRoot (aeval z P / aeval z Q) l) :
    (aeval z P)^(2*n) = (aeval z Q)^(2*n) := by
  let E := ℚ⟮z⟯
  have integral : IsIntegral ℚ z := by
    use X ^ n - 1
    constructor
    · exact monic_X_pow_sub_C 1 hn.ne'
    · simp only [eval₂_sub,eval₂_X_pow,eval₂_one,hz.pow_eq_one,sub_self]
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional integral
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : NeZero n := ⟨hn.ne'⟩
  letI : IsCyclotomicExtension {n} ℚ E := by
    change IsCyclotomicExtension {n} ℚ (ℚ⟮z⟯).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic integral.isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  let zz : E := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
  let unit : E := aeval zz P / aeval zz Q
  have eval_cast (S : ℤ[X]) : ((aeval zz S : E) : K) = aeval z S := by
    change E.val (aeval zz S) = aeval z S
    induction S using Polynomial.induction_on' with
    | add U V hu hv => simp [hu,hv]
    | monomial k c => simp [aeval_monomial, Algebra.smul_def, zz]
  have uc : (unit : K) = aeval z P / aeval z Q := by
    change ((aeval zz P : E) : K) / ((aeval zz Q : E) : K) = _
    rw [eval_cast,eval_cast]
  have hu : IsPrimitiveRoot unit l := by
    constructor
    · apply Subtype.ext
      change (unit : K)^l=1
      rw [uc,ht.pow_eq_one]
    · intro k hk
      apply ht.dvd_of_pow_eq_one k
      rw [←uc]
      exact congrArg Subtype.val hk
  have div := IsPrimitiveRoot.dvd_of_isCyclotomicExtension n hu hl
  have pow1 := (ht.pow_eq_one_iff_dvd _).mpr div
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nonzero)] at pow1
  exact pow1

/-- A characteristic-zero solution of the univariate test belongs to the
seven numerically certified exceptional rows. -/
theorem seven_of_equation {K : Type*} [Field K] [CharZero K] {r : Row}
    (hr : r ∈ rows) (hn : 0<r.n) {z : K} (hz : IsPrimitiveRoot z r.n)
    (a : ℕ) (ha : a ∈ points r)
    (eq : (aeval z (poly r.n a false))^(2*r.n) = (aeval z (poly r.n a true))^(2*r.n)) :
    (r.n,a) ∈ seven := by
  letI : Fact r.p.Prime := ⟨primes hr⟩
  letI : NeZero r.p := ⟨(primes hr).ne_zero⟩
  have hg := primitive hr hn
  let P := poly r.n a false ^ (2*r.n) - poly r.n a true ^ (2*r.n)
  have ez : aeval z P = 0 := by simp [P,eq]
  have field := transfer hn hz hg P ez
  simp only [P,map_sub,map_pow,sub_eq_zero] at field
  have cast (b : Bool) := field_value r a b (primes hr).pos
  rw [← cast false, ← cast true, ← Nat.cast_pow, ← Nat.cast_pow] at field
  have same := congrArg ZMod.val field
  have pass : powerTest r a = true := by simpa [powerTest,ZMod.val_natCast] using same
  rw [← one_split_prime_each]
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,pass⟩,rfl⟩⟩

end Erdos132.MirrorSieve

#print axioms Erdos132.MirrorSieve.primitive
#print axioms Erdos132.MirrorSieve.transfer
#print axioms Erdos132.MirrorSieve.torsion_equation
#print axioms Erdos132.MirrorSieve.seven_of_equation
