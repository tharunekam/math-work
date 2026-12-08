import SeedOrder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! Attach the actual prime factors and their exact successor valuations to the level-18 seed. -/

set_option exponentiation.threshold 1000000
set_option maxRecDepth 12000

namespace SeedPrimeFactorRows

def half (m : ℕ) := (53^m+1)/2

def rows (m : ℕ) : List (ℕ × ℕ) :=
  (half m).primeFactorsList.map (fun q => (q,(q+1).factorization 53))

theorem twice (m : ℕ) : 2*half m = 53^m+1 := by
  have mod : 53^m%2=1 := by
    simpa only [Nat.ModEq,one_pow,Nat.mod_eq_of_lt (by decide : 1<2)] using
      (show (53 : ℕ) ≡ 1 [MOD 2] by decide).pow m
  unfold half
  omega

theorem half_dvd {m e k : ℕ} (decomp : e=m*k) (odd : Odd k) : half m ∣ half e := by
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
  rw [twice,twice,decomp,pow_mul]
  simpa only [one_pow] using (odd.nat_add_dvd_pow_add_pow (x := 53^m) (y := 1))

theorem factorization (m : ℕ) : 53^m+1=2*((rows m).map Prod.fst).prod := by
  have pos : 0 < 53^m := Nat.pow_pos (by decide)
  have h := twice m
  have nonzero : half m ≠ 0 := by omega
  have lists : (rows m).map Prod.fst = (half m).primeFactorsList := by
    simp [rows,List.map_map,Function.comp_def]
  rw [lists,Nat.prod_primeFactorsList nonzero]
  exact h.symm

theorem member {m : ℕ} {v : ℕ × ℕ} (hv : v ∈ rows m) :
    v.1.Prime ∧ v.1 ∣ half m ∧ v.2=(v.1+1).factorization 53 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  exact ⟨Nat.prime_of_mem_primeFactorsList hq,Nat.dvd_of_mem_primeFactorsList hq,rfl⟩

private theorem fermat {q a : ℕ} (hq : q.Prime) (ha : ¬q∣a) :
    a^(q-1)%q=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have nonzero : (a : ZMod q) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a q).mp h)
  have eqn : a^(q-1)%q=1%q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
    rw [Nat.cast_pow,Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one nonzero
  simpa only [Nat.mod_eq_of_lt hq.one_lt] using eqn

/-- The dyadic progression for either seed degree, using Fermat for its actual
prime divisor. The mod-12 assumption is supplied by unitary successor parity. -/
theorem properties_of {m q : ℕ} (degree : m=262144 ∨ m=786432) (hq : q.Prime)
    (divides : q ∣ half m) (large : 2<q) (ndiv : ¬ q∣53) :
    1<q ∧ q∣53^786432+1 ∧ q%524288=1 := by
  have original : q∣53^m+1 := by rw [← twice]; exact divides.trans (Nat.dvd_mul_left _ _)
  rcases degree with rfl | rfl
  · have inclusion : half 262144 ∣ half 786432 := half_dvd (k := 3) (by decide) (by decide)
    have all : q ∣ 53^786432+1 := by
      rw [← twice]; exact (divides.trans inclusion).trans (Nat.dvd_mul_left _ _)
    have dyadic : q ∣ 53^(2^18)+1 := by
      rw [show (2:ℕ)^18=262144 by decide]
      exact original
    have result := SeedOrder.seed_residue (a := 53) (k := 18) (q := q) large dyadic
      (fermat (q := q) (a := 53) hq ndiv)
    exact ⟨hq.one_lt,all,by simpa only [show (2:ℕ)^(18+1)=524288 by decide] using result⟩
  · have ndiv3 : ¬ q∣53^3 := fun h => ndiv (hq.dvd_of_dvd_pow h)
    have cube : q ∣ (53^(2^18))^3+1 := by
      rw [← pow_mul]
      exact original
    have result := SeedOrder.cube_seed_residue (k := 18) (q := q) large cube
      (fermat (a := (53:ℕ)^3) (q := q) hq ndiv3)
    exact ⟨hq.one_lt,original,by simpa only [show (2:ℕ)^(18+1)=524288 by decide] using result⟩

theorem properties {m q : ℕ} (degree : m=262144 ∨ m=786432) (hq : q.Prime)
    (divides : q ∣ half m) (class12 : q%12=1) :
    1<q ∧ q∣53^786432+1 ∧ q%524288=1 := by
  have hq1 := hq.one_lt
  apply properties_of degree hq divides (by omega)
  intro hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 53)).mp hd with one | same <;> omega

/-- Strip the entire power of 53 from a prime successor in the mod-12 class. -/
theorem form_of {q : ℕ} (two : 2∣q+1) :
    ∃ c, q+1=2*c*53^((q+1).factorization 53) := by
  let s := (q+1).factorization 53
  have dvd53 : 53^s ∣ q+1 := Nat.ordProj_dvd (q+1) 53
  have cop : Nat.Coprime 2 (53^s) := (by decide : Nat.Coprime 2 53).pow_right s
  obtain ⟨c,hc⟩ := cop.mul_dvd_of_dvd_of_dvd two dvd53
  refine ⟨c,?_⟩
  change q+1=2*c*53^s
  rw [hc]
  ac_rfl

theorem form {q : ℕ} (class12 : q%12=1) :
    ∃ c, q+1=2*c*53^((q+1).factorization 53) :=
  form_of (by omega)

end SeedPrimeFactorRows

