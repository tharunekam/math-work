import lemmas.PrimitiveFermat
import lemmas.PrimitiveBinaryNorm

/-! Odd inert valuations occur in pairs in a positive one-mod-four residual. -/
namespace SunInertCompanion
open PrimitiveSelector

/-- An inert prime with an exact odd exponent in the residual. -/
def Obstructs (p r : Nat) : Prop :=
  PrimeByDivisors p ∧ p%4=3 ∧ ∃ k u : Nat, r=p^(2*k+1)*u ∧ ¬p∣u

private theorem oddPowerMod {p : Nat} (hp : p%4=3) (k : Nat) : p^(2*k+1)%4=3 := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, Nat.pow_add, Nat.mul_mod, ih, Nat.pow_mod p, hp]

private theorem dividesOddPower (p k : Nat) : p ∣ p^(2*k+1) := by
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

/-- From one obstructing prime, extract a second and a divisor equal to their product. -/
theorem companion {r p : Nat} (hr : r%4=1) (hp : Obstructs p r) :
    ∃ q, q≠p ∧ Obstructs q r ∧ p*q ∣ r := by
  obtain ⟨primeP, inertP, k, u, splitP, reducedP⟩ := hp
  have hu : u%4=3 := by
    rw [splitP, Nat.mul_mod, oddPowerMod inertP] at hr
    omega
  obtain ⟨q, primeQ, inertQ, j, v, splitQ, reducedQ⟩ := existsOddInertFactor u hu
  have qDiv : q ∣ u := splitQ ▸ Nat.dvd_trans (dividesOddPower q j) (Nat.dvd_mul_right _ _)
  have different : q ≠ p := by rintro rfl; exact reducedP qDiv
  have noDiv : ¬ q ∣ p := by
    intro h
    rcases primeP.2 q h with h | h
    · have := primeQ.1; omega
    · exact different h
  have unit : q.Coprime p := by
    rcases primeQ.2 (q.gcd p) (Nat.gcd_dvd_left q p) with h | h
    · exact h
    · exact False.elim (noDiv (h ▸ Nat.gcd_dvd_right q p))
  have reduced : ¬ q ∣ p^(2*k+1)*v :=
    fun h => reducedQ ((unit.pow_right _).dvd_of_dvd_mul_left h)
  refine ⟨q, different, ⟨primeQ, inertQ, j, p^(2*k+1)*v, ?_, reduced⟩, ?_⟩
  · rw [splitP, splitQ]
    ac_rfl
  · rw [splitP]
    exact Nat.mul_dvd_mul (dividesOddPower p k) qDiv

/-- The smaller member of the obstructing pair lies strictly below the square root. -/
theorem obstruction_iff_small {r : Nat} (hr : r%4=1) :
    (∃ p, Obstructs p r) ↔ ∃ p, p*p < r ∧ Obstructs p r := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨q,different,hq,divides⟩ := companion hr hp
    have bound := Nat.le_of_dvd (by omega : 0<r) divides
    have pp := hp.1.1
    have qp := hq.1.1
    rcases Nat.lt_or_gt_of_ne different with less | greater
    · exact ⟨q,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right less (by omega)) bound,hq⟩
    · exact ⟨p,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left greater (by omega)) bound,hp⟩
  · rintro ⟨p,_,h⟩
    exact ⟨p,h⟩

/-- An odd exact inert valuation rules out a binary norm regardless of the other factors. -/
theorem excludes_norm {r p : Nat} (h : Obstructs p r) (x y : Nat) : r ≠ x^2+y^2 := by
  obtain ⟨prime, inert, k, u, split, indiv⟩ := h
  refine oddExactExcludesBinaryNorm prime.1 (primeBinaryNormCoordinates prime inert) ⟨u,split⟩ ?_ x y
  intro hd
  rw [split] at hd
  change p^(2*k+1)*p ∣ p^(2*k+1)*u at hd
  have pos := prime.1
  exact indiv (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) hd)

end SunInertCompanion
