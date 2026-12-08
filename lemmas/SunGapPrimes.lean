prelude
import lemmas.PrimitiveInertFactor
import lemmas.PrimitiveFermat
import lemmas.PrimitiveBinaryNorm

namespace SunGapPrimes
open PrimitiveSelector

private def productTo : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*productTo k

private theorem product_pos (k : Nat) : 0<productTo k := by
  induction k with
  | zero => decide
  | succ i ih => exact Nat.mul_pos (by omega) ih

private theorem divides_product {d : Nat} (hd : 0<d) (k : Nat) (bound : d≤k) :
    d ∣ productTo k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : d = k+1
    · subst d; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- A prime congruent to three modulo four above any prescribed bound. -/
theorem unbounded (B : Nat) : ∃ p, B<p ∧ PrimeByDivisors p ∧ p%4=3 := by
  let w := productTo B
  have hpw : 0<w := product_pos B
  obtain ⟨p,pr,h4,k,u,e,_⟩ := existsOddInertFactor (4*w-1) (by omega)
  have hd : p ∣ 4*w-1 := by
    rw [e,Nat.pow_succ]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
  refine ⟨p,?_,pr,h4⟩
  have pp := pr.1
  by_cases h : p≤B
  · have hh : p ∣ 4*w := Nat.dvd_trans (divides_product (by omega) B h) (Nat.dvd_mul_left _ _)
    have one : p ∣ 1 := by simpa only [show 4*w-(4*w-1)=1 by omega] using Nat.dvd_sub hh hd
    have := Nat.le_of_dvd (by decide : 0<1) one
    omega
  · omega

private noncomputable def seq : Nat → Nat
  | 0 => Classical.choose (unbounded 9)
  | i+1 => Classical.choose (unbounded (seq i))

private theorem step (i : Nat) : seq i < seq (i+1) :=
  (Classical.choose_spec (unbounded (seq i))).1

private theorem prop (i : Nat) : PrimeByDivisors (seq i) ∧ seq i%4=3 := by
  cases i with
  | zero => exact (Classical.choose_spec (unbounded 9)).2
  | succ i => exact (Classical.choose_spec (unbounded (seq i))).2

private theorem seq_large (i : Nat) : 9+i < seq i := by
  induction i with
  | zero => exact (Classical.choose_spec (unbounded 9)).1
  | succ i ih => have := step i; omega

private theorem mono {i j : Nat} (h : i<j) : seq i<seq j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have s := step j
    by_cases same : i=j
    · simpa [same] using s
    · exact Nat.lt_trans (ih (by omega)) s

noncomputable def primeAt (L i : Nat) : Nat := seq (L+i)

theorem large (L i : Nat) : 9+L+i < primeAt L i := by
  simpa only [Nat.add_assoc,primeAt] using seq_large (L+i)

theorem prime (L i : Nat) : PrimeByDivisors (primeAt L i) := (prop (L+i)).1
theorem four (L i : Nat) : primeAt L i%4=3 := (prop (L+i)).2

private theorem unit_smaller {p a : Nat} (pr : PrimeByDivisors p) (ha : 0<a) (hlt : a<p) :
    p.Coprime a := by
  rcases pr.2 (p.gcd a) (Nat.gcd_dvd_left p a) with unit|eq
  · exact unit
  · have div := eq ▸ Nat.gcd_dvd_right p a
    exact False.elim ((Nat.not_le_of_lt hlt) (Nat.le_of_dvd ha div))

theorem coprimeEight (L i : Nat) : (primeAt L i).Coprime 8 :=
  unit_smaller (prime L i) (by decide) (by have := large L i; omega)

theorem coprimeDistinct (L : Nat) {i j : Nat} (h : i≠j) :
    (primeAt L i).Coprime (primeAt L j) := by
  by_cases small : i<j
  · exact (unit_smaller (prime L j) (Nat.zero_lt_of_lt (prime L i).1)
      (mono (by omega : L+i<L+j))).symm
  · exact unit_smaller (prime L i) (Nat.zero_lt_of_lt (prime L j).1)
      (mono (by omega : L+j<L+i))

/-- A residue congruent to an inert prime modulo its square is a nonnorm. -/
theorem obstructs {p R : Nat} (pr : PrimeByDivisors p) (h4 : p%4=3)
    (h : R%p^2=p%p^2) (x y : Nat) : R ≠ x^2+y^2 := by
  intro eq
  rw [eq] at h
  have hq := pr.1
  have nested : p ∣ p^2 := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have indiv : p ∣ x^2+y^2 := by
    have reduced := congrArg (fun z : Nat => z%p) h
    simp only [Nat.mod_mod_of_dvd _ nested, Nat.mod_self] at reduced
    exact Nat.dvd_of_mod_eq_zero reduced
  have more : p^2 ∣ x^2+y^2 := by
    simpa using binaryNormEvenStep hq (primeBinaryNormCoordinates pr h4) 0 x y (by simpa using indiv)
  have small : p < p^2 := by
    simpa [Nat.pow_succ] using Nat.mul_lt_mul_of_pos_right hq (by omega : 0<p)
  rw [Nat.mod_eq_zero_of_dvd more, Nat.mod_eq_of_lt small] at h
  omega

#print axioms unbounded
end SunGapPrimes
