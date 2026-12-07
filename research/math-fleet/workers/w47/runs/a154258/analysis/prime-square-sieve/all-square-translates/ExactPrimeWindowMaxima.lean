module
prelude
public import SunBatchComplete
public import SunUpper1755161Bound
public import SunUpper1860757Bound
public import SquareWindowObstruction

@[expose] public section
namespace SunA154258.ExactPrimeWindowMaxima
open FiniteUpper PrimeSquareGap

def Eligible (n p : Nat) : Prop :=
  Prime p ∧ p%2=1 ∧ ∃ s t, 1<s ∧ 1<t ∧ (value s%2=1 ∨ value t%2=1) ∧
   p+value s+(value t)^2=n

private theorem trial {p : Nat} (hp : Prime p) (d : Nat) (lo : 1<d) (small : d<p) : p%d≠0 := by
  intro eq
  rcases hp.2 d (Nat.dvd_of_mod_eq_zero eq) with one | same <;> omega

/-- Both sides of the extremum at the first neighboring-window exception. -/
theorem first_maximum :
    Eligible 3080590453796 3080585955049 ∧ ∀ p, Eligible 3080590453796 p → p≤3080585955049 := by
  constructor
  · exact ⟨MenuTrial.prime_3080585955049,by decide,33,16,by decide,by decide,
      by decide +kernel,by decide +kernel⟩
  · intro p witness
    obtain ⟨hp,odd,s,t,hs,ht,par,eq⟩ := witness
    have h := Case1755161.sharp_upper value rfl rfl step p s t hs ht odd par eq (trial hp)
    omega

/-- The sharp 6,488,580 lower-window displacement is attained at this input. -/
theorem second_maximum :
    Eligible 3462416801546 3462410124469 ∧ ∀ p, Eligible 3462416801546 p → p≤3462410124469 := by
  constructor
  · exact ⟨MenuTrial.prime_3462410124469,by decide,8,18,by decide,by decide,
      by decide +kernel,by decide +kernel⟩
  · intro p witness
    obtain ⟨hp,odd,s,t,hs,ht,par,eq⟩ := witness
    have h := Case1860757.sharp_upper value rfl rfl step p s t hs ht odd par eq (trial hp)
    omega

/-- Every eligible original pair at this prime root has the full witness required
by the registered exceptional-square clause. -/
theorem first_root_registered (n i j : Nat) (cap : n<(1732051+1)^2)
    (hi : 1<i) (hj : 1<j) (par : value i%2=1 ∨ value j%2=1)
    (eq : 1732051^2+value i+(value j)^2=n) :
    ∃ r s t, r≠1732051^2 ∧ 3≤r ∧ r%2=1 ∧ 1<s ∧ 1<t ∧
      (value s%2=1 ∨ value t%2=1) ∧ r+value s+(value t)^2=n ∧
      ∀ d : Nat, 1<d → d<r → d∣r → 1732051≤d := by
  obtain ⟨r,s,t,hp,odd,hs,ht,eligible,reconstruct,below⟩ :=
    MenuTrial.prime_all_shifts value rfl rfl step i j hi hj par (by omega)
  have lo := hp.1
  refine ⟨r,s,t,by omega,by omega,odd,hs,ht,eligible,by omega,?_⟩
  intro d low high divisor
  rcases hp.2 d divisor with one | same <;> omega

#print axioms first_maximum
#print axioms second_maximum
#print axioms first_root_registered
end SunA154258.ExactPrimeWindowMaxima
