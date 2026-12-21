import ExactRowCore
import OffsetNineteen
import Mathlib.Data.Nat.Factors

/-! The complete finite classification applies to the genuine prime factors
of (p+19)/20 in any exception to the registered positive-witness conclusion. -/
namespace Sierpinski.ExactRows
open OffsetNineteen SharpRows

private theorem product_eq (T : List ℕ) : product T=T.prod := by
  induction T with
  | nil => rfl
  | cons x xs h => simp only [product,List.prod_cons,h]

theorem registered_prime_factor_profiles_strong {p : ℕ} (hbase : p%278460=1)
    (hp : 10≤p) (hm : (7558 : ℕ).testBit (p%19)=true)
    (hfail : ¬∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b)) :
    let T := ((p+19)/20).primeFactorsList
    pure T=true ∨ signature T∈remainingPatterns (p%19) := by
  let n := (p+19)/20
  let T := n.primeFactorsList
  have h20 : p%20=1 := by
    rw [←Nat.mod_mod_of_dvd p (by decide : 20∣278460),hbase]
  have hdiv : 20*n=p+19 := by dsimp [n]; omega
  have hn : n≠0 := by omega
  have ht : product T=n := (product_eq T).trans (Nat.prod_primeFactorsList hn)
  have mod19 : n%19=p%19 := by
    have h : 20*n ≡ 1*n [MOD 19] := Nat.ModEq.mul_right n (by decide : 20≡1 [MOD 19])
    calc
      n%19 = (20*n)%19 := by simpa only [Nat.one_mul] using h.symm
      _ = (p+19)%19 := congrArg (fun u : ℕ => u%19) hdiv
      _ = p%19 := Nat.add_mod_right _ _
  have tab : ∀ a : Fin 19, (7558 : ℕ).testBit a.val=true →
      a.val∈([1,2,7,8,10,11,12] : List ℕ) := by decide +kernel
  have hall : ∀ d : ℕ, d∣n → possible (p%19) (d%19)=true := by
    by_contra h
    exact hfail (residual hbase hp hm (fun ho => False.elim (h ho)))
  have hr := classification_with_pair (tab ⟨p%19,Nat.mod_lt _ (by decide)⟩ hm) T
    (by simpa only [ht] using mod19)
    (fun d hd => hall d (ht ▸ hd))
  rcases hr with only | finite | ⟨s,t,d,e,hs,ht',hd,he,eq⟩
  · exact Or.inl only
  · exact Or.inr finite
  · have hd4 : s*d∣4*n := Nat.mul_dvd_mul hs (ht ▸ hd)
    have he4 : t*e∣4*n := Nat.mul_dvd_mul ht' (ht ▸ he)
    have hmod : s*d+t*e ≡ s*(d%19)+t*(e%19) [MOD 19] :=
      (Nat.ModEq.mul_left s (Nat.mod_modEq d 19).symm).add
        (Nat.ModEq.mul_left t (Nat.mod_modEq e 19).symm)
    change (s*d+t*e)%19=(s*(d%19)+t*(e%19))%19 at hmod
    have h19 : 19∣s*d+t*e := Nat.dvd_of_mod_eq_zero (Eq.trans hmod eq)
    have hoff : 5*(4*n)-p=19 := by omega
    exact (hfail ⟨4*n,by omega,by omega,s*d,t*e,hd4,he4,Or.inl (hoff.symm ▸ h19)⟩).elim

theorem registered_prime_factor_profiles {p : ℕ} (hbase : p%278460=1)
    (hp : 10≤p) (hm : (7558 : ℕ).testBit (p%19)=true)
    (hfail : ¬∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b)) :
    let T := ((p+19)/20).primeFactorsList
    pure T=true ∨ signature T∈patterns (p%19) := by
  rcases registered_prime_factor_profiles_strong hbase hp hm hfail with only | finite
  · exact Or.inl only
  · exact Or.inr (List.mem_filter.mp finite).1

end Sierpinski.ExactRows
