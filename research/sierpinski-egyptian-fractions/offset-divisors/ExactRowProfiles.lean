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

theorem registered_prime_factor_profiles {p : ℕ} (hbase : p%278460=1)
    (hp : 10≤p) (hm : (7558 : ℕ).testBit (p%19)=true)
    (hfail : ¬∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b)) :
    let T := ((p+19)/20).primeFactorsList
    pure T=true ∨ signature T∈patterns (p%19) := by
  let n := (p+19)/20
  let T := n.primeFactorsList
  have h20 : p%20=1 := by
    rw [←Nat.mod_mod_of_dvd p (by decide : 20∣278460),hbase]
  have hdiv : 20*n=p+19 := by dsimp [n]; omega
  have hn : n≠0 := by omega
  have ht : product T=n := (product_eq T).trans (Nat.prod_primeFactorsList hn)
  have mod19 : n%19=p%19 := by omega
  have tab : ∀ a : Fin 19, (7558 : ℕ).testBit a.val=true →
      a.val∈([1,2,7,8,10,11,12] : List ℕ) := by decide +kernel
  apply classification (tab ⟨p%19,Nat.mod_lt _ (by decide)⟩ hm) T
    (by simpa only [ht] using mod19)
  have hall : ∀ d : ℕ, d∣n → possible (p%19) (d%19)=true := by
    by_contra h
    exact hfail (residual hbase hp hm (fun hall => False.elim (h hall)))
  intro d hd
  exact hall d (ht ▸ hd)

end Sierpinski.ExactRows
