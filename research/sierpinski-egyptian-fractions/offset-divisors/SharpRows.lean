import OffsetNineteen
import SharpRowCore

/-! Apply the core finite-residue theorem to the actual modulus-19 witness. -/
namespace Sierpinski.SharpRows
open OffsetNineteen

private theorem product_eq (L : List ℕ) : product L=L.prod := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [product,List.prod_cons,ih]

theorem sharp_non_cubic_bound {row n : ℕ} (hr : row ∈ ([1,2,7,8,10,11,12] : List ℕ))
    (hall : ∀ d : ℕ, d∣n → possible row (d%19)=true)
    (L : List ℕ) (hprod : L.prod∣n)
    (hnon : ∀ q∈L, ¬cubic (q%19)) : L.length≤limit row :=
  countCore hr hall L (by simpa only [product_eq] using hprod) hnon

/-- Every actual denominator lacking a bounded weighted witness obeys these
sharp row-wise restrictions for every selected list of non-cubic factors. -/
theorem obstruction {p : ℕ} (hclass : p%278460=1) (hp : 10≤p)
    (hm : (7558 : ℕ).testBit (p%19)=true)
    (hfail : ¬∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b))
    (L : List ℕ) (hprod : L.prod ∣ (p+19)/20)
    (hnon : ∀ q∈L, ¬cubic (q%19)) : L.length≤limit (p%19) := by
  have hr : ∀ j : Fin 19, (7558 : ℕ).testBit j.val=true →
      j.val∈([1,2,7,8,10,11,12] : List ℕ) := by decide +kernel
  apply sharp_non_cubic_bound (hr ⟨p%19,Nat.mod_lt _ (by decide)⟩ hm) _ L hprod hnon
  by_contra h
  apply hfail
  exact residual hclass hp hm (fun hrow => False.elim (h hrow))

end Sierpinski.SharpRows
