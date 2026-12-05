import W34GraphExponent
import W34HallProduct

/-! # Perfect signed graphs over an odd target have elementary two-torsion base -/

namespace W34GraphCosets

open W34GroupSigned W34GraphMoments W34GraphConstraint W34GraphExponent

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem no_two_primary {x : C} (hodd : Odd (Fintype.card C)) (j : ℕ)
    (hx : (2^j : ℕ) • x = 0) : x=0 := by
  exact W34HallProduct.zero_of_coprime_annihilators
    (Nat.Coprime.pow_left j hodd.coprime_two_left) hx (card_nsmul_eq_zero (x:=x))

theorem constant_on_cosets {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) (hodd : Odd (Fintype.card C))
    (b a : B) : f (b+a+a)=f b := by
  let y := f (b+a+a)-f b
  have hk : (2*(Fintype.card B:ℤ)-2) • y=0 := by
    dsimp [y]
    rw [smul_sub,constant_on_double_coset hB3 hS b a,sub_self]
  have hc : (Fintype.card C:ℤ) • y=0 := by simpa using card_nsmul_eq_zero (x:=y)
  have hz : (4:ℤ)=4*(Fintype.card C:ℤ)-
      (Fintype.card B:ℤ)*(2*(Fintype.card B:ℤ)-2) := by
    nlinarith only [target_order hB3 hS]
  have h4 : (4:ℤ) • y=0 := by
    rw [hz,sub_zsmul,mul_zsmul,mul_zsmul,hc,hk]
    simp
  have hn : (2^2:ℕ) • y=0 := by exact_mod_cast h4
  exact sub_eq_zero.mp (no_two_primary hodd 2 hn)

theorem double_base_zero {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) (hodd : Odd (Fintype.card C))
    (a : B) : a+a=0 := by
  let h := a+a
  have hf : f h=f 0 := by simpa [h] using constant_on_cosets hB3 hS hodd 0 a
  have hff : f (h+h)=f 0 := by simpa using constant_on_cosets hB3 hS hodd 0 h
  have hm (x : B) : (x,f x) ∈ labels f := mem_labels.mpr rfl
  have he : (h,f h)+(h,f h)=(0,f 0)+(h+h,f (h+h)) := by
    apply Prod.ext
    · change h+h=0+(h+h)
      rw [zero_add]
    · change f h+f h=f 0+f (h+h)
      rw [hf,hff]
  rcases pair_sum_unique hB3 (hm h) (hm h) (hm 0) (hm (h+h)) he with e | e
  · exact congrArg Prod.fst e.1
  · exact congrArg Prod.fst e.2

end W34GraphCosets
