import W34GraphCosets

/-! # A perfect signed B3 graph with at least two labels has even target order -/

open scoped BigOperators

namespace W34OddTargetGap

open W34GroupSigned W34GraphMoments W34GraphConstraint W34GraphExponent W34GraphCosets

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem elementary_centroid {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) (hd : ∀ a : B, a+a=0) (r : B) :
    (3*(Fintype.card B:ℤ)-2) • f r =
      (Fintype.card B) • (∑ i : B, f i) + (2:ℤ) • (∑ i : B, f i) := by
  classical
  have hn : -r=r := (eq_neg_of_add_eq_zero_left (hd r)).symm
  have he := graph_fiber_moment hB3 hS r
  simp only [hd,zero_sub,hn,Finset.sum_const,Finset.card_univ] at he
  have hz : (3*(Fintype.card B:ℤ)-2)=(2*(Fintype.card B:ℤ)-2)+(Fintype.card B:ℤ) := by ring
  rw [hz,add_zsmul,← he]
  simp only [natCast_zsmul]
  abel

theorem sixteen_smul_eq_zero {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) (hodd : Odd (Fintype.card C))
    (y : C) : (16:ℤ) • y=0 := by
  have hd := double_base_zero hB3 hS hodd
  have hk := kill_of_constant hS (3*(Fintype.card B:ℤ)-2)
    (fun i => (elementary_centroid hB3 hS hd i).trans (elementary_centroid hB3 hS hd 0).symm) y
  have hc : (Fintype.card C:ℤ) • y=0 := by simpa using card_nsmul_eq_zero (x:=y)
  have hz : (16:ℤ)=18*(Fintype.card C:ℤ)-
      (3*(Fintype.card B:ℤ)-1)*(3*(Fintype.card B:ℤ)-2) := by
    nlinarith only [target_order hB3 hS]
  rw [hz,sub_zsmul,mul_zsmul,mul_zsmul,hc,hk]
  simp

theorem signedSupport_ne_univ_of_odd_target {f : B → C} (hB3 : IsB3 (labels f))
    (hodd : Odd (Fintype.card C)) (hm : 2 ≤ Fintype.card B) :
    signedSupport (labels f) ≠ Finset.univ := by
  intro hS
  have hy (y : C) : y=0 := by
    apply no_two_primary hodd 4
    exact_mod_cast sixteen_smul_eq_zero hB3 hS hodd y
  letI : Subsingleton C := ⟨fun a b => (hy a).trans (hy b).symm⟩
  have h1 : Fintype.card C=1 := Fintype.card_unique
  have h := target_order hB3 hS
  rw [h1] at h
  have hB : (2:ℤ)≤(Fintype.card B:ℤ) := by exact_mod_cast hm
  nlinarith [mul_pos (show (0:ℤ)<(Fintype.card B:ℤ) by omega)
    (show (0:ℤ)<(Fintype.card B:ℤ)-1 by omega)]

end W34OddTargetGap
