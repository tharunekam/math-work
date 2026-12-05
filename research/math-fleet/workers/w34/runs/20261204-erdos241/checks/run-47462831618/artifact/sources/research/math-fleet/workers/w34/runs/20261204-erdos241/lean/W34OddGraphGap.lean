import W34OddGraphArithmetic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Perfect signed coverage is impossible for an odd graph with at least five labels -/

namespace W34OddGraphGap

open W34GroupSigned W34GraphMoments

theorem surjective_double {B : Type*} [AddCommGroup B] [Fintype B]
    (hodd : Odd (Fintype.card B)) : Function.Surjective (fun a : B => a+a) := by
  intro b
  obtain ⟨k,hk⟩ := hodd
  have h := card_nsmul_eq_zero (x:=b)
  rw [hk,add_nsmul,one_nsmul,mul_nsmul,two_nsmul,smul_add] at h
  refine ⟨-(k • b),?_⟩
  change -(k • b) + -(k • b) = b
  calc
    _ = -(k • b+k • b) := by abel
    _ = b := by rw [eq_neg_of_add_eq_zero_left h,neg_neg]

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem signedSupport_ne_univ_of_odd_graph {f : B → C} (hB3 : IsB3 (labels f))
    (hodd : Odd (Fintype.card B)) (hm : 5 ≤ Fintype.card B) :
    signedSupport (labels f) ≠ Finset.univ := by
  classical
  intro hS
  have hp : IsPGroup 2 (Multiplicative C) := by
    intro y
    refine ⟨2,?_⟩
    change (4:ℕ) • y.toAdd = 0
    exact_mod_cast W34GraphExponent.four_smul_eq_zero hB3 hS (surjective_double hodd) y.toAdd
  obtain ⟨s,hs⟩ := hp.exists_card_eq
  change Nat.card C=2^s at hs
  have ht : Fintype.card C=2^s := by simpa only [Nat.card_eq_fintype_card] using hs
  have horder := W34GraphExponent.target_order hB3 hS
  have hs0 : s≠0 := by
    intro e
    subst s
    norm_num at ht
    rw [ht,Nat.cast_one] at horder
    have hm' : (5:ℤ) ≤ (Fintype.card B:ℤ) := by exact_mod_cast hm
    nlinarith [mul_nonneg (show (0:ℤ)≤(Fintype.card B:ℤ)-5 by omega)
      (show (0:ℤ)≤(Fintype.card B:ℤ) by positivity)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hs0
  have heven : 2 ∣ Fintype.card (B × C) := by
    rw [Fintype.card_prod,ht,hj,pow_succ]
    exact ⟨Fintype.card B*2^j, by ring⟩
  have hd : 2 ∣ Fintype.card (AddChar (B × C) ℂ) := by
    rw [AddChar.card_eq]
    exact heven
  obtain ⟨ψ,hψ⟩ := exists_prime_addOrderOf_dvd_card (G:=AddChar (B × C) ℂ) 2 hd
  have hn : ψ≠0 := by
    rintro rfl
    norm_num at hψ
  have h2 : ψ+ψ=0 := by
    have h := addOrderOf_nsmul_eq_zero ψ
    rwa [hψ,two_nsmul] at h
  have ha : Odd (labels f).card := by rw [W34GraphConstraint.card_labels]; exact hodd
  obtain ⟨z,ho,hz⟩ := W34ParitySquare.square_of_perfect_odd hB3 ha hS hn h2
  rw [W34GraphConstraint.card_labels] at hz
  exact W34OddGraphArithmetic.integer_order_impossible hm ho hz horder ht

end W34OddGraphGap
