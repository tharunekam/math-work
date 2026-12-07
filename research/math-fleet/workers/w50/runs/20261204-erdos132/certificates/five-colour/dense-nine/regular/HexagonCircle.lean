import UnitCircleSpokes
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace Erdos132.HexagonCircle
open Finset ComplexConjugate Erdos132.HeptagonAxis

private theorem inverse_conj (a : ℂ) (unit : Complex.normSq a=1) : conj a=a⁻¹ := by
  have nz : a≠0 := by intro e; simp [e] at unit
  apply mul_left_cancel₀ nz
  simpa [unit,nz] using Complex.mul_conj a

theorem normalized_chord (a b : ℂ) (ua : Complex.normSq a=1) (ub : Complex.normSq b=1) :
    (Complex.normSq (a-b):ℂ)=2-a/b-b/a := by
  rw [←spoke_norm a b ub]
  unfold spoke
  have prod : a*conj a=1 := by simpa [ua] using Complex.mul_conj a
  rw [prod,inverse_conj a ua]
  simp [div_eq_mul_inv]
  <;> ring

private theorem double_outer (x a b : ℂ) (ua : Complex.normSq a=1) (ub : Complex.normSq b=1)
    (ne : a≠b) (centre : Complex.normSq x=4)
    (sa : Complex.normSq (x-a)=4) (sb : Complex.normSq (x-b)=4) :
    4*Complex.normSq (a-b)=15 := by
  let y := conj x
  have an : a≠0 := by intro e; simp [e] at ua
  have bn : b≠0 := by intro e; simp [e] at ub
  have xy : x*y=4 := by simpa [y,centre] using Complex.mul_conj x
  have left : spoke x y a=4 := by rw [spoke_norm x a ua,sa]; norm_num
  have right : spoke x y b=4 := by rw [spoke_norm x b ub,sb]; norm_num
  have axis := equal_spokes_axis an bn ne (left.trans right.symm)
  have sum : y*(a+b)=1 := by
    unfold spoke at left
    rw [xy,axis] at left
    field_simp [an] at left
    apply mul_left_cancel₀ an
    linear_combination -left
  have weight : y^2*(a*b)=4 := by rw [axis] at xy; linear_combination xy
  have sq : 4*(a+b)^2=a*b := by
    calc _ = (y^2*(a*b))*(a+b)^2 := by rw [weight]
         _ = a*b*(y*(a+b))^2 := by ring
         _ = a*b := by rw [sum]; ring
  have result : 4*(Complex.normSq (a-b):ℂ)=15 := by
    rw [normalized_chord a b ua ub]
    field_simp [an,bn]
    linear_combination -sq
  exact_mod_cast result

private theorem three_outer (x a b c : ℂ)
    (ua : Complex.normSq a=1) (ub : Complex.normSq b=1) (uc : Complex.normSq c=1)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : Complex.normSq (x-a)=4) (sb : Complex.normSq (x-b)=4)
    (sc : Complex.normSq (x-c)=4) : False := by
  have an : a≠0 := by intro e; simp [e] at ua
  have bn : b≠0 := by intro e; simp [e] at ub
  have cn : c≠0 := by intro e; simp [e] at uc
  have get (v : ℂ) (unit : Complex.normSq v=1) (isFour : Complex.normSq (x-v)=4) :
      spoke x (conj x) v=4 := by rw [spoke_norm x _ unit,isFour]; norm_num
  have first := equal_spokes_axis an bn ab ((get a ua sa).trans (get b ub sb).symm)
  have second := equal_spokes_axis an cn ac ((get a ua sa).trans (get c uc sc).symm)
  have nonzero : conj x≠0 := by
    intro e
    have x0 : x=0 := by simpa [e] using first
    simpa [x0,ua] using sa
  exact bc (mul_left_cancel₀ (mul_ne_zero nonzero an) (first.symm.trans second))

/-- Insert the centre into any finite unit-circle configuration avoiding the
squared chord 15/4. Every circle of radius two hits the resulting set at most twice. -/
theorem diameter_degree (C : Finset ℂ)
    (unit : ∀ a∈C, Complex.normSq a=1)
    (forbidden : ∀ a∈C, ∀ b∈C, a≠b → 4*Complex.normSq (a-b)≠15) (x : ℂ) :
    ((insert 0 C).filter (fun a => Complex.normSq (x-a)=4)).card≤2 := by
  classical
  let N := C.filter (fun v => Complex.normSq (x-v)=4)
  let N' := (insert 0 C).filter (fun v => Complex.normSq (x-v)=4)
  have members {a : ℂ} (h : a∈N) : a∈C ∧ Complex.normSq (x-a)=4 := mem_filter.mp h
  by_cases centre : Complex.normSq x=4
  · have one : N.card≤1 := by
      apply card_le_one.mpr
      intro a ha b hb
      by_contra ne
      have aa := members ha
      have bb := members hb
      exact forbidden a aa.1 b bb.1 ne (double_outer x a b (unit _ aa.1) (unit _ bb.1) ne centre aa.2 bb.2)
    have sub : N' ⊆ insert 0 N := by
      intro a h
      obtain ⟨old,hit⟩ := mem_filter.mp h
      rcases mem_insert.mp old with equal|inside
      · exact mem_insert.mpr (Or.inl equal)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨inside,hit⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  · have sub : N' ⊆ N := by
      intro a h
      obtain ⟨old,hit⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨?_,hit⟩
      rcases mem_insert.mp old with equal|inside
      · subst a; exact False.elim (centre (by simpa using hit))
      · exact inside
    apply (card_le_card sub).trans
    by_contra! bad
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp bad
    have aa := members ha
    have bb := members hb
    have cc := members hc
    exact three_outer x a b c (unit _ aa.1) (unit _ bb.1) (unit _ cc.1) ab ac bc aa.2 bb.2 cc.2

end Erdos132.HexagonCircle
#print axioms Erdos132.HexagonCircle.diameter_degree
