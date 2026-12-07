import CollinearFourAnchor

namespace Erdos132.TwelveSingleton.CollinearFourAnchor
open Finset
open scoped Classical

def permitted (q : ℝ) (p z : ℝ × ℝ) : Prop :=
  let d := (p.1-z.1)^2 + (p.2-z.2)^2
  d=1 ∨ d=4 ∨ d=9 ∨ d=16 ∨ d=q

private theorem without_free {q : ℝ} (p : ℝ × ℝ)
    (raw : possible q (4*p.1) (16*p.2^2)) (nf : p ≠ (1,0)) :
    (q=25 ∧ (p=(-1,0) ∨ p=(5,0))) ∨ (q=36 ∧ p=(6,0)) ∨
      (q=6 ∧ 4*p.1=14 ∧ 16*p.2^2=60) := by
  have axis (h : 16*p.2^2=0) : p.2=0 :=
    (sq_eq_zero_iff).mp (by linarith)
  rcases raw with ⟨x,y⟩ | ⟨q0,x,y⟩ | ⟨q0,x,y⟩ | h
  · exact (nf (Prod.ext (by change p.1=1; linarith) (axis y))).elim
  · left
    refine ⟨q0,?_⟩
    rcases x with x|x
    · exact Or.inl (Prod.ext (by change p.1 = -1; linarith) (axis y))
    · exact Or.inr (Prod.ext (by change p.1=5; linarith) (axis y))
  · exact Or.inr (Or.inl ⟨q0,Prod.ext (by change p.1=6; linarith) (axis y)⟩)
  · exact Or.inr (Or.inr h)

theorem unique_nonfree {q : ℝ} {p z : ℝ×ℝ} (qp : possible q (4*p.1) (16*p.2^2))
    (qz : possible q (4*z.1) (16*z.2^2)) (np : p≠(1,0)) (nz : z≠(1,0))
    (pair : permitted q p z) : p=z := by
  have a := without_free p qp np
  have b := without_free z qz nz
  rcases a with ⟨r,pa⟩ | ⟨r,pa⟩ | ⟨r,px,py⟩
  · subst q
    rcases b with ⟨_,za⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · rcases pa with rfl|rfl <;> rcases za with rfl|rfl <;> norm_num [permitted] at *
    · norm_num at bad
    · norm_num at bad
  · subst q
    rcases b with ⟨bad,_⟩ | ⟨_,za⟩ | ⟨bad,_⟩
    · norm_num at bad
    · exact pa.trans za.symm
    · norm_num at bad
  · subst q
    rcases b with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,zx,zy⟩
    · norm_num at bad
    · norm_num at bad
    · have x : p.1=z.1 := by linarith
      have product : (p.2-z.2)*(p.2+z.2)=0 := by nlinarith
      rcases mul_eq_zero.mp product with h|h
      · exact Prod.ext x (by linarith)
      · have ys : p.2 = -z.2 := by linarith
        have bad : (p.1-z.1)^2+(p.2-z.2)^2=15 := by rw [x,sub_self,ys]; nlinarith
        change ((p.1-z.1)^2+(p.2-z.2)^2=1 ∨ (p.1-z.1)^2+(p.2-z.2)^2=4 ∨
          (p.1-z.1)^2+(p.2-z.2)^2=9 ∨ (p.1-z.1)^2+(p.2-z.2)^2=16 ∨
          (p.1-z.1)^2+(p.2-z.2)^2=6) at pair
        rw [bad] at pair
        norm_num at pair

/-- At most two sites can extend this collinear four-hue anchor while preserving
a palette of at most five lengths, giving at most six sites including the anchors. -/
theorem at_most_two_external (q : ℝ) (A : Finset (ℝ×ℝ))
    (candidate : ∀ p∈A, possible q (4*p.1) (16*p.2^2))
    (all : ∀ p∈A, ∀ z∈A, p≠z → permitted q p z) : A.card≤2 := by
  classical
  let free : ℝ×ℝ := (1,0)
  have one : (A.erase free).card≤1 := by
    by_contra! large
    obtain ⟨p,hp,z,hz,ne⟩ := one_lt_card.mp large
    obtain ⟨np,pa⟩ := mem_erase.mp hp
    obtain ⟨nz,za⟩ := mem_erase.mp hz
    exact ne (unique_nonfree (candidate _ pa) (candidate _ za) np nz (all _ pa _ za ne))
  by_cases h : free∈A
  · rw [card_erase_of_mem h] at one
    omega
  · rw [erase_eq_of_notMem h] at one
    omega

end Erdos132.TwelveSingleton.CollinearFourAnchor
#print axioms Erdos132.TwelveSingleton.CollinearFourAnchor.unique_nonfree
#print axioms Erdos132.TwelveSingleton.CollinearFourAnchor.at_most_two_external
