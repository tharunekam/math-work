import SingletonCircleCubes

namespace Erdos132.TwoAnchorAlternatives
open Erdos132.CircleCubes (XY dSq)

def centre (p q : XY) : ℝ := (p.1-q.1)^2+p.2^2+q.2^2

theorem anchor_data {h : ℝ} (hn : h≠0) {p p' : XY}
    (u : dSq p (0,0)=dSq p' (0,0)) (v : dSq p (h,0)=dSq p' (h,0)) :
    p.1=p'.1 ∧ p.2^2=p'.2^2 := by
  simp only [dSq,sub_zero] at u v
  have prod : h*(p.1-p'.1)=0 := by linear_combination (u-v)/2
  have xx : p.1=p'.1 := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hn)
  exact ⟨xx,by rw [xx] at u; linarith⟩

theorem radius_polynomial (p q : XY) :
    (dSq p q-centre p q)^2=4*p.2^2*q.2^2 := by
  simp only [dSq,centre]
  ring

theorem second_square {h : ℝ} (hn : h≠0) (p q p' q' : XY)
    (p0 : dSq p (0,0)=dSq p' (0,0)) (ph : dSq p (h,0)=dSq p' (h,0))
    (q0 : dSq q (0,0)=dSq q' (0,0)) (qh : dSq q (h,0)=dSq q' (h,0)) :
    dSq p' q'=dSq p q ∨ dSq p' q'=2*centre p q-dSq p q := by
  obtain ⟨p1,p2⟩ := anchor_data hn p0 ph
  obtain ⟨q1,q2⟩ := anchor_data hn q0 qh
  have cc : centre p q=centre p' q' := by unfold centre; rw [p1,q1,p2,q2]
  have a := radius_polynomial p q
  have b := radius_polynomial p' q'
  rw [←cc,←p2,←q2] at b
  have product : (dSq p' q'-dSq p q)*(dSq p' q'-(2*centre p q-dSq p q))=0 := by
    linear_combination b-a
  rcases mul_eq_zero.mp product with hu|hv
  · exact Or.inl (sub_eq_zero.mp hu)
  · exact Or.inr (sub_eq_zero.mp hv)

def sameRanges (h : ℝ) (p q : XY) : Prop :=
  dSq p (0,0)=dSq q (0,0) ∧ dSq p (h,0)=dSq q (h,0)

theorem unique_new_square {h : ℝ} (hn : h≠0) (p q a b c d : XY)
    (pa : sameRanges h p a) (qb : sameRanges h q b)
    (pc : sameRanges h p c) (qd : sameRanges h q d)
    (first : dSq a b≠dSq p q) (second : dSq c d≠dSq p q) : dSq a b=dSq c d := by
  have s := (second_square hn p q a b pa.1 pa.2 qb.1 qb.2).resolve_left first
  have t := (second_square hn p q c d pc.1 pc.2 qd.1 qd.2).resolve_left second
  exact s.trans t.symm

end Erdos132.TwoAnchorAlternatives

#print axioms Erdos132.TwoAnchorAlternatives.anchor_data
#print axioms Erdos132.TwoAnchorAlternatives.second_square
#print axioms Erdos132.TwoAnchorAlternatives.unique_new_square
