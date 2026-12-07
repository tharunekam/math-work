import SingletonCircumradius

namespace Erdos132.CircleCubes

/-- Distinct equal-circle intersections are opposite vertices of a rhombus.
The sum of the squares of the two diagonals is four times the common square. -/
theorem equal_circle_diagonals {a b p q : XY} {r : ℝ} (bases : a≠b) (tips : p≠q)
    (ap : dSq a p=r) (aq : dSq a q=r) (bp : dSq b p=r) (bq : dSq b q=r) :
    dSq a b+dSq p q=4*r := by
  let ux := b.1-a.1
  let uy := b.2-a.2
  let vx := q.1-p.1
  let vy := q.2-p.2
  let wx := p.1+q.1-a.1-b.1
  let wy := p.2+q.2-a.2-b.2
  have ep := ap.trans bp.symm
  have eq := aq.trans bq.symm
  have ea := aq.trans ap.symm
  have eb := bq.trans bp.symm
  unfold dSq at ep eq ea eb
  have uv : ux*vx+uy*vy=0 := by
    dsimp only [ux,uy,vx,vy]
    linear_combination (eq-ep)/2
  have uw : ux*wx+uy*wy=0 := by
    dsimp only [ux,uy,wx,wy]
    linear_combination (ep+eq)/2
  have vw : vx*wx+vy*wy=0 := by
    dsimp only [vx,vy,wx,wy]
    linear_combination (ea+eb)/2
  have gram : (ux*vy-uy*vx)^2+(ux*vx+uy*vy)^2=dSq a b*dSq p q := by
    dsimp only [ux,uy,vx,vy,dSq]
    ring
  have nd : ux*vy-uy*vx≠0 := by
    intro h
    apply (mul_ne_zero (dSq_ne_zero bases) (dSq_ne_zero tips))
    rw [h,uv] at gram
    linarith only [gram]
  have ex : (ux*vy-uy*vx)*wx=0 := by linear_combination vy*uw-uy*vw
  have ey : (ux*vy-uy*vx)*wy=0 := by linear_combination ux*vw-vx*uw
  have hx := (mul_eq_zero.mp ex).resolve_left nd
  have hy := (mul_eq_zero.mp ey).resolve_left nd
  have euler : dSq a p+dSq a q+dSq b p+dSq b q=dSq a b+dSq p q+wx^2+wy^2 := by
    dsimp only [dSq,wx,wy]
    ring
  rw [ap,aq,bp,bq,hx,hy] at euler
  linarith only [euler]

def diamond (a b p q : XY) (d : ℝ) : Prop :=
  dSq a b=d ∧ dSq a p=d ∧ dSq a q=d ∧ dSq b p=d ∧ dSq b q=d

theorem diamond_tip_square {a b p q : XY} {d : ℝ} (ab : a≠b) (pq : p≠q)
    (marked : diamond a b p q d) : dSq p q=3*d := by
  obtain ⟨base,ap,aq,bp,bq⟩ := marked
  have e := equal_circle_diagonals ab pq ap aq bp bq
  linarith only [e,base]

theorem no_field_diamond (F : Subfield ℝ) {a b p q : XY} {d : ℝ} (ab : a≠b) (pq : p≠q)
    (foreign : d∉F) (tip : dSq p q=d ∨ dSq p q∈F) : ¬diamond a b p q d := by
  intro mark
  have eq := diamond_tip_square ab pq mark
  rcases tip with h|h
  · apply foreign
    have hd : d=0 := by linarith only [h,eq]
    rw [hd]
    exact F.zero_mem
  · rw [eq] at h
    have inside := F.div_mem h (F.natCast_mem 3)
    have arith : (3*d)/3=d := by ring
    exact foreign (arith ▸ inside)

theorem no_changed_diamond {a b p q a' b' p' q' : XY} {d d' : ℝ}
    (ab : a≠b) (pq : p≠q) (ab' : a'≠b') (pq' : p'≠q')
    (first : diamond a b p q d) (next : diamond a' b' p' q' d')
    (frozen : dSq p q≠d → dSq p' q'=dSq p q) : d'=d := by
  have h := diamond_tip_square ab pq first
  have k := diamond_tip_square ab' pq' next
  have nz : d≠0 := first.1 ▸ dSq_ne_zero ab
  have different : dSq p q≠d := by intro he; apply nz; linarith only [he,h]
  have unchanged := frozen different
  linarith only [unchanged,h,k]

/-- An exceptional squared-distance graph contains no four-cycle, including
both induced cycles and cycles with additional marked diagonals. -/
theorem no_field_four_cycle (F : Subfield ℝ) {a b p q : XY} {d : ℝ} (ab : a≠b) (pq : p≠q)
    (foreign : d∉F) (base : dSq a b=d ∨ dSq a b∈F) (tip : dSq p q=d ∨ dSq p q∈F)
    (ap : dSq a p=d) (aq : dSq a q=d) (bp : dSq b p=d) (bq : dSq b q=d) : False := by
  have e := equal_circle_diagonals ab pq ap aq bp bq
  apply foreign
  rcases base with u|u <;> rcases tip with v|v
  · have h : d=0 := by linarith only [e,u,v]
    rw [h]
    exact F.zero_mem
  · have h : d=dSq p q/3 := by linarith only [e,u]
    rw [h]
    exact F.div_mem v (F.natCast_mem 3)
  · have h : d=dSq a b/3 := by linarith only [e,v]
    rw [h]
    exact F.div_mem u (F.natCast_mem 3)
  · have h : d=(dSq a b+dSq p q)/4 := by linarith only [e]
    rw [h]
    exact F.div_mem (F.add_mem u v) (F.natCast_mem 4)

theorem no_changed_four_cycle {a b p q a' b' p' q' : XY} {d d' : ℝ}
    (ab : a≠b) (pq : p≠q) (ab' : a'≠b') (pq' : p'≠q')
    (ap : dSq a p=d) (aq : dSq a q=d) (bp : dSq b p=d) (bq : dSq b q=d)
    (ap' : dSq a' p'=d') (aq' : dSq a' q'=d') (bp' : dSq b' p'=d') (bq' : dSq b' q'=d')
    (base : dSq a' b'-dSq a b=0 ∨ dSq a' b'-dSq a b=d'-d)
    (tip : dSq p' q'-dSq p q=0 ∨ dSq p' q'-dSq p q=d'-d) : d'=d := by
  have u := equal_circle_diagonals ab pq ap aq bp bq
  have v := equal_circle_diagonals ab' pq' ap' aq' bp' bq'
  rcases base with s|s <;> rcases tip with t|t <;> linarith only [u,v,s,t]

end Erdos132.CircleCubes

#print axioms Erdos132.CircleCubes.equal_circle_diagonals
#print axioms Erdos132.CircleCubes.diamond_tip_square
#print axioms Erdos132.CircleCubes.no_field_diamond
#print axioms Erdos132.CircleCubes.no_changed_diamond

#print axioms Erdos132.CircleCubes.no_field_four_cycle
#print axioms Erdos132.CircleCubes.no_changed_four_cycle
