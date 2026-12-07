import SingletonTwoHeights

namespace Erdos132.SingletonDistanceField
open Finset
open scoped Classical

abbrev XY := ℝ × ℝ
def chartSq (s : ℝ) (p q : XY) : ℝ := s*((p.1-q.1)^2+(p.2-q.2)^2)
def baseTerm (s : ℝ) (p q : XY) : ℝ := s*((p.1-q.1)^2+p.2^2+q.2^2)

private theorem split_sq (s : ℝ) (p q : XY) :
    chartSq s p q=baseTerm s p q-2*s*(p.2*q.2) := by
  unfold chartSq baseTerm
  ring

theorem base_mem (F : Subfield ℝ) {s : ℝ} {p q : XY} (hs : s∈F)
    (px : p.1∈F) (qx : q.1∈F) (py : p.2^2∈F) (qy : q.2^2∈F) :
    baseTerm s p q∈F := F.mul_mem hs (F.add_mem (F.add_mem (F.pow_mem (F.sub_mem px qx) 2) py) qy)

theorem sq_mem_iff (F : Subfield ℝ) {s : ℝ} {p q : XY} (hs : s∈F)
    (nz : s≠0) (base : baseTerm s p q∈F) : chartSq s p q∈F ↔ p.2*q.2∈F := by
  rw [split_sq]
  constructor
  · intro h
    have inside := F.div_mem (F.sub_mem base h) (F.mul_mem (F.natCast_mem 2) hs)
    have e : (baseTerm s p q-(baseTerm s p q-2*s*(p.2*q.2)))/(2*s)=p.2*q.2 := by
      field_simp [nz]
      <;> ring
    rwa [e] at inside
  · intro h
    exact F.sub_mem base (F.mul_mem (F.mul_mem (F.natCast_mem 2) hs) h)

/-- Every marked edge joins two particular horizontal lines; all such cross
pairs have the marked length. The inputs are exactly the coordinates obtained
from two frozen anchor sites. -/
theorem horizontal_classes (F : Subfield ℝ) (B : Finset XY) {s d : ℝ}
    (hs : s∈F) (nz : s≠0) (outside : d∉F)
    (coords : ∀ p∈B, p.1∈F ∧ p.2^2∈F)
    (palette : ∀ p∈B, ∀ q∈B, chartSq s p q=d ∨ chartSq s p q∈F)
    {a b : XY} (ha : a∈B) (hb : b∈B) (marked : chartSq s a b=d) :
    ∀ p∈B, ∀ q∈B, chartSq s p q=d ↔
      (p.2=a.2 ∧ q.2=b.2) ∨ (p.2=b.2 ∧ q.2=a.2) := by
  have base p (hp : p∈B) q (hq : q∈B) : baseTerm s p q∈F :=
    base_mem F hs (coords p hp).1 (coords q hq).1 (coords p hp).2 (coords q hq).2
  have edge p (hp : p∈B) q (hq : q∈B) : chartSq s p q=d ↔ p.2*q.2∉F := by
    have iffMem := sq_mem_iff F hs nz (base p hp q hq)
    constructor
    · intro h hit
      exact outside (h ▸ iffMem.mpr hit)
    · intro h
      exact (palette p hp q hq).resolve_right (fun k => h (iffMem.mp k))
  have ab := (edge a ha b hb).mp marked
  have same p (hp : p∈B) q (hq : q∈B) (h : p.2*q.2∉F) : p.2*q.2=a.2*b.2 := by
    refine common_product F hs nz (base p hp q hq) (base a ha b hb) ?_ ?_ h ?_
    · simpa only [mul_pow] using F.mul_mem (coords p hp).2 (coords q hq).2
    · simpa only [mul_pow] using F.mul_mem (coords a ha).2 (coords b hb).2
    · rw [← split_sq,← split_sq]
      exact ((edge p hp q hq).mpr h).trans marked.symm
  have heights p (hp : p∈B) : p.2=0 ∨ p.2=a.2 ∨ p.2=b.2 :=
    three_heights F ab (coords p hp).2 (same a ha p hp) (same b hb p hp)
  have aa : a.2*a.2∈F := by simpa only [pow_two] using (coords a ha).2
  have bb : b.2*b.2∈F := by simpa only [pow_two] using (coords b hb).2
  intro p hp q hq
  rw [edge p hp q hq]
  constructor
  · intro h
    rcases heights p hp with hp'|hp'|hp' <;> rcases heights q hq with hq'|hq'|hq' <;>
      simp_all [hp',hq']
  · rintro (⟨hp',hq'⟩|⟨hp',hq'⟩)
    · simpa only [hp',hq'] using ab
    · rw [hp',hq',mul_comm b.2 a.2]
      exact ab

end Erdos132.SingletonDistanceField
#print axioms Erdos132.SingletonDistanceField.sq_mem_iff
#print axioms Erdos132.SingletonDistanceField.horizontal_classes
