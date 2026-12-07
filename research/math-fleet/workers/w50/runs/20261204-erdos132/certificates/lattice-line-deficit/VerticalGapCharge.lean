import Mathlib

namespace Erdos132.VerticalGapCharge

abbrev Site := ℝ × ℝ
abbrev Edge := Site × Site

def dx (e : Edge) : ℝ := e.2.1-e.1.1

noncomputable def edges (A : Finset Site) (v q : ℝ) : Finset Edge :=
  (A ×ˢ A).filter fun e => e.2.2-e.1.2=v ∧ (dx e)^2+v^2=q

noncomputable def sides (A : Finset Site) (t v : ℝ) : Finset Site :=
  A.filter fun p => p.2 ≤ t ∨ t+v < p.2

noncomputable def charge (t : ℝ) (e : Edge) : Site × Bool :=
  (if e.1.2 ≤ t then e.1 else e.2, decide (0 ≤ dx e))

private theorem shift_unique {x y : ℝ} (size : x^2=y^2)
    (side : decide (0 ≤ x)=decide (0 ≤ y)) : x=y := by
  have factor : (x-y)*(x+y)=0 := by nlinarith only [size]
  rcases mul_eq_zero.mp factor with h | h
  · linarith
  · by_cases hx : 0≤x <;> by_cases hy : 0≤y
    · linarith
    · simp [hx,hy] at side
    · simp [hx,hy] at side
    · linarith

private theorem charge_unique {t v q : ℝ} (positive : 0<v) {e f : Edge}
    (ey : e.2.2-e.1.2=v) (fy : f.2.2-f.1.2=v)
    (es : (dx e)^2+v^2=q) (fs : (dx f)^2+v^2=q)
    (same : charge t e=charge t f) : e=f := by
  have site := congrArg Prod.fst same
  have side := congrArg Prod.snd same
  change (if e.1.2≤t then e.1 else e.2)=(if f.1.2≤t then f.1 else f.2) at site
  change decide (0≤dx e)=decide (0≤dx f) at side
  have equalSq : (dx e)^2=(dx f)^2 := add_right_cancel (es.trans fs.symm)
  have shift : e.2.1-e.1.1=f.2.1-f.1.1 := shift_unique equalSq side
  by_cases x : e.1.2≤t <;> by_cases y : f.1.2≤t
  · rw [if_pos x,if_pos y] at site
    have sx : e.1.1=f.1.1 := congrArg Prod.fst site
    have sy : e.1.2=f.1.2 := congrArg Prod.snd site
    exact Prod.ext site (Prod.ext (by linarith only [sx,shift]) (by linarith only [sy,ey,fy]))
  · rw [if_pos x,if_neg y] at site
    have sy : e.1.2=f.2.2 := congrArg Prod.snd site
    exfalso
    linarith only [x,y,positive,fy,sy]
  · rw [if_neg x,if_pos y] at site
    have sy : e.2.2=f.1.2 := congrArg Prod.snd site
    exfalso
    linarith only [x,y,positive,ey,sy]
  · rw [if_neg x,if_neg y] at site
    have sx : e.2.1=f.2.1 := congrArg Prod.fst site
    have sy : e.2.2=f.2.2 := congrArg Prod.snd site
    exact Prod.ext (Prod.ext (by linarith only [sx,shift]) (by linarith only [sy,ey,fy])) site

/-- At a fixed positive vertical gap and fixed squared length, each pair can be
charged to one of at most two horizontal signs at a site outside (t,t+v]. -/
theorem outside_bound (A : Finset Site) (t : ℝ) {v : ℝ} (positive : 0<v) (q : ℝ) :
    (edges A v q).card ≤ 2*(sides A t v).card := by
  classical
  let X := (sides A t v) ×ˢ (Finset.univ : Finset Bool)
  calc
    (edges A v q).card ≤ X.card := by
      apply Finset.card_le_card_of_injOn (charge t)
      · intro e he
        obtain ⟨pair,ey,es⟩ := Finset.mem_filter.mp he
        obtain ⟨a,b⟩ := Finset.mem_product.mp pair
        apply Finset.mem_product.mpr
        refine ⟨?_,Finset.mem_univ _⟩
        apply Finset.mem_filter.mpr
        change (if e.1.2≤t then e.1 else e.2)∈A ∧ _
        by_cases x : e.1.2≤t
        · simp only [charge,if_pos x]
          exact ⟨a,Or.inl x⟩
        · simp only [charge,if_neg x]
          exact ⟨b,Or.inr (by linarith only [ey,x])⟩
      · intro e he f hf same
        have E := (Finset.mem_filter.mp he).2
        have F := (Finset.mem_filter.mp hf).2
        exact charge_unique positive E.1 F.1 E.2 F.2 same
    _ = 2*(sides A t v).card := by simp [X,Nat.mul_comm]

theorem half_certificate (A : Finset Site) (t : ℝ) {v : ℝ} (positive : 0<v) (q : ℝ)
    (half : 2*(sides A t v).card ≤ A.card) :
    (edges A v q).card ≤ A.card :=
  (outside_bound A t positive q).trans half

#print axioms outside_bound
#print axioms half_certificate

end Erdos132.VerticalGapCharge
