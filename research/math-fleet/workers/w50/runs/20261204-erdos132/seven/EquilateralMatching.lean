import IrrationalGeometry
import Mathlib.Tactic

namespace Erdos132.Seven
open Erdos132.PlanarGram

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Difference coordinates of a point on the three axes of an equilateral
triangle, including the circumcenter. The common nonzero signed difference
r is determined by the two frequent squared lengths. -/
def equiP (r : ℝ) (i : Fin 4) : ℝ :=
  if i=1 then r else if i=2 then -r else 0

def equiQ (r : ℝ) (i : Fin 4) : ℝ :=
  if i=1 then r else if i=3 then -r else 0

theorem equi_chart_classify (r P Q : ℝ)
    (h : (P=0 ∧ Q=0) ∨ (P=r ∧ Q=r) ∨ (P= -r ∧ Q=0) ∨ (P=0 ∧ Q= -r)) :
    ∃ i : Fin 4, P=equiP r i ∧ Q=equiQ r i := by
  rcases h with h | h | h | h
  · exact ⟨0, by simpa (config := { decide := true }) [equiP,equiQ] using h⟩
  · exact ⟨1, by simpa (config := { decide := true }) [equiP,equiQ] using h⟩
  · exact ⟨2, by simpa (config := { decide := true }) [equiP,equiQ] using h⟩
  · exact ⟨3, by simpa (config := { decide := true }) [equiP,equiQ] using h⟩

/-- A site seeing only A and B from three equilateral anchors is either the
center or has exactly one exceptional entry. The norm equation distinguishes
the two possible exceptional-entry types. -/
theorem equi_two_code (o u v z : Plane) (t A B : ℝ) (ht : 0<t)
    (hou : sqDist o u=t) (hov : sqDist o v=t) (huv : sqDist u v=t)
    (h0 : sqDist o z=A ∨ sqDist o z=B)
    (h1 : sqDist u z=A ∨ sqDist u z=B)
    (h2 : sqDist v z=A ∨ sqDist v z=B) :
    let P := sqDist o z-sqDist u z
    let Q := sqDist o z-sqDist v z
    (P=0 ∧ Q=0) ∨
    (t^2+(A-B)^2=t*(2*A+B) ∧
      ((P=B-A ∧ Q=B-A) ∨ (P= -(B-A) ∧ Q=0) ∨ (P=0 ∧ Q= -(B-A)))) ∨
    (t^2+(A-B)^2=t*(A+2*B) ∧
      ((P=A-B ∧ Q=A-B) ∨ (P= -(A-B) ∧ Q=0) ∨ (P=0 ∧ Q= -(A-B)))) := by
  dsimp only
  have h := extension_residual o u v z
  rw [hou,hov,huv] at h
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h0,h1,h2] at h ⊢ <;> simp only [residual,ipCode] at h
  · left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(2*A+B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(2*A+B) := by linarith only [hz']
    right; left
    refine ⟨he, ?_⟩
    right; right
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(2*A+B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(2*A+B) := by linarith only [hz']
    right; left
    refine ⟨he, ?_⟩
    right; left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(A+2*B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(A+2*B) := by linarith only [hz']
    right; right
    refine ⟨he, ?_⟩
    left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(2*A+B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(2*A+B) := by linarith only [hz']
    right; left
    refine ⟨he, ?_⟩
    left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(A+2*B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(A+2*B) := by linarith only [hz']
    right; right
    refine ⟨he, ?_⟩
    right; left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(A+2*B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(A+2*B) := by linarith only [hz']
    right; right
    refine ⟨he, ?_⟩
    right; right
    constructor <;> ring
  · left
    constructor <;> ring

theorem equi_type_disjoint (t A B : ℝ) (ht : 0<t) (hne : A≠B)
    (h1 : t^2+(A-B)^2=t*(2*A+B))
    (h2 : t^2+(A-B)^2=t*(A+2*B)) : False := by
  have hh : t*(A-B)=0 := by linarith only [h1,h2]
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht.ne'))

theorem equi_chart_norm (r : ℝ) (i j : Fin 4) (hne : i≠j) :
    let P := equiP r i-equiP r j
    let Q := equiQ r i-equiQ r j
    P^2-P*Q+Q^2 = (if i=0 ∨ j=0 then 1 else 3)*r^2 := by
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [equiP,equiQ] at hne ⊢ <;> ring

theorem equi_matching_center :
    ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      ((i=0 ∨ j=0) ∧ ¬(k=0 ∨ l=0)) ∨
      (¬(i=0 ∨ j=0) ∧ (k=0 ∨ l=0)) := by decide

/-- Four distinct chart sites consist of one center and three outer sites.
A matching always contains one center spoke and one outer edge, whose
squared lengths differ by the exact factor three. -/
theorem equi_no_equal_matching_charts (o u v : Plane) (t r : ℝ) (ht : 0<t)
    (hr : r≠0)
    (hou : sqDist o u=t) (hov : sqDist o v=t) (huv : sqDist u v=t)
    (p : Fin 4 → Plane) (hinj : Function.Injective p)
    (charts : ∀ i, ∃ j : Fin 4,
      sqDist o (p i)-sqDist u (p i)=equiP r j ∧
      sqDist o (p i)-sqDist v (p i)=equiQ r j)
    (matching : sqDist (p 0) (p 1)=sqDist (p 2) (p 3)) : False := by
  choose idx hP hQ using charts
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2≠0 := by
    rw [hou,hov,huv]
    have he : 4*t*t-(t+t-t)^2=3*t^2 := by ring
    rw [he]
    positivity
  have idxinj : Function.Injective idx := by
    intro i j he
    have hp := (hP i).trans ((congrArg (equiP r) he).trans (hP j).symm)
    have hq := (hQ i).trans ((congrArg (equiQ r) he).trans (hQ j).symm)
    exact hinj (chart_difference_injective o u v _ _ det hp hq)
  have pair (i j : Fin 4) (hne : i≠j) :
      (if idx i=0 ∨ idx j=0 then 1 else 3)*r^2 =
        3*t*sqDist (p i) (p j) := by
    have h := pair_residual o u v (p i) (p j)
    rw [hou,hov,huv] at h
    have hp : ipCode t (sqDist o (p i)) (sqDist u (p i)) -
        ipCode t (sqDist o (p j)) (sqDist u (p j)) =
        equiP r (idx i)-equiP r (idx j) := by
      unfold ipCode
      linarith only [hP i,hP j]
    have hq : ipCode t (sqDist o (p i)) (sqDist v (p i)) -
        ipCode t (sqDist o (p j)) (sqDist v (p j)) =
        equiQ r (idx i)-equiQ r (idx j) := by
      unfold ipCode
      linarith only [hQ i,hQ j]
    rw [hp,hq] at h
    let P := equiP r (idx i)-equiP r (idx j)
    let Q := equiQ r (idx i)-equiQ r (idx j)
    change residual t t t P Q (sqDist (p i) (p j))=0 at h
    have he : t*(P^2-P*Q+Q^2-3*t*sqDist (p i) (p j))=0 := by
      unfold residual at h
      linear_combination h
    have hz := (mul_eq_zero.mp he).resolve_left ht.ne'
    have hn := equi_chart_norm r (idx i) (idx j) (idxinj.ne hne)
    change P^2-P*Q+Q^2=(if idx i=0 ∨ idx j=0 then 1 else 3)*r^2 at hn
    linarith only [hz,hn]
  have h01 := pair 0 1 (by decide)
  have h23 := pair 2 3 (by decide)
  rcases equi_matching_center (idx 0) (idx 1) (idx 2) (idx 3)
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide))
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide)) with
    ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only [if_pos h1,if_neg h2] at h01 h23
    have hz : r^2=0 := by rw [matching] at h01; linarith only [h01,h23]
    exact hr ((sq_eq_zero_iff).mp hz)
  · simp only [if_neg h1,if_pos h2] at h01 h23
    have hz : r^2=0 := by rw [matching] at h01; linarith only [h01,h23]
    exact hr ((sq_eq_zero_iff).mp hz)

/-- The graph exception in the seven-site four-anchor argument is
geometrically impossible: three equilateral anchors and four other points
seeing two lengths cannot have equal lengths on a perfect matching. -/
theorem equi_two_length_no_matching (o u v : Plane) (t A B : ℝ) (ht : 0<t)
    (hne : A≠B)
    (hou : sqDist o u=t) (hov : sqDist o v=t) (huv : sqDist u v=t)
    (p : Fin 4 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v] : List Plane),
      sqDist q (p i)=A ∨ sqDist q (p i)=B)
    (matching : sqDist (p 0) (p 1)=sqDist (p 2) (p 3)) : False := by
  have code (i : Fin 4) := equi_two_code o u v (p i) t A B ht hou hov huv
    (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
  by_cases hA : t^2+(A-B)^2=t*(2*A+B)
  · apply equi_no_equal_matching_charts o u v t (B-A) ht (sub_ne_zero.mpr hne.symm)
      hou hov huv p hinj _ matching
    intro i
    apply equi_chart_classify
    rcases code i with h | ⟨_,h⟩ | ⟨hB,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (equi_type_disjoint t A B ht hne hA hB).elim
  · apply equi_no_equal_matching_charts o u v t (A-B) ht (sub_ne_zero.mpr hne)
      hou hov huv p hinj _ matching
    intro i
    apply equi_chart_classify
    rcases code i with h | ⟨hB,_⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact (hA hB).elim
    · exact Or.inr h

end Erdos132.Seven

#print axioms Erdos132.Seven.equi_chart_classify
#print axioms Erdos132.Seven.equi_two_code
#print axioms Erdos132.Seven.equi_type_disjoint
#print axioms Erdos132.Seven.equi_chart_norm
#print axioms Erdos132.Seven.equi_matching_center
#print axioms Erdos132.Seven.equi_no_equal_matching_charts
#print axioms Erdos132.Seven.equi_two_length_no_matching
