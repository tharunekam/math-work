import ReflectionStarRare

namespace Erdos132.ReflectionFourRare
open Erdos132.PlanarGram Erdos132.ReflectionStarRare Finset OMA.S_erdos_132
open scoped Classical

/-- Three incident cross pairs of one squared length would force all four
cross pairs to have that length. Equal heights make the two distinct centres
the same horizontal midpoint. -/
theorem no_three {p q a b : Plane} {k t : ℝ} (kp : k≠0)
    (py : p 1≠0) (ay : a 1≠0) (pq : p≠q) (ab : a≠b)
    (pa : k*sqDist p a=4*p 1*a 1) (pb : k*sqDist p b=4*p 1*b 1)
    (qa : k*sqDist q a=4*q 1*a 1) (qb : k*sqDist q b=4*q 1*b 1)
    (one : sqDist p a=t) (two : sqDist p b=t) (three : sqDist q a=t) : False := by
  have h_y : a 1=b 1 := by
    have h : (4*p 1)*(a 1-b 1)=0 := by rw [one] at pa; rw [two] at pb; linear_combination pb-pa
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) py))
  have h_p : p 1=q 1 := by
    have h : (4*a 1)*(p 1-q 1)=0 := by rw [one] at pa; rw [three] at qa; linear_combination qa-pa
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ay))
  have four : sqDist q b=t := by
    have h : k*(sqDist q b-t)=0 := by
      rw [one,h_y,h_p] at pa
      linear_combination qb-pa
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left kp)
  have diff : a 0≠b 0 := by
    intro hx
    apply ab
    ext i
    fin_cases i <;> assumption
  have mid (u : Plane) (eq : sqDist u a=sqDist u b) : 2*u 0=a 0+b 0 := by
    rw [sqDist_coords,sqDist_coords,h_y] at eq
    have h : (a 0-b 0)*(a 0+b 0-2*u 0)=0 := by linear_combination eq
    have z := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr diff)
    linarith
  have px := mid p (one.trans two.symm)
  have qx := mid q (three.trans four.symm)
  apply pq
  ext i
  fin_cases i
  · linarith
  · exact h_p

def cross (p q a b : Plane) (i : Fin 4) : Plane × Plane :=
  match i.val with
  | 0 => (p,a)
  | 1 => (p,b)
  | 2 => (q,a)
  | _ => (q,b)

/-- Exactly the four possible triples of a two-by-two cross product. -/
private theorem size_of_exclusions (Q : Fin 4 → Prop) [DecidablePred Q]
    (abc : ¬(Q 0 ∧ Q 1 ∧ Q 2)) (abd : ¬(Q 0 ∧ Q 1 ∧ Q 3))
    (acd : ¬(Q 0 ∧ Q 2 ∧ Q 3)) (bcd : ¬(Q 1 ∧ Q 2 ∧ Q 3)) :
    (univ.filter Q).card≤2 := by
  have all : (univ : Finset (Fin 4))={0,1,2,3} := by decide
  rw [all]
  by_cases a : Q 0 <;> by_cases b : Q 1 <;> by_cases c : Q 2 <;> by_cases d : Q 3 <;>
    simp_all

theorem four {A : Finset Plane} {p q a b : Plane} {k d : ℝ}
    (hn : 2≤A.card) (kp : k≠0) (py : p 1≠0) (qy : q 1≠0)
    (ay : a 1≠0) (by' : b 1≠0) (pq : p≠q) (ab : a≠b)
    (scaled : ∀ u∈({p,q} : Finset Plane), ∀ v∈({a,b} : Finset Plane),
      k*sqDist u v=4*u 1*v 1)
    (rep : ∀ e∈A.offDiag, dist e.1 e.2=d →
      ∃ i, e=cross p q a b i ∨ e.swap=cross p q a b i)
    {w : Plane × Plane} (hw : w∈A.offDiag) (dw : dist w.1 w.2=d) :
    pairMultiplicity A d≤2 ∧ d∈rareDistances A := by
  classical
  let Q := fun i : Fin 4 => sqDist (cross p q a b i).1 (cross p q a b i).2=d^2
  have pa := scaled p (by simp) a (by simp)
  have pb := scaled p (by simp) b (by simp)
  have qa := scaled q (by simp) a (by simp)
  have qb := scaled q (by simp) b (by simp)
  have size : (univ.filter Q).card≤2 := by
    apply size_of_exclusions
    · rintro ⟨h₁,h₂,h₃⟩
      exact no_three kp py ay pq ab pa pb qa qb h₁ h₂ h₃
    · rintro ⟨h₁,h₂,h₄⟩
      exact no_three kp py by' pq ab.symm pb pa qb qa h₂ h₁ h₄
    · rintro ⟨h₁,h₃,h₄⟩
      exact no_three kp qy ay pq.symm ab qa qb pa pb h₃ h₄ h₁
    · rintro ⟨h₂,h₃,h₄⟩
      exact no_three kp qy by' pq.symm ab.symm qb qa pb pa h₄ h₃ h₂
  let E := (univ.filter Q).image (cross p q a b)
  apply ReflectionCanonicalRare.two_edge_cover hw dw hn E (card_image_le.trans size)
  intro e he length
  obtain ⟨i,found|found⟩ := rep e he length
  · left
    apply mem_image.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,found.symm⟩
    dsimp only [Q]
    rw [←found,sqDist,length]
  · right
    apply mem_image.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,found.symm⟩
    dsimp only [Q]
    rw [←found,sqDist,dist_comm]
    exact congrArg (fun x : ℝ => x^2) length

end Erdos132.ReflectionFourRare
#print axioms Erdos132.ReflectionFourRare.no_three
#print axioms Erdos132.ReflectionFourRare.four
