import Mathlib.Algebra.FreeMonoid.Basic
import W868Draft.FiveWordFiniteGap

namespace W868.FiveWordRamsey

abbrev Word := FreeMonoid (Fin 3)

private def t (i : Fin 3) : Word := FreeMonoid.of i

def start (u v w x y z : Word) : Word :=
  u * t 2 * v * t 1 * w * t 0 * x * t 0 * y * t 2 * z

def finish (u v w x y z : Word) : Word :=
  u * t 0 * v * t 2 * w * t 2 * x * t 1 * y * t 0 * z

/-- The ordered coordinate differences after equal coordinates are discarded. -/
def differences : List (Fin 3) → List (Fin 3) → List (Fin 3)
  | a :: xs, b :: ys => if a = b then differences xs ys else (b-a) :: differences xs ys
  | _, _ => []

private theorem skip_common (u x y : List (Fin 3)) :
    differences (u ++ x) (u ++ y) = differences x y := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [differences,ih]

private theorem differences_self (x : List (Fin 3)) : differences x x = [] := by
  simpa [differences] using skip_common x [] []

private theorem change_head (a b : Fin 3) (x y : List (Fin 3)) (h : a ≠ b) :
    differences (a::x) (b::y) = (b-a)::differences x y := by simp [differences,h]

/-- Increasing-coordinate (++−++) differences in one ternary coordinate space. -/
def Positive (x y : Word) : Prop :=
  (FreeMonoid.toList x).length = (FreeMonoid.toList y).length ∧
    differences (FreeMonoid.toList x) (FreeMonoid.toList y) = [1,1,2,1,1]

theorem template_positive (u v w x y z : Word) :
    Positive (start u v w x y z) (finish u v w x y z) := by
  constructor
  · simp only [start,finish,FreeMonoid.toList_mul,t,FreeMonoid.toList_of,
      List.length_append,List.length_cons,List.length_nil]
  · simp +decide [start,finish,t,List.append_assoc,skip_common,change_head,differences_self]

theorem positive_ne {x y : Word} (h : Positive x y) : x ≠ y := by
  rintro rfl
  have he := h.2
  rw [differences_self] at he
  contradiction

/-- Every finite edge colouring on finite ternary coordinate words yields a
monochromatic triangle in one dimension, with exactly the specified five
ordered differences on each positively oriented edge. -/
theorem finite_word_graph_ramsey {K : Type} [Finite K] (paint : Word → Word → K) :
    ∃ x y z : Word, Positive x y ∧ Positive y z ∧ Positive x z ∧
      paint x y = paint y z ∧ paint y z = paint x z := by
  let C : Colouring Word K := fun u v w x y z => paint (start u v w x y z) (finish u v w x y z)
  obtain ⟨g,hl,hr⟩ := finite_gap (t 0) (t 2) C
  let a := t 0
  let b := t 2
  let x := start g.g0 g.g1 g.g2 g.g3 g.g4 (g.g5*a*g.g6*b*g.g7)
  let y := finish g.g0 g.g1 g.g2 g.g3 g.g4 (g.g5*a*g.g6*b*g.g7)
  let z := finish (g.g0*a*g.g1*b*g.g2) g.g3 g.g4 g.g5 g.g6 g.g7
  have yr : y = start (g.g0*a*g.g1*b*g.g2) g.g3 g.g4 g.g5 g.g6 g.g7 := by
    simp only [y,start,finish,a,b,mul_assoc]
  have xl : x = start g.g0 g.g1 (g.g2*a*g.g3) (g.g4*b*g.g5) g.g6 g.g7 := by
    simp only [x,start,a,b,mul_assoc]
  have zl : z = finish g.g0 g.g1 (g.g2*a*g.g3) (g.g4*b*g.g5) g.g6 g.g7 := by
    simp only [z,finish,a,b,mul_assoc]
  refine ⟨x,y,z,template_positive _ _ _ _ _ _,?_,?_,?_,?_⟩
  · rw [yr]
    exact template_positive _ _ _ _ _ _
  · rw [xl,zl]
    exact template_positive _ _ _ _ _ _
  · change paint x y = paint (start _ _ _ _ _ _) z at hl
    exact hl.trans (congrArg (fun w => paint w z) yr.symm)
  · change paint (start _ _ _ _ _ _) z = paint (start _ _ _ _ _ _) (finish _ _ _ _ _ _) at hr
    exact (congrArg (fun w => paint w z) yr).trans
      (hr.trans (congrArg₂ paint xl.symm zl.symm))

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.template_positive
#print axioms W868.FiveWordRamsey.finite_word_graph_ramsey
