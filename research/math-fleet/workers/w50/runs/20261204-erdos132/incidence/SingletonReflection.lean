import SingletonParallelBisectors

namespace Erdos132.SingletonReflection
open Erdos132.CircleCubes (XY dSq)
open Erdos132.ParallelBisectors (reflect)
open scoped Classical

theorem one_range (p q : XY) : dSq (reflect 0 p) q=dSq p q+4*p.2*q.2 := by
  simp only [dSq,reflect]
  ring

theorem reverse_range (p q : XY) : dSq q (reflect 0 p)=dSq q p+4*p.2*q.2 := by
  simp only [dSq,reflect]
  ring

noncomputable def place {ι : Type*} (p : ι → XY) (c i : ι) : XY :=
  if i=c then reflect 0 (p c) else p i

theorem place_injective {ι : Type*} (p : ι → XY) (c : ι) (distinct : Function.Injective p)
    (collision : ∀ i, i≠c → reflect 0 (p c)≠p i) : Function.Injective (place p c) := by
  classical
  intro i j eq
  by_cases hi : i=c
  · subst i
    by_contra hn
    have jn : j≠c := Ne.symm hn
    exact collision j jn (by simpa [place,jn] using eq)
  · by_cases hj : j=c
    · subst j
      exact False.elim (collision i hi (by simpa [place,hi] using eq.symm))
    · exact distinct (by simpa [place,hi,hj] using eq)

theorem all_pair_changes {ι : Type*} (p : ι → XY) (c : ι) (leaf : ι → Prop) (h : ℝ)
    (centre : ¬leaf c) (upper : ∀ i, leaf i → (p i).2=h)
    (axis : ∀ i, i≠c → ¬leaf i → (p i).2=0) (i j : ι) :
    dSq (place p c i) (place p c j) = dSq (p i) (p j)+
      (if (i=c ∧ leaf j) ∨ (j=c ∧ leaf i) then 4*(p c).2*h else 0) := by
  classical
  by_cases hi : i=c
  · subst i
    by_cases hj : j=c
    · subst j
      simp [place,centre,dSq]
    · by_cases leafj : leaf j
      · simpa [place,hj,leafj,upper j leafj] using one_range (p c) (p j)
      · simpa [place,hj,leafj,axis j hj leafj] using one_range (p c) (p j)
  · by_cases hj : j=c
    · subst j
      by_cases leafi : leaf i
      · simpa [place,hi,leafi,upper i leafi] using reverse_range (p c) (p i)
      · simpa [place,hi,leafi,axis i hi leafi] using reverse_range (p c) (p i)
    · simp [place,hi,hj]

/-- With at least two distinct equidistant leaves, the reflected centre cannot
land on a leaf; this proves the only possible injectivity obstruction is absent. -/
theorem no_leaf_collision {p u v : XY} (different : u≠v) (height : u.2=v.2)
    (equal_range : dSq p u=dSq p v) : reflect 0 p≠u := by
  intro hit
  have eu := one_range p u
  have ev := one_range p v
  rw [hit] at eu ev
  have same : dSq u v=0 := by
    rw [height,equal_range] at eu
    have uu : dSq u u=0 := by simp [dSq]
    linarith only [eu,ev,uu]
  exact different (Prod.ext
    (sub_eq_zero.mp (by
      have z : (u.1-v.1)^2=0 := by unfold dSq at same; nlinarith [sq_nonneg (u.2-v.2)]
      simpa using z)) height)

end Erdos132.SingletonReflection

#print axioms Erdos132.SingletonReflection.place_injective
#print axioms Erdos132.SingletonReflection.all_pair_changes
#print axioms Erdos132.SingletonReflection.no_leaf_collision
