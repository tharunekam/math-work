import lemmas.FiveRootSigns
import lemmas.SquareDenominatorHeight
import lemmas.SquareRootCongruences

namespace SquareAdditiveSearch

private theorem same_signed {m x y z : Int} {b : Bool}
    (h : SignedMod m x z b) (g : SignedMod m y z b) : m ∣ x-y := by
  cases b <;> exact signedMod_relative h g

private theorem opposite_signed {m x y z : Int} {b : Bool}
    (h : SignedMod m x z b) (g : SignedMod m y z (!b)) : m ∣ x+y := by
  cases b <;> exact signedMod_relative h g

private theorem blockProduct {A B C T : Nat} {z : Int}
    (co : [A,B,C,T].Pairwise Nat.Coprime)
    (a : (A:Int)∣z) (b : (B:Int)∣z) (c : (C:Int)∣z) (t : (T:Int)∣z) :
    (([A,B,C,T].prod:Nat):Int)∣z := by
  apply intDvdProductOfPairwise co
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h <;> subst x <;> assumption

/-- For five roots with signed congruences at three coprime blocks, one
    pair agrees up to a SINGLE sign modulo the entire product. The extra
    block T can be 1, or 2 when all the roots are odd. -/
theorem five_roots_product_collision {A B C T : Nat} {z : Int} (x : Fin 5 → Nat)
    (co : [A,B,C,T].Pairwise Nat.Coprime)
    (a : ∀ i, (A:Int)∣(x i:Int)-z ∨ (A:Int)∣(x i:Int)+z)
    (b : ∀ i, (B:Int)∣(x i:Int)-z ∨ (B:Int)∣(x i:Int)+z)
    (c : ∀ i, (C:Int)∣(x i:Int)-z ∨ (C:Int)∣(x i:Int)+z)
    (both : ∀ i j, (T:Int)∣(x i:Int)-x j ∧ (T:Int)∣(x i:Int)+x j) :
    ∃ i j : Fin 5, i<j ∧
      ((([A,B,C,T].prod:Nat):Int)∣(x i:Int)-x j ∨
       (([A,B,C,T].prod:Nat):Int)∣(x i:Int)+x j) := by
  obtain ⟨i,j,lt,all⟩ := five_roots_same_partition (fun k => (x k:Int)) a b c
  obtain ⟨s,hi,hj⟩ := all i
  refine ⟨i,j,lt,?_⟩
  rcases hj with g | g
  · exact Or.inl (blockProduct co (same_signed hi.1 g.1)
      (same_signed hi.2.1 g.2.1) (same_signed hi.2.2 g.2.2) (both i j).1)
  · exact Or.inr (blockProduct co (opposite_signed hi.1 g.1)
      (opposite_signed hi.2.1 g.2.1) (opposite_signed hi.2.2 g.2.2) (both i j).2)

/-- An explicit height bound for an entire five-column grid. The
    hypotheses on A, B and C are the signed congruences supplied by odd
    and even prime-power factors of a reduced common denominator. E is the
    span of the columns; D and F are the gaps to two smaller columns. -/
theorem five_column_denominator_height {q A B C T D F E : Nat} {z : Int}
    (x : Fin 5 → Nat) (inc : ∀ i j, i<j → x i<x j) (hq : 0<q)
    (co : [A,B,C,T].Pairwise Nat.Coprime) (scale : q^2≤2*[A,B,C,T].prod)
    (a : ∀ i, (A:Int)∣(x i:Int)-z ∨ (A:Int)∣(x i:Int)+z)
    (b : ∀ i, (B:Int)∣(x i:Int)-z ∨ (B:Int)∣(x i:Int)+z)
    (c : ∀ i, (C:Int)∣(x i:Int)-z ∨ (C:Int)∣(x i:Int)+z)
    (both : ∀ i j, (T:Int)∣(x i:Int)-x j ∧ (T:Int)∣(x i:Int)+x j)
    (hD : 0<D) (hF : 0<F) (de : D≤E) (fe : F≤E)
    (one : (x 4)^2=(x 0)^2+D*q^2) (two : (x 4)^2=(x 1)^2+F*q^2) :
    q^2≤(4*E)^3 := by
  obtain ⟨i,j,ij,same⟩ := five_roots_product_collision x co a b c both
  have top (i : Fin 5) : x i≤x 4 := by
    by_cases e : i=4
    · rw [e]
      exact Nat.le_refl _
    · have cases' : ∀ k : Fin 5, k<4 ∨ k=4 := by decide
      exact Nat.le_of_lt (inc i 4 ((cases' i).resolve_right e))
  have high := highRootOfCollision (Nat.ne_of_lt (inc i j ij)) (top i) (top j) scale same
  exact denominatorHeightBound hq (inc 0 1 (by decide)) (inc 1 4 (by decide)) hD hF de fe
    high one two

end SquareAdditiveSearch

#print axioms SquareAdditiveSearch.five_roots_product_collision
#print axioms SquareAdditiveSearch.five_column_denominator_height
