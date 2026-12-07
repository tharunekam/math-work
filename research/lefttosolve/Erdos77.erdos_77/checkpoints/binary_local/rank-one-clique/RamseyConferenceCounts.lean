prelude
import RamseyConferenceCodegrees

namespace Erdos77ConferenceEdits

open Erdos77SignedPairs Erdos77TripleEnergy

/-- Usual degree and common-neighbor parameters of a conference graph give
the exact signed Gram matrix, including its bordering all-ones row and column. -/
theorem gram_of_counts (b : Nat) (G : Nat → Nat → Bool) (sym : ∀ i j,G i j=G j i)
    (loopless : ∀ i,G i i=false)
    (reg : ∀ i,i<4*b+1 → columnDegree (4*b+1) G i=2*(b:Int))
    (common : ∀ i,i<4*b+1 → ∀ j,j<4*b+1 → i≠j →
      commonCount (4*b+1) G i j=(b:Int)-flag (G i j)) :
    let n:=4*b+1
    (∀ i,i<n → total n (seidel G i)=0) ∧
    (∀ x,x<n+1 → ∀ y,y<n+1 → total (n+1) (fun j => bordered n G j x*bordered n G j y)=
      if x=y then (n:Int) else 0) := by
  let n:=4*b+1
  have cast_n : (n:Int)=4*(b:Int)+1 := by simp [n,Int.natCast_add,Int.natCast_mul]
  have rows (i : Nat) (hi : i<n) : total n (seidel G i)=0 := by
    rw [row_degree G sym loopless i hi,reg i hi,cast_n]
    omega
  refine ⟨rows,?_⟩
  intro x hx y hy
  change total n (fun j => bordered n G j x*bordered n G j y)+bordered n G n x*bordered n G n y=(if x=y then (n:Int) else 0)
  by_cases ex : x=n
  · subst x
    by_cases ey : y=n
    · subst y
      have p : total n (fun j => bordered n G j n*bordered n G j n)=total n (fun _ => (1:Int)) := by
        apply total_congr
        intro j hj
        have jn : j≠n := Nat.ne_of_lt hj
        simp only [bordered,if_neg jn,if_true,Int.one_mul]
      rw [p,total_constant]
      simp [bordered]
    · have yl : y<n := by omega
      have p : total n (fun j => bordered n G j n*bordered n G j y)=total n (seidel G y) := by
        apply total_congr
        intro j hj
        have jn : j≠n := Nat.ne_of_lt hj
        have flip : seidel G j y=seidel G y j := by
          by_cases e : j=y
          · subst j; rfl
          · simp only [seidel,if_neg e,if_neg (Ne.symm e),sym j y]
        simp only [bordered,if_neg jn,if_neg ey,if_true,Int.one_mul,flip]
      rw [p,rows y yl]
      simp [bordered,ey,Ne.symm ey]
  · have xl : x<n := by omega
    by_cases ey : y=n
    · subst y
      have p : total n (fun j => bordered n G j x*bordered n G j n)=total n (seidel G x) := by
        apply total_congr
        intro j hj
        have jn : j≠n := Nat.ne_of_lt hj
        have flip : seidel G j x=seidel G x j := by
          by_cases e : j=x
          · subst j; rfl
          · simp only [seidel,if_neg e,if_neg (Ne.symm e),sym j x]
        simp only [bordered,if_neg jn,if_neg ex,if_true,Int.mul_one,flip]
      rw [p,rows x xl]
      simp [bordered,ex]
    · have yl : y<n := by omega
      have p : total n (fun j => bordered n G j x*bordered n G j y)=
          total n (fun j => seidel G j x*seidel G j y) := by
        apply total_congr
        intro j hj
        have jn : j≠n := Nat.ne_of_lt hj
        simp only [bordered,if_neg jn,if_neg ex,if_neg ey]
      rw [p]
      by_cases eq : x=y
      · subst y
        rw [diagonal_gram n G x xl]
        simp [bordered,ex]
      · rw [distinct_gram G sym loopless x xl y yl eq,common x xl y yl eq,reg x xl,reg y yl,cast_n]
        simp [bordered,ex,ey,eq]
        omega

/-- Degree and codegree hypotheses suffice for the edit inequality over every
field. The adjacency may be relabelled arbitrarily on the first 4b+1 vertices. -/
theorem strongly_regular_rank_one_bound {K : Type} [Lean.Grind.Field K] (b : Nat)
    (G : Nat → Nat → Bool) (sym : ∀ i j,G i j=G j i) (loopless : ∀ i,G i i=false)
    (reg : ∀ i,i<4*b+1 → columnDegree (4*b+1) G i=2*(b:Int))
    (common : ∀ i,i<4*b+1 → ∀ j,j<4*b+1 → i≠j →
      commonCount (4*b+1) G i j=(b:Int)-flag (G i j)) (t : Int) (ht : 0≤t)
    (M : Nat → Nat → K) (hm : Erdos77FactorRigidity.FactorRankAtMost 1 M) :
    let n:=4*b+1
    16*t*((Erdos77GreedyIndependence.edges G (vertices n):Int)-
      (Erdos77FactorRigidity.errorCount G M (vertices n):Int)) ≤ ((n:Int)+t*t)*n := by
  obtain ⟨rows,gram⟩ := gram_of_counts b G sym loopless reg common
  exact conference_rank_one_bound (4*b+1) G sym rows gram t ht M hm

end Erdos77ConferenceEdits

#print axioms Erdos77ConferenceEdits.gram_of_counts
#print axioms Erdos77ConferenceEdits.strongly_regular_rank_one_bound
