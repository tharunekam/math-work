import W51FiniteGateGraph

namespace W51.FiniteGateGraph

private theorem collision (n : Nat) (f : Nat → Nat) (bound : ∀ i, i≤n → f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  induction n generalizing f with
  | zero => have := bound 0 (Nat.le_refl _); omega
  | succ n ih =>
    by_cases seen : ∃ i, i≤n ∧ f i=f (n+1)
    · obtain ⟨i,hi,eq⟩ := seen
      exact ⟨i,n+1,by omega,Nat.le_refl _,eq⟩
    · have unseen (i : Nat) (hi : i≤n) : f i≠f (n+1) := fun eq => seen ⟨i,hi,eq⟩
      let g (i : Nat) := if f i=n then f (n+1) else f i
      have small (i : Nat) (hi : i≤n) : g i<n := by
        have a := bound i (by omega)
        have b := bound (n+1) (Nat.le_refl _)
        have neq := unseen i hi
        by_cases hit : f i=n <;> simp only [g,hit,ite_true,ite_false] <;> omega
      obtain ⟨i,j,lt,top,eq⟩ := ih g small
      have ai := unseen i (by omega)
      have aj := unseen j top
      refine ⟨i,j,lt,by omega,?_⟩
      by_cases p : f i=n <;> by_cases q : f j=n <;>
        simp only [g,p,q,ite_true,ite_false] at eq <;> omega

/-- Any path through at most n integer-labelled vertices can be shortened
to fewer than n edges while retaining both endpoints and the vertex bound. -/
theorem short_walk {E : Nat → Nat → Prop} {a b m n : Nat}
    (u : Walk E a b m) (bound : ∀ i, i≤m → u.vertex i<n) :
    ∃ d, d<n ∧ ∃ w : Walk E a b d, ∀ i, i≤d → w.vertex i<n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases short : m<n
    · exact ⟨m,short,u,bound⟩
    · obtain ⟨i,j,gap,top,eq⟩ := collision n u.vertex (fun z hz => bound _ (by omega))
      let d := m-(j-i)
      let index (z : Nat) := if z<i then z else z+(j-i)
      have endIndex : index d=m := by
        have hi : ¬d<i := by dsimp [d]; omega
        simp only [index,if_neg hi]
        dsimp [d]
        omega
      let v : Walk E a b d := {
        vertex := fun z => u.vertex (index z)
        first := by
          by_cases h : 0<i
          · simpa only [index,if_pos h] using u.first
          · have first : i=0 := by omega
            have hj : index 0=j := by simp [index,first]
            rw [hj,← eq,first,u.first]
        last := by rw [endIndex,u.last]
        step := by
          intro z hz
          by_cases before : z+1<i
          · simp only [index,if_pos before,if_pos (by omega : z<i)]
            exact u.step z (by dsimp [d] at hz; omega)
          · by_cases atEdge : z<i
            · have hi : z+1=i := by omega
              have e : index (z+1)=j := by
                simp only [index,if_neg before]
                omega
              simp only [index,if_pos atEdge] at *
              have edge := u.step z (by omega)
              have ends : u.vertex (z+1)=u.vertex j := by rw [hi,eq]
              simpa only [if_neg before,show z+1+(j-i)=j by omega,ends] using edge
            · simp only [index,if_neg before,if_neg atEdge,show z+1+(j-i)=(z+(j-i))+1 by omega]
              exact u.step _ (by dsimp [d] at hz; omega) }
      have range (z : Nat) (hz : z≤d) : v.vertex z<n := by
        apply bound
        change (if z<i then z else z+(j-i))≤m
        split <;> dsimp [d] at hz <;> omega
      exact ih d (by dsimp [d]; omega) v range

#print axioms short_walk
end W51.FiniteGateGraph
