import MatchingTriangles

/-! An automorphism pairing adjacent vertices forces a four-cycle across
any edge connecting distinct pairs. -/
namespace Ramsey552.MatchingOdd
open EdgePentagons RegularOrders HostDeletion LeaveMatrix PerfectLeave MatchingOrder

theorem excluded {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : n+k=k*k+2) (odd : k%2=1) (large : 1<k) : False := by
  obtain ⟨mate,h⟩ := exists_matching G reg order
  have paired (x : Fin n) : G.adj x (mate x) := by
    have e := mate_incidence reg h x
    rw [odd] at e
    apply Classical.byContradiction
    intro no
    simp [inc,no] at e
  have lift (x y : Fin n) (edge : G.adj x y) : G.adj (mate x) (mate y) := by
    have e := commutes reg h x (mate y)
    rw [involution h] at e
    apply Classical.byContradiction
    intro no
    simp [inc,edge,no] at e
  have only (x y : Fin n) (edge : G.adj x y) : y=mate x := by
    by_cases e : x=mate y
    · rw [e,involution h]
    · exact G.unique e edge (G.symm (paired y)) (paired x) (G.symm (lift x y edge))
  have gr : k≤k*k := by simpa using Nat.mul_le_mul_left k (show 1≤k by omega)
  let x : Fin n := ⟨0,by omega⟩
  have term (y : Fin n) : inc G x y=(if y=mate x then 1 else 0) := by
    by_cases ed : G.adj x y
    · simp [inc,only x y ed,paired]
    · have ne : y≠mate x := fun eq=>ed (eq ▸ paired x)
      simp [inc,ed,ne]
  have count := congrArg sumF (funext term)
  rw [marker] at count
  have degree := HostDegrees.degree_fin G reg x
  change sumF (inc G x)=(k:Int) at degree
  omega

/-- A closed graph-level exclusion covering five degree residues modulo six. -/
theorem excluded_mod_six {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : n+k=k*k+2) (large : 1<k) (six : k%6≠0) : False := by
  by_cases even : k%2=0
  · exact MatchingTriangles.excluded G reg order even (by omega)
  · exact excluded G reg order (by omega) large

#print axioms excluded_mod_six
#print axioms excluded
end Ramsey552.MatchingOdd
