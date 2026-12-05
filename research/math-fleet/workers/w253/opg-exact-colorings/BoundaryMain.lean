import LargeConfiguration
import TriangleRealization
import CanonicalBridge
import FiniteIntegration
import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace OMA.EricksonBoundary

private theorem triangle_refutes {c m : Nat} (goal : TriangleGoal c m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨p,L,e,d,hp,odd,hd,hc,left,right,reject⟩ := goal
  exact Erickson.TriangleDirections.avoid_by_triangles hp odd hd hc left right reject

private theorem small_configuration {g p : Nat} (least : LeastMissing g p)
    (small : p<29) : ∃ (N : Nat) (_ : SieveParameters p N),
      (p=3 ∧ N=4) ∨ (p=5 ∧ N=12) ∨ (p=7 ∧ N=32) ∨ (p=11 ∧ N=80) ∨ (p=13 ∧ N=192) ∨ (p=17 ∧ N=448) ∨ (p=19 ∧ N=1024) ∨ (p=23 ∧ N=2304) := by
  rcases small_missing least small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,configuration3,by decide⟩
  · exact ⟨12,configuration5,by decide⟩
  · exact ⟨32,configuration7,by decide⟩
  · exact ⟨80,configuration11,by decide⟩
  · exact ⟨192,configuration13,by decide⟩
  · exact ⟨448,configuration17,by decide⟩
  · exact ⟨1024,configuration19,by decide⟩
  · exact ⟨2304,configuration23,by decide⟩

/-- The marked bipartite necessary condition and our explicit palette
witnesses eliminate every pair on the three boundary lines. -/
theorem boundary_lines : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 := by
  intro c m hc hm below near upper parent
  let g := c-m
  have hg : 0<g := by dsimp [g]; omega
  have cg : c=m+g := by dsimp [g]; omega
  have twice : 2*g≤c := by dsimp [g]; omega
  have gm : g≤m := by dsimp [g]; omega
  obtain ⟨p,least⟩ := exists_least_missing g hg
  by_cases large_prime : 29≤p
  · obtain ⟨N,cfg,threshold⟩ := large_configuration hg least large_prime
    exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  obtain ⟨N,cfg,cases⟩ := small_configuration least (by omega)
  by_cases threshold : 4*p^2*(N+1)≤g
  · exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  exact (finite_boundary least cases (by omega) hc hm cg near upper parent).elim
    triangle_refutes id

#print axioms boundary_lines
end OMA.EricksonBoundary

namespace OMA
theorem solution : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 :=
  EricksonBoundary.boundary_lines
end OMA
