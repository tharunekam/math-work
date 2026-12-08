module

public import ExteriorPairGraph
public import LowExteriorHosts

public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem term_bound {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finiteSum f := by
  have entry (l : List (Fin n)) (mem : i ∈ l) : f i ≤ onList f l := by
    induction l with
    | nil => simp at mem
    | cons a l ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp [onList]
      · have le := ih h
        change f i ≤ f a + onList f l
        omega
  exact entry _ (List.mem_finRange i)

private theorem positive_at_edge (F : Family p s q) {u : Fin (4*p)} {v : Fin s}
    (edge : F.adjacent (.inl u) (.inr v)=true) : 0 < coreNeighbors F v := by
  have hi := term_bound (fun a => crossAdj F a v) u
  change crossAdj F u v ≤ coreNeighbors F v at hi
  have first : crossAdj F u v=1 := by simp [crossAdj,edge]
  omega

private theorem weighted_single {n : Nat} (w : Fin n) (k : Nat) :
    finiteSum (fun v => if v=w then k else 0) = k := by
  calc _ = finiteSum (fun v => k*(if v=w then 1 else 0)) := by
         apply sum_congr
         intro v
         by_cases h : v=w <;> simp [h]
       _ = k := by rw [sum_scale,sum_delta,Nat.mul_one]

/-- An arbitrary weighted incidence row is the sum of its two endpoint weights. -/
private theorem endpoints (F : Family p s q) {u : Fin (4*p)} {x y : Fin s}
    (xy : x ≠ y) (row : ∀ v, F.adjacent (.inl u) (.inr v)=true ↔ v=x ∨ v=y)
    (weight : Fin s → Nat) : finiteSum (fun v => crossAdj F u v * weight v) = weight x+weight y := by
  have term (v : Fin s) : crossAdj F u v * weight v =
      (if v=x then weight x else 0) + (if v=y then weight y else 0) := by
    by_cases vx : v=x
    · subst v
      have ed := (row x).mpr (Or.inl rfl)
      simp [crossAdj,ed,xy]
    by_cases vy : v=y
    · subst v
      have ed := (row y).mpr (Or.inr rfl)
      simp [crossAdj,ed,vx]
    have missing : F.adjacent (.inl u) (.inr v)=false := Bool.eq_false_iff.mpr (fun h => ((row v).mp h).elim vx vy)
    simp [crossAdj,missing,vx,vy]
  rw [sum_congr term,sum_add,weighted_single,weighted_single]

private theorem class_mass (F : Family p s q) (i : Nat) :
    finiteSum (fun u => finiteSum (fun v => crossAdj F u v * weightGroup F i v)) =
    i*finiteSum (weightGroup F i) := by
  rw [sum_swap]
  calc _ = finiteSum (fun v => i*weightGroup F i v) := by
         apply sum_congr
         intro v
         calc _ = finiteSum (fun u => weightGroup F i v * crossAdj F u v) := sum_congr (fun _ => Nat.mul_comm ..)
              _ = weightGroup F i v * coreNeighbors F v := sum_scale _ _
              _ = _ := by by_cases eq : coreNeighbors F v=i <;> simp [weightGroup,eq]
       _ = _ := sum_scale _ _

/-- The two endpoint-degree classes complementary to λ contribute equally
many incidences. This follows edge by edge in the actual auxiliary graph. -/
theorem class_paired (F : Family p s q) (i : Nat) (_pos : 0<i) (lt : i<4*p-(q*q+q+1)) :
    i*finiteSum (weightGroup F i) = (4*p-(q*q+q+1)-i)*finiteSum (weightGroup F (4*p-(q*q+q+1)-i)) := by
  let l := 4*p-(q*q+q+1)
  rw [← class_mass,← class_mass]
  apply sum_congr
  intro u
  obtain ⟨x,y,xy,edge,degree⟩ := core_gives_pair F u
  rw [endpoints F xy edge,endpoints F xy edge]
  change weightGroup F i x+weightGroup F i y = weightGroup F (l-i) x+weightGroup F (l-i) y
  change coreNeighbors F x+coreNeighbors F y=l at degree
  have a : coreNeighbors F x=i ↔ coreNeighbors F y=l-i := by omega
  have b : coreNeighbors F y=i ↔ coreNeighbors F x=l-i := by omega
  unfold weightGroup
  simp only [← a,← b]
  exact Nat.add_comm ..

private theorem has_core_neighbor (F : Family p s q) (v : Fin s) (pos : 0<coreNeighbors F v) :
    ∃ u : Fin (4*p), F.adjacent (.inl u) (.inr v) = true := by
  apply Classical.byContradiction
  intro none
  have term (u : Fin (4*p)) : crossAdj F u v=0 := by
    have absent := Bool.eq_false_iff.mpr (fun e => none ⟨u,e⟩)
    simp [crossAdj,absent]
  have z := sum_congr term
  rw [sum_const,Nat.mul_zero] at z
  change coreNeighbors F v=0 at z
  omega

/-- Positive exterior weights are strictly less than the endpoint sum λ. -/
theorem positive_weight_below_sum (F : Family p s q) (v : Fin s) (pos : 0<coreNeighbors F v) :
    coreNeighbors F v < 4*p-(q*q+q+1) := by
  obtain ⟨u,edge⟩ := has_core_neighbor F v pos
  obtain ⟨x,y,_,spec,weight⟩ := core_gives_pair F u
  have xp := positive_at_edge F ((spec x).mpr (Or.inl rfl))
  have yp := positive_at_edge F ((spec y).mpr (Or.inr rfl))
  rcases (spec v).mp edge with e | e <;> rw [e] <;> omega

theorem class_inactive (F : Family p s q) (i : Nat) (pos : 0<i)
    (bad : 4*p/(q+1)<i ∨ 4*p-(q*q+q+1)≤i) : finiteSum (weightGroup F i)=0 := by
  have term (v : Fin s) : weightGroup F i v=0 := by
    have ne : coreNeighbors F v≠i := by
      intro eq
      have cap := exterior_degree_cap F v
      have strictly := positive_weight_below_sum F v (by omega)
      omega
    simp [weightGroup,ne]
  rw [sum_congr term,sum_const,Nat.mul_zero]

/-- Positivity of the principal quantity and the exterior diagonal bound
are consequences of adjacency on any nonempty family. -/
theorem principal_positive (F : Family p s q) (hp : 0<p) : q*q+q+1<4*p := by
  let u : Fin (4*p) := ⟨0,by omega⟩
  obtain ⟨x,y,_,edge,weight⟩ := core_gives_pair F u
  have pos := positive_at_edge F ((edge x).mpr (Or.inl rfl))
  omega

theorem principal_diagonal_bound (F : Family p s q) (hp : 0<p) :
    (q+1)*(4*p-(q*q+q+1)) ≤ 8*p := by
  apply Nat.le_of_mul_le_mul_left (c:=4*p) _ (by omega)
  have energy := exterior_quadratic_form F
  have regroup : 4*p*((q+1)*(4*p-(q*q+q+1))) = (q+1)*(4*p)*(4*p-(q*q+q+1)) := by grind only
  have right : (4*p)*(8*p)=32*p^2 := by grind only
  omega

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.class_paired
#print axioms Erdos552.ExteriorGraph.class_inactive
#print axioms Erdos552.ExteriorGraph.principal_positive
#print axioms Erdos552.ExteriorGraph.principal_diagonal_bound
