import Spreading

namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- An arm of a spreading over a path can meet the spine only at its own root. -/
theorem spreading_meets_spine {P : G.Walk u v}
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i : Fin (P.length+1)) {x : V} (hx : x ∈ (S.leg i).path.support) (hp : x ∈ P.support) :
    x = P.getVert i.val := by
  obtain ⟨n, heq, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hp
  let k : Fin (P.length+1) := ⟨n, by omega⟩
  have hk : x ∈ (S.leg k).path.support := heq ▸ (S.leg k).path.start_mem_support
  have hki : k = i := by by_contra h; exact S.separate h hk hx
  exact heq.symm.trans (congrArg (fun t : Fin (P.length+1) => P.getVert t.val) hki)

private theorem exists_spine_segment {P : G.Walk u v} (hP : P.IsPath)
    (i j : Fin (P.length+1)) (hij : i ≤ j) :
    ∃ M : G.Walk (P.getVert i.val) (P.getVert j.val), M.IsPath ∧
      M.length = j.val - i.val ∧ ∀ x ∈ M.support, x ∈ P.support := by
  have hij' : i.val ≤ j.val := hij
  have hj : j.val ≤ P.length := by omega
  let T := P.take j.val
  let D := T.drop i.val
  have hs : T.getVert i.val = P.getVert i.val := by simp [T, Nat.min_eq_right hij']
  refine ⟨D.copy hs rfl, ?_, ?_, ?_⟩
  · simpa [D, T] using (hP.take j.val).drop i.val
  · simp [D, T, Nat.min_eq_left hj]
  · intro x hx
    simp only [Walk.support_copy, D, T, Walk.drop_support_eq_support_drop_min, Walk.support_take] at hx
    exact List.mem_of_mem_take (List.mem_of_mem_drop hx)

private theorem spreading_route_in_order {P : G.Walk u v} (hP : P.IsPath)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i j : Fin (P.length+1)) (hij : i < j) :
    ∃ Q : G.Walk (S.leg i).tip (S.leg j).tip,
      Q.IsPath ∧ Nat.dist i.val j.val ≤ Q.length := by
  obtain ⟨M, hM, hlen, sub⟩ := exists_spine_segment hP i j hij.le
  let L := (S.leg i).path.reverse
  let R := (S.leg j).path
  have hL : L.IsPath := (S.leg i).path.isPath_reverse_iff.mpr (S.leg i).simple
  have first : (L.append M).IsPath := path_append_one_intersection hL hM (by
    intro x hx hx'
    exact spreading_meets_spine S i (by simpa [L] using hx) (sub x hx'))
  have second : ((L.append M).append R).IsPath := path_append_one_intersection first (S.leg j).simple (by
    intro x hx hx'
    rcases (Walk.mem_support_append_iff L M).mp hx with h | h
    · exact (S.separate hij.ne (by simpa [L] using h) hx').elim
    · exact spreading_meets_spine S j hx' (sub x h))
  refine ⟨(L.append M).append R, second, ?_⟩
  simp only [Walk.length_append, hlen, Nat.dist_eq_sub_of_le (show i.val ≤ j.val from hij.le)]
  omega

/-- Travel from either tip down one arm, along the spine, and up the other.
The spine segment alone realizes the distance between the root positions. -/
theorem spreading_terminal_routes {P : G.Walk u v} (hP : P.IsPath)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i j : Fin (P.length+1)) :
    ∃ Q : G.Walk (S.leg i).tip (S.leg j).tip,
      Q.IsPath ∧ Nat.dist i.val j.val ≤ Q.length := by
  rcases lt_trichotomy i j with h | h | h
  · exact spreading_route_in_order hP S i j h
  · subst j
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp⟩
  · obtain ⟨Q, hQ, hlen⟩ := spreading_route_in_order hP S j i h
    exact ⟨Q.reverse, Q.isPath_reverse_iff.mpr hQ, by simpa [Nat.dist_comm i.val j.val] using hlen⟩

end W07Niko
