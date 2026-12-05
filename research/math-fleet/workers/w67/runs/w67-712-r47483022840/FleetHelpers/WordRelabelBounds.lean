import FleetHelpers.WordRelabel

namespace FleetHelpers.WordRelabel

open FleetHelpers.CoreDegreeFrontier

theorem active_subset {d : List (List Nat)} {m : Nat} {t : List Nat}
    (h : t ∈ active d m) : t ∈ d := by
  obtain ⟨_,hi,_⟩ := mem_active.mp h
  exact List.mem_of_getElem? hi

theorem pair_bounded {n m : Nat} {t : List Nat} (he : t ∈ active (pairs n) m)
    (v : Nat) (hv : v ∈ t) : v < n := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp (active_subset he)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact List.mem_range.mp ha
  · exact List.mem_range.mp (List.mem_filter.mp hb).1

theorem triple_bounded {n m : Nat} {t : List Nat} (he : t ∈ active (triples n) m)
    (v : Nat) (hv : v ∈ t) : v < n := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp (active_subset he)
  obtain ⟨b,hb,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact List.mem_range.mp ha
  · exact List.mem_range.mp (List.mem_filter.mp hb).1
  · exact List.mem_range.mp (List.mem_filter.mp hc).1

theorem extend_bounded {n b l : Nat} {t : List Nat}
    (he : t ∈ extendRows n (active (triples n) b) (active (pairs n) l))
    (v : Nat) (hv : v ∈ t) : v < n+1 := by
  rcases List.mem_append.mp he with old | added
  · exact Nat.lt_succ_of_lt (triple_bounded old v hv)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp added
    rcases List.mem_append.mp hv with was | last
    · exact Nat.lt_succ_of_lt (pair_bounded hq v was)
    · have hvn : v = n := by simpa using last
      omega

theorem lookup_word (n w i : Nat) (h : i < n) :
    (permutation n w)[i]?.getD 0 = digit w i := by
  simp [permutation,List.getElem?_map,List.getElem?_range h]

end FleetHelpers.WordRelabel
