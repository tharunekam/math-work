import OMAReductions.R_mo_364725_R2

/-! Restrict a physical chain to the star of an actual face and remove that
face. Put the link vertices first in the oriented join. With this convention
the registered integral boundary commutes in every cardinal grade. -/
namespace W112.PhysicalLinkRestriction

open OMA.S_mo_364725

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

variable {m p : ℕ}

def shuffle (F t : Face m) : ℤ :=
  (-1) ^ (∑ v ∈ t, (F.filter (· < v)).card)

def linkChain (F : Face m) (z : Face m → ℤ) (t : Face m) : ℤ :=
  if Disjoint F t then shuffle F t * z (F ∪ t) else 0

def linkFamily (X : Family m) (F : Face m) : Family m :=
  Finset.univ.filter fun t => t.Nonempty ∧ Disjoint F t ∧ F ∪ t ∈ X

private theorem shuffle_insert (F t : Face m) (v : Fin m) (off : v ∉ t) :
    shuffle F (insert v t) = (-1 : ℤ) ^ (F.filter (· < v)).card * shuffle F t := by
  simp only [shuffle,Finset.sum_insert off,pow_add]

private theorem incidence_union {F t : Face m} (d : Disjoint F t) (v : Fin m) :
    sgn (F ∪ t) v = (-1 : ℤ) ^ (F.filter (· < v)).card * sgn t v := by
  have dis : Disjoint (F.filter (· < v)) (t.filter (· < v)) :=
    Finset.disjoint_left.mpr (fun _ ha hb =>
      Finset.disjoint_left.mp d (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)
  simp only [sgn,Finset.filter_union,Finset.card_union_of_disjoint dis,pow_add]

theorem boundary_at_disjoint (F t : Face m) (z : Face m → ℤ) (d : Disjoint F t) :
    bd (linkChain F z) t = shuffle F t * bd z (F ∪ t) := by
  classical
  unfold bd
  rw [Finset.mul_sum]
  calc
    (∑ v ∈ Finset.univ \ t, sgn (insert v t) v * linkChain F z (insert v t)) =
        ∑ v ∈ Finset.univ \ (F ∪ t), sgn (insert v t) v * linkChain F z (insert v t) := by
      symm
      apply Finset.sum_subset
      · intro v hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right F h)⟩
      · intro v hv hout
        have ht := (Finset.mem_sdiff.mp hv).2
        have member : v ∈ F := by
          by_contra abs
          exact hout (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
            (Finset.mem_union.mp h).elim abs ht⟩)
        have overlap : ¬Disjoint F (insert v t) := fun h =>
          Finset.disjoint_left.mp h member (Finset.mem_insert_self _ _)
        simp [linkChain,overlap]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      have off := (Finset.mem_sdiff.mp hv).2
      have notF : v ∉ F := fun h => off (Finset.mem_union_left t h)
      have notT : v ∉ t := fun h => off (Finset.mem_union_right F h)
      have dis : Disjoint F (insert v t) := by
        apply Finset.disjoint_left.mpr
        intro w hw h
        rcases Finset.mem_insert.mp h with eq | old
        · exact notF (eq ▸ hw)
        · exact Finset.disjoint_left.mp d hw old
      have sets : F ∪ insert v t = insert v (F ∪ t) := by
        ext w
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      rw [linkChain,if_pos dis,shuffle_insert F t v notT,←sets,incidence_union dis]
      ring

/-- This is the complete signed link-chain identity, including the
empty-simplex endpoint and coordinates overlapping the fixed face. -/
theorem boundary_linkChain (F : Face m) (z : Face m → ℤ) :
    bd (linkChain F z) = linkChain F (bd z) := by
  funext t
  by_cases d : Disjoint F t
  · rw [boundary_at_disjoint F t z d,linkChain,if_pos d]
  · rw [linkChain,if_neg d]
    unfold bd
    apply Finset.sum_eq_zero
    intro v _
    have bad : ¬Disjoint F (insert v t) := fun h =>
      d (h.mono_right (Finset.subset_insert _ _))
    simp [linkChain,bad]

theorem link_isChain {X : Family m} (F : Face m) {z : Face m → ℤ}
    (cz : IsChain X (p+F.card) z) : IsChain (linkFamily X F) p (linkChain F z) := by
  intro t nz
  have d : Disjoint F t := by
    by_contra bad
    exact nz (by simp [linkChain,bad])
  have nonzero : z (F ∪ t) ≠ 0 := by
    intro h
    exact nz (by simp [linkChain,h])
  obtain ⟨member,size⟩ := cz (F ∪ t) nonzero
  rw [Finset.card_union_of_disjoint d] at size
  have tc : t.card = p+1 := by omega
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.card_pos.mp (by omega)),
    d,member⟩,tc⟩

theorem link_cycle (F : Face m) {z : Face m → ℤ} (closed : ∀ t, bd z t=0) :
    ∀ t, bd (linkChain F z) t=0 := by
  intro t
  rw [congrFun (boundary_linkChain F z) t]
  simp [linkChain,closed]

end W112.PhysicalLinkRestriction
