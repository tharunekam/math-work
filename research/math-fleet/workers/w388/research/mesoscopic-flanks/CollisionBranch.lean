prelude
import PrivateDistance

namespace PrivateDistance

/-- More uncovered sites than editable rows forces a new class through two sites.
    The difference of these sites names a multiple of its modulus. -/
theorem collision_on_current_holes (holes rows : List Nat) (b : Nat → Nat)
    (distinct : holes.Nodup) (many : rows.length < holes.length)
    (covers : ∀ u ∈ holes, ∃ p ∈ rows, u%p=b p%p) :
    ∃ p ∈ rows, ∃ u ∈ holes, ∃ v ∈ holes,
      u<v ∧ u%p=b p%p ∧ v%p=b p%p ∧ p∣v-u := by
  classical
  let owner (u : Nat) := if hu : u∈holes then (covers u hu).choose else 0
  have spec (u : Nat) (hu : u∈holes) : owner u ∈ rows ∧ u%(owner u)=b (owner u)%(owner u) := by
    simpa only [owner,dif_pos hu] using (covers u hu).choose_spec
  have sub : holes.map owner ⊆ rows := fun _ hx => by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact (spec u hu).1
  apply Classical.byContradiction
  intro none
  have pair (u v : Nat) (hu : u∈holes) (hv : v∈holes) (lt : u<v)
      (eq : owner u=owner v) : False := by
    have one := spec u hu
    have two := spec v hv
    rw [← eq] at two
    have div := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (two.2.trans one.2.symm))
    exact none ⟨owner u,one.1,u,hu,v,hv,lt,one.2,two.2,div⟩
  have nd : (holes.map owner).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro u v hu hv ne eq
    cases Nat.lt_or_ge u v with
    | inl lt => exact pair u v hu hv lt eq
    | inr ge =>
      have lt : v<u := by omega
      exact pair v u hv hu lt eq.symm
  have bound := nd.length_le_of_subset sub
  simp only [List.length_map] at bound
  omega

end PrivateDistance
#print axioms PrivateDistance.collision_on_current_holes
