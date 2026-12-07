import FieldRootExcluded

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.FieldTables

noncomputable def renumber (R : Nat → ℝ) (π : Equiv.Perm (Fin 4)) (i : Nat) : ℝ :=
  if h : i<4 then R (π ⟨i,h⟩).val else R i

theorem renumber_short (R : Nat → ℝ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    renumber R π i.val = R (π i).val := by simp [renumber,i.isLt]

theorem renumber_top (R : Nat → ℝ) (π : Equiv.Perm (Fin 4)) :
    renumber R π 4=R 4 := by simp [renumber]

noncomputable def enumerate {n : Nat} (g : Fin n ↪ Plane) (fallback : Plane) (i : Nat) : Plane :=
  if h : i<n then g ⟨i,h⟩ else fallback

theorem enumerate_at {n : Nat} (g : Fin n ↪ Plane) (p : Plane) (i : Fin n) :
    enumerate g p i.val=g i := by simp [enumerate,i.isLt]

theorem indexed_core {n : Nat} (g : Fin n ↪ Plane) (p : Plane) :
    physicalCore n (enumerate g p) = Finset.univ.map g := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_physicalCore.mp h
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,(enumerate_at g p ⟨i,hi⟩).symm.trans eq⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact mem_physicalCore.mpr ⟨i.val,i.isLt,enumerate_at g p i⟩

/-- Within a globally largest size, every diameter-avoiding replacement is
itself inclusion-maximal, so it satisfies the original RootExcluded interface. -/
theorem maximal_of_size {A B : Finset Plane} {D : ℝ} {n : Nat}
    (cap : ∀ C⊆A,avoids C D → C.card≤n) (size : B.card=n) (free : avoids B D) :
    MaximalAvoiding A B D := by
  refine ⟨free,?_⟩
  intro C sub inside safe
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  rw [size]
  exact cap C inside safe

/-- Transfer the full physical eleven-site context, including the frequencies
of the original diameter and all four shorter radii, to the replacement chart. -/
theorem rechart_context {A : Finset Plane} {n₀ n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n₀ x R) (cap : ∀ C⊆A,avoids C (R 4) → C.card≤n)
    (g : Fin n ↪ Plane) (π : Equiv.Perm (Fin 4)) (inside : ∀ i,g i∈A)
    (safe : avoids (Finset.univ.map g) (R 4)) :
    ElevenCoreContext A n (enumerate g (x 0)) (renumber R π) := by
  classical
  have sub : Finset.univ.map g⊆A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact inside i
  refine ⟨c.size,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [indexed_core] using sub
  · intro i hi j hj neq same
    have h : g ⟨i,hi⟩=g ⟨j,hj⟩ :=
      (enumerate_at g (x 0) ⟨i,hi⟩).symm.trans (same.trans (enumerate_at g (x 0) ⟨j,hj⟩))
    exact neq (congrArg Fin.val (g.injective h))
  · rw [indexed_core,renumber_top]
    exact maximal_of_size cap (by simp) safe
  · intro i hi
    rcases lt_or_eq_of_le hi with h|rfl
    · rw [renumber_short R π ⟨i,h⟩]
      exact c.nonneg _ (π ⟨i,h⟩).isLt.le
    · rw [renumber_top]
      exact c.nonneg _ (by decide)
  · intro i h
    rw [renumber_short R π ⟨i,h⟩]
    exact c.positive _ (π ⟨i,h⟩).isLt
  · intro i j eq
    rw [renumber_short R π i,renumber_short R π j] at eq
    exact π.injective (c.injective eq)
  · intro i hi
    rw [renumber_short R π ⟨i,hi⟩,renumber_top]
    exact c.top _ (π ⟨i,hi⟩).isLt
  · intro u hu v hv uv
    obtain ⟨k,hk,dist⟩ := c.measured u hu v hv uv
    rcases lt_or_eq_of_le hk with h|rfl
    · let i : Fin 4 := π.symm ⟨k,h⟩
      refine ⟨i.val,i.isLt.le,?_⟩
      rw [renumber_short R π i]
      simpa [i] using dist
    · exact ⟨4,by decide,dist.trans (renumber_top R π).symm⟩
  · simpa only [renumber_top] using c.rare
  · intro i hi
    rw [renumber_short R π ⟨i,hi⟩]
    exact c.popular _ (π ⟨i,hi⟩).isLt

/-- Any short-colour word on n sites of A is impossible if its word is
already RootExcluded and n is the maximum diameter-avoiding cardinality. -/
theorem excluded_replacement {A : Finset Plane} {n₀ n w : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n₀ x R) (cap : ∀ C⊆A,avoids C (R 4) → C.card≤n)
    (g : Fin n ↪ Plane) (π : Equiv.Perm (Fin 4)) (inside : ∀ i,g i∈A)
    (pattern : ∀ i j : Fin n,i<j →
      sqDist (g i) (g j)=(R (π (colour (k:=4) w i j)).val)^2)
    (excluded : RootExcluded n w) : False := by
  classical
  have short {i j : Fin n} (ij : i<j) : dist (g i) (g j)≠R 4 := by
    let k : Fin 4 := π (colour (k:=4) w i j)
    have h : dist (g i) (g j)=R k.val :=
      (sq_eq_sq₀ dist_nonneg (c.positive k.val k.isLt).le).mp (pattern i j ij)
    rw [h]
    exact (c.top k.val k.isLt).ne
  have safe : avoids (Finset.univ.map g) (R 4) := by
    intro u hu v hv uv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    have ne : i≠j := fun e => uv (congrArg g e)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact short lt
    · simpa only [dist_comm (g i) (g j)] using short gt
  apply excluded A (enumerate g (x 0)) (renumber R π) (rechart_context c cap g π inside safe)
  intro i j lt
  rw [enumerate_at,enumerate_at,renumber_short]
  exact pattern i j lt

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.indexed_core
#print axioms Erdos132.FieldTables.Exceptional.maximal_of_size
#print axioms Erdos132.FieldTables.Exceptional.rechart_context
#print axioms Erdos132.FieldTables.Exceptional.excluded_replacement
