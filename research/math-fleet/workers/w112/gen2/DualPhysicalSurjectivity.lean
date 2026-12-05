import PhysicalSpanningRows
import RegisteredDualTreeCriterion

/-! The ambient physical simplex columns already span the full integral row
lattice for every original. What remains is the selection of a basis among
these actual columns. -/
namespace W112.DualPhysicalSurjectivity

open OMA.S_mo_364725 W112.DualShape
open W112.ComplementGrades (Matches)

variable {m n p : ℕ} {X : Family m}

def fullDual (X : Family m) : Family m := registered (dual (augmented X))

theorem dual_lower (dim : m=n+(p+1)+2) (dx : HasDim X n)
    (s : Face m) (small : s.card≤p+1) : s∈dual (augmented X) := by
  apply mem_dual.mpr
  intro present
  have size := complement_card s
  rcases Finset.mem_insert.mp present with empty | old
  · have zero : sᶜ.card=0 := by rw [empty,Finset.card_empty]
    omega
  · have max := dx.2 _ old
    omega

theorem ambient_matches (dim : m=n+(p+1)+2) (dx : HasDim X n) :
    Matches X (insert ∅ (fullDual X)) := by
  have empty : (∅ : Face m)∈dual (augmented X) := dual_lower dim dx ∅ (by simp)
  have eq : insert ∅ (fullDual X)=dual (augmented X) := Finset.insert_erase empty
  intro t
  rw [eq]
  exact mem_dual

theorem ambient_acyclic (dim : m=n+(p+1)+2) (a : Fin m) (cx : IsComplex X)
    (dx : HasDim X n) (vx : ∀ v : Fin m, {v}∈X) (ax : Acyclic X) :
    Acyclic (fullDual X) := by
  have cd : IsComplex (fullDual X) := registered_complex (dual_down (augmented_down cx))
  have vd (v : Fin m) : {v}∈fullDual X :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty v,dual_lower dim dx {v} (by simp)⟩
  exact (W112.RegisteredAlexanderDual.registered_acyclic_iff_dual
    (ambient_matches dim dx) a cx cd vx vd).mp ax

/-- Every prescribed set of integral coefficients on the nonapex ridges
extends as the boundary of a chain on actual allowed dual chambers. -/
theorem physical_columns_span (dim : m=n+(p+1)+2) (a : Fin m) (cx : IsComplex X)
    (dx : HasDim X n) (vx : ∀ v : Fin m, {v}∈X) (ax : Acyclic X)
    (f : Face m → ℤ) :
    ∃ u : Face m → ℤ, IsChain (fullDual X) (p+1) u ∧
      ∀ r : Face m, r.card=p+1 → a∉r → bd u r=f r := by
  obtain ⟨z,gz,closed,rows⟩ := W112.PhysicalSpanningRows.cycle_with_rows (p:=p) a f
  have cz : IsChain (fullDual X) p z := by
    intro r hr
    have sz := gz r hr
    have pre : r∈dual (augmented X) := dual_lower dim dx r sz.le
    exact ⟨Finset.mem_erase.mpr ⟨(Finset.card_pos.mp (by omega)).ne_empty,pre⟩,sz⟩
  obtain ⟨u,cu,hu⟩ := ambient_acyclic dim a cx dx vx ax p z cz closed
  exact ⟨u,cu,fun r sz hr => (hu r).trans (rows r sz hr)⟩

end W112.DualPhysicalSurjectivity
