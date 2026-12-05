import UnimodularPhysicalSelection

/-! The selectable matrix is a column submatrix of a single fixed, explicitly
surjective signed boundary matrix. Any embedding of actual nonapex ridges into
actual allowed chambers prescribes a dual candidate; no topological predicate
on the chosen embedding is required. -/
namespace W112.AmbientUnitMinor

open OMA.S_mo_364725 W112.DualShape
open W112.FinitePhysicalSelection W112.PhysicalIncidenceMatrix
open W112.DualPhysicalSurjectivity (fullDual dual_lower)
open W112.UnimodularPhysicalSelection

variable {m n p : ℕ} {X : Family m} {a : Fin m}

def includeChamber (T : DualCandidates X (p+1)) :
    Chamber (registered T.val) p ↪ Chamber (fullDual X) p where
  toFun s := ⟨s.val,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp s.property.1).1,
    T.property.2.1 (Finset.mem_erase.mp s.property.1).2⟩,s.property.2⟩
  inj' _ _ eq := Subtype.ext (congrArg (fun t : Chamber (fullDual X) p => t.val) eq)

/-- The augmented complex comprising the full lower skeleton and precisely
the chambers selected by the embedding. -/
noncomputable def selected (k : Ridge a p ↪ Chamber (fullDual X) p) : Family m := by
  classical
  exact Finset.univ.filter fun t => t.card ≤ p+1 ∨ ∃ r, (k r).val=t

private theorem mem_selected (k : Ridge a p ↪ Chamber (fullDual X) p) (s : Face m) :
    s ∈ selected k ↔ s.card ≤ p+1 ∨ ∃ r, (k r).val=s := by
  classical
  simp [selected]

noncomputable def candidateFrom (dim : m = n+(p+1)+2) (dx : HasDim X n)
    (k : Ridge a p ↪ Chamber (fullDual X) p) : DualCandidates X (p+1) := by
  refine ⟨selected k,?_,?_,?_,?_⟩
  · intro s t hs sub
    apply (mem_selected k t).mpr
    rcases (mem_selected k s).mp hs with small | ⟨r,eq⟩
    · exact Or.inl ((Finset.card_le_card sub).trans small)
    · by_cases same : t=s
      · exact Or.inr ⟨r,eq.trans same.symm⟩
      · have strict : t ⊂ s := (Finset.ssubset_iff_subset_ne).mpr ⟨sub,same⟩
        have size := Finset.card_lt_card strict
        have top := (k r).property.2
        rw [eq] at top
        exact Or.inl (by omega)
  · intro s hs
    rcases (mem_selected k s).mp hs with small | ⟨r,eq⟩
    · exact dual_lower dim dx s small
    · rw [←eq]
      exact (Finset.mem_erase.mp (k r).property.1).2
  · intro s small
    exact (mem_selected k s).mpr (Or.inl small)
  · intro s hs
    rcases (mem_selected k s).mp hs with small | ⟨r,eq⟩
    · omega
    · rw [←eq]
      exact (k r).property.2.le

private def selectedMap (k : Ridge a p ↪ Chamber (fullDual X) p) :
    Ridge a p → Chamber (registered (selected k)) p := fun r =>
  ⟨(k r).val,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (k r).property.1).1,
    (mem_selected k _).mpr (Or.inr ⟨r,rfl⟩)⟩,(k r).property.2⟩

private theorem selected_bijective (k : Ridge a p ↪ Chamber (fullDual X) p) :
    Function.Bijective (selectedMap k) := by
  constructor
  · intro r t eq
    exact k.injective (Subtype.ext (congrArg (fun v : Chamber (registered (selected k)) p => v.val) eq))
  · intro t
    have member := (Finset.mem_erase.mp t.property.1).2
    rcases (mem_selected k t.val).mp member with small | ⟨r,eq⟩
    · have size := t.property.2
      omega
    · exact ⟨r,Subtype.ext eq⟩

def HasAmbientUnit (a : Fin m) (X : Family m) (p : ℕ) : Prop :=
  ∃ k : Ridge a p ↪ Chamber (fullDual X) p,
    ((matrix a (fullDual X) p).submatrix id k).det = 1 ∨
      ((matrix a (fullDual X) p).submatrix id k).det = -1

theorem board_unit_iff (dim : m = n+(p+1)+2) (dx : HasDim X n) (a : Fin m) :
    (∃ (T : DualCandidates X (p+1)) (e : Ridge a p ≃ Chamber (registered T.val) p),
      ((matrix a (registered T.val) p).submatrix id e).det = 1 ∨
        ((matrix a (registered T.val) p).submatrix id e).det = -1) ↔ HasAmbientUnit a X p := by
  classical
  constructor
  · rintro ⟨T,e,unit⟩
    exact ⟨e.toEmbedding.trans (includeChamber T),unit⟩
  · rintro ⟨k,unit⟩
    let T := candidateFrom dim dx k
    let e := Equiv.ofBijective (selectedMap k) (selected_bijective k)
    exact ⟨T,e,unit⟩

def AmbientMinorSelection : Prop :=
  ∀ (n m p : ℕ) (X : Family m), 0 < n → m = n+(p+1)+2 → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v} ∈ X) → Acyclic X → ∀ a : Fin m, HasAmbientUnit a X p

/-- No auxiliary chosen complexes occur on the right. -/
theorem root_iff_ambient_unit_minor :
    (type_of% @OMA.S_mo_364725.main) ↔ AmbientMinorSelection := by
  rw [root_iff_unit_determinant]
  constructor
  · intro solve n m p X hn dim cx dx vx ax a
    exact (board_unit_iff dim dx a).mp (solve n m p X hn dim cx dx vx ax a)
  · intro solve n m p X hn dim cx dx vx ax a
    exact (board_unit_iff dim dx a).mpr (solve n m p X hn dim cx dx vx ax a)

end W112.AmbientUnitMinor
