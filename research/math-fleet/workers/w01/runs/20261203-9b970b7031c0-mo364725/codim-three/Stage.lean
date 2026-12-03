import Cut
import ConeCollapse

namespace W01MO364725.CodimThree

open OMA.S_mo_364725 W01MO364725.ConeCollapse

/-- Processed vertices record exactly which simplices opposite a vertex have
already been deleted. -/
structure Stage {m : ℕ} (n : ℕ) (X : Finset (Finset (Fin m))) (S : Finset (Fin m))
    (Y : Finset (Finset (Fin m))) : Prop where
  contains : X ⊆ Y
  complex : IsComplex Y
  acyclic : Acyclic Y
  full_ridges : ∀ s : Finset (Fin m), s.card=n → s∈Y
  proper : Finset.univ ∉ Y
  opposite : ∀ v : Fin m, Finset.univ.erase v ∈ Y ↔ v ∉ S

theorem opposite_eq {m : ℕ} {x y : Fin m} :
    Finset.univ.erase x = Finset.univ.erase y ↔ x=y := by
  constructor
  · intro h
    by_contra hn
    have hx : x ∈ Finset.univ.erase y := by simp [hn]
    exact Finset.notMem_erase x Finset.univ (h ▸ hx)
  · rintro rfl; rfl

theorem supersets_pair {m : ℕ} {u v : Fin m} {t : Finset (Fin m)}
    (h : pairComplement u v ⊆ t) :
    t=pairComplement u v ∨ t=Finset.univ.erase u ∨ t=Finset.univ.erase v ∨ t=Finset.univ := by
  classical
  have hx {x : Fin m} (hu : x ≠ u) (hv : x ≠ v) : x∈t := h (mem_pairComplement.mpr ⟨hv,hu⟩)
  by_cases hu : u ∈ t <;> by_cases hv : v ∈ t
  · right; right; right
    apply Finset.eq_univ_of_forall
    intro x
    by_cases ex : x=u
    · exact ex ▸ hu
    by_cases ey : x=v
    · exact ey ▸ hv
    exact hx ex ey
  · right; right; left
    ext x
    constructor
    · intro hxt; exact Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hxt),Finset.mem_univ _⟩
    · intro hxe
      by_cases ex : x=u
      · exact ex ▸ hu
      exact hx ex (Finset.ne_of_mem_erase hxe)
  · right; left
    ext x
    constructor
    · intro hxt; exact Finset.mem_erase.mpr ⟨fun eq => hu (eq ▸ hxt),Finset.mem_univ _⟩
    · intro hxe
      by_cases ex : x=v
      · exact ex ▸ hv
      exact hx (Finset.ne_of_mem_erase hxe) ex
  · left
    exact Finset.Subset.antisymm (fun _ ht => mem_pairComplement.mpr
      ⟨fun eq => hv (eq ▸ ht),fun eq => hu (eq ▸ ht)⟩) h

/-- Starting cone, before a second vertex is processed. -/
def startingCone {m : ℕ} (n : ℕ) (r : Fin m) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun s => s.Nonempty ∧ (s.erase r).card ≤ n+1)

theorem initial_stage {m n : ℕ} {X : Finset (Finset (Fin m))} (hn : 0<n) (hm : m=n+3)
    (hX : IsComplex X) (hd : HasDim X n) (r : Fin m) :
    Stage n X {r} (startingCone n r) := by
  classical
  have herase (x : Fin m) : (Finset.univ.erase x).card=m-1 := by simp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX.1 s hs, (show (s.erase r).card ≤ s.card from Finset.card_erase_le).trans (hd.2 s hs)⟩
  · refine ⟨fun s hs => (Finset.mem_filter.mp hs).2.1,?_⟩
    intro s hs t ht hts
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,
      (Finset.card_le_card (Finset.erase_subset_erase r hts)).trans (Finset.mem_filter.mp hs).2.2⟩
  · apply acyclic_cone r
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_nonempty _ _,?_⟩
    by_cases hr : r ∈ s
    · rw [Finset.insert_eq_of_mem hr]
      exact (Finset.mem_filter.mp hs).2.2
    · rw [Finset.erase_insert hr]
      simpa only [Finset.erase_eq_of_notMem hr] using (Finset.mem_filter.mp hs).2.2
  · intro s hsc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mp (by omega),
      (show (s.erase r).card ≤ s.card from Finset.card_erase_le).trans (by omega)⟩
  · intro hs
    have h := (Finset.mem_filter.mp hs).2.2
    rw [herase] at h
    omega
  · intro x
    constructor
    · intro hx hrx
      have heq := Finset.mem_singleton.mp hrx
      subst x
      have hc := (Finset.mem_filter.mp hx).2.2
      rw [Finset.erase_idem,herase] at hc
      omega
    · intro hx
      have hne : x ≠ r := fun eq => hx (Finset.mem_singleton.mpr eq)
      have hc := pairComplement_card hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by rw [herase]; omega),
        by change (pairComplement x r).card≤n+1; omega⟩

end W01MO364725.CodimThree
