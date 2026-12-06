import W390DeletionWitnesses
import W390SevenObstruction
import Mathlib.Data.Fin.SuccPred

namespace W390ProperLinks

open W390SevenPattern W390DeletionWitnesses

/-- A clean uniform host with one pivot and exactly the given link vertices. -/
def HasCleanHost (S : Finset (Fin 7)) : Prop :=
    ∃ G : Finset (Finset (Option ↥S)),
      G ⊆ (Finset.univ : Finset (Option ↥S)).powersetCard 3 ∧
      W390Structure.Clean G ∧
      ∀ i j : ↥S, ({none, some i, some j} : Finset (Option ↥S)) ∈ G ↔
        ({i.val, j.val} : Finset (Fin 7)) ∈ patternEdges

/-- Exhibit the host by pulling a vertex-deletion witness back to the desired labels. -/
theorem every_proper_induced_subgraph (S : Finset (Fin 7)) (hS : S ≠ Finset.univ) :
    HasCleanHost S := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin 7, d ∉ S := by
    by_contra! hall
    exact hS (Finset.ext fun x => ⟨fun _ => Finset.mem_univ _, fun _ => hall x⟩)
  have ranks (i : ↥S) : ∃ j : Fin 6, d.succAbove j = i.val :=
    Fin.exists_succAbove_eq (show i.val ≠ d from fun eq => hd (eq ▸ i.property))
  choose r hr using ranks
  let f : Option ↥S → Fin 7 := fun
    | none => 0
    | some i => (r i).succ
  let H := W390Clone.pull f (witness d)
  have hu := W390Clone.pull_uniform f (witness d)
  have hc := W390Clone.pull_clean f (witness d) (uniform d) Finset.univ
    (fun _ => Finset.mem_univ _) ((W390Clone.cleanOn_univ_iff _ (uniform d)).mpr (clean d))
  refine ⟨H, hu, (W390Clone.cleanOn_univ_iff H hu).mp hc, ?_⟩
  intro i j
  let e : Finset (Option ↥S) := {none, some i, some j}
  have hi : e.image f = ({0, (r i).succ, (r j).succ} : Finset (Fin 7)) := by
    change ({none, some i, some j} : Finset (Option ↥S)).image f = {f none, f (some i), f (some j)}
    simp only [Finset.image_insert, Finset.image_singleton]
  have link : e.image f ∈ witness d ↔ ({i.val, j.val} : Finset (Fin 7)) ∈ patternEdges := by
    rw [hi]
    simpa only [hr i, hr j] using pivot_link d (r i) (r j)
  change e ∈ W390Clone.pull f (witness d) ↔ _
  rw [W390Clone.mem_pull]
  refine ⟨fun h => link.mp h.2, ?_⟩
  intro h
  have himage := link.mpr h
  have hthree := (Finset.mem_powersetCard.mp (uniform d himage)).2
  have hle : (e.image f).card ≤ e.card := Finset.card_image_le
  have hmax : e.card ≤ 3 := Finset.card_le_three
  exact ⟨by omega, himage⟩

/-- Every proper induced subgraph occurs, and the full seven-vertex graph is excluded. -/
theorem hasCleanHost_iff_ne_univ (S : Finset (Fin 7)) :
    HasCleanHost S ↔ S ≠ Finset.univ := by
  refine ⟨?_, every_proper_induced_subgraph S⟩
  rintro ⟨G, uniform, clean, link⟩ rfl
  let label (i : Fin 7) : ↥(Finset.univ : Finset (Fin 7)) := ⟨i, Finset.mem_univ _⟩
  have onHost := (W390Clone.cleanOn_univ_iff G uniform).mpr clean
  apply W390SevenObstruction.absent_on_clean_set G uniform Finset.univ onHost
    none (Finset.mem_univ _) (fun i => some (label i)) (fun _ => Finset.mem_univ _)
  exact fun i j _ => link (label i) (label j)

end W390ProperLinks
