import Mathlib

/-! Exhaustive augmentation up to relabeling fixing the unused thirteenth point. -/
namespace E19Augmentation

abbrev V := Fin 13
abbrev Block := Finset V
abbrev Family := Finset Block
abbrev Perm := Equiv.Perm V

def moveLine (e : Perm) (a : Block) : Block := a.map e.toEmbedding
def move (e : Perm) (F : Family) : Family := F.image (moveLine e)
def Equivalent (F C : Family) : Prop := ∃ e : Perm, e 12 = 12 ∧ move e F = C

private theorem move_trans (f g : Perm) (F : Family) :
    move (f.trans g) F = move g (move f F) := by
  unfold move
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  exact (Finset.map_map f.toEmbedding g.toEmbedding a).symm

theorem elementary_step (f : Perm) (F C : Family) {b : Block}
    (inF : b ∈ F) (repr : move f (F.erase b) = C) :
    moveLine f b ∉ C ∧ move f F = insert (moveLine f b) C := by
  constructor
  · rw [←repr]
    intro hb
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_erase.mp ha).1 (Finset.map_injective f.toEmbedding eq)
  · calc
      move f F = move f (insert b (F.erase b)) := congrArg (move f) (Finset.insert_erase inF).symm
      _ = insert (moveLine f b) (move f (F.erase b)) := Finset.image_insert _ _ _
      _ = _ := by rw [repr]

/-- Every admissible family is represented at its exact cardinality. The
extension predicate can impose a size order or any other invariant condition. -/
theorem census_complete (models : ℕ → Finset Family) (valid : Family → Prop)
    (eligible : Family → Block → Prop) (empty : ∅ ∈ models 0)
    (peel : ∀ F, valid F → F.Nonempty →
      ∃ b ∈ F, valid (F.erase b) ∧ eligible (F.erase b) b)
    (invariant : ∀ (f : Perm), f 12 = 12 → ∀ F b, eligible F b →
      eligible (move f F) (moveLine f b))
    (extend : ∀ r, ∀ C ∈ models r, ∀ b ∉ C, eligible C b →
      ∃ D ∈ models (r+1), Equivalent (insert b C) D)
    (F : Family) (good : valid F) : ∃ C ∈ models F.card, Equivalent F C := by
  classical
  suffices inductionStep : ∀ r : ℕ, ∀ A : Family, A.card = r → valid A →
      ∃ C ∈ models r, Equivalent A C by
    exact inductionStep F.card F rfl good
  intro r
  induction r with
  | zero =>
    intro A size _
    have eq : A = ∅ := Finset.card_eq_zero.mp size
    subst A
    exact ⟨∅,empty,Equiv.refl _,rfl,by simp [move]⟩
  | succ r ih =>
    intro A size goodA
    have inhabited : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b,hb,previous,canAdd⟩ := peel A goodA inhabited
    have smaller := Finset.card_erase_of_mem hb
    obtain ⟨C,hC,f,fixF,repF⟩ := ih (A.erase b) (by omega) previous
    obtain ⟨missing,reconstruct⟩ := elementary_step f A C hb repF
    have legal := invariant f fixF (A.erase b) b canAdd
    rw [repF] at legal
    obtain ⟨D,hD,g,fixG,repG⟩ := extend r C hC (moveLine f b) missing legal
    refine ⟨D,hD,f.trans g,?_,?_⟩
    · change g (f 12) = 12
      rw [fixF,fixG]
    · rw [move_trans,reconstruct,repG]

/-- Sorting augmentations by the cardinality of the new line survives arbitrary point relabeling. -/
theorem size_order_invariant (f : Perm) (F : Family) (b : Block)
    (ordered : ∀ a ∈ F, b.card ≤ a.card) :
    ∀ a ∈ move f F, (moveLine f b).card ≤ a.card := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  simpa only [moveLine,Finset.card_map] using ordered u hu

/-- Normalize the single missing point to 12 before starting the hole-fixed census. -/
theorem normalize_hole (F : Family) (support : (F.biUnion id).card = 12) :
    ∃ e : Perm, ∀ b ∈ move e F, (12 : V) ∉ b := by
  classical
  have missing : ∃ u : V, u ∉ F.biUnion id := by
    by_contra! all
    have full : F.biUnion id = Finset.univ := Finset.eq_univ_of_forall all
    rw [full,Finset.card_univ,Fintype.card_fin] at support
    omega
  obtain ⟨u,hu⟩ := missing
  let e : Perm := Equiv.swap u 12
  refine ⟨e,?_⟩
  intro b hb contains
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp contains
  have swap : e u = 12 := Equiv.swap_apply_left _ _
  have vu : v = u := e.injective (eq.trans swap.symm)
  exact hu (Finset.mem_biUnion.mpr ⟨a,ha,vu ▸ hv⟩)

end E19Augmentation
#print axioms E19Augmentation.elementary_step
#print axioms E19Augmentation.census_complete
#print axioms E19Augmentation.size_order_invariant
#print axioms E19Augmentation.normalize_hole
