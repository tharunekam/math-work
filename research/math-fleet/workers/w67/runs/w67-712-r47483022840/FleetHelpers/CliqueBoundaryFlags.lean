import FleetHelpers.CliqueSwapLoss
import FleetHelpers.CliqueDegrees

namespace FleetHelpers.CliqueBoundaryFlags

open FleetHelpers.CliqueSwapLoss FleetHelpers.CliqueDegrees FleetHelpers.CliqueSwaps

variable {V : Type*} [DecidableEq V]

@[ext] structure FaceFlag (F : Finset (Finset V)) (r k : ℕ) where
  base : Finset V
  added : V
  failed : V
  card_base : base.card = k
  new_added : added ∉ base
  new_failed : failed ∉ base
  distinct : failed ≠ added
  present : Full F r (insert added base)
  absent : ¬ Full F r (insert failed base)

@[ext] structure SwapFlag (F : Finset (Finset V)) (r k : ℕ) where
  old : Finset V
  removed : V
  outsider : V
  card_old : old.card = k + 1
  inside : removed ∈ old
  outside : outsider ∉ old
  present : Full F r old
  absent : ¬ Full F r (insert outsider (old.erase removed))

def toSwap {F : Finset (Finset V)} {r k : ℕ} (f : FaceFlag F r k) : SwapFlag F r k where
  old := insert f.added f.base
  removed := f.added
  outsider := f.failed
  card_old := by simp [f.new_added, f.card_base]
  inside := Finset.mem_insert_self _ _
  outside := by simpa [f.distinct] using f.new_failed
  present := f.present
  absent := by simpa [f.new_added] using f.absent

def toFace {F : Finset (Finset V)} {r k : ℕ} (f : SwapFlag F r k) : FaceFlag F r k where
  base := f.old.erase f.removed
  added := f.removed
  failed := f.outsider
  card_base := by rw [Finset.card_erase_of_mem f.inside, f.card_old]; omega
  new_added := by simp
  new_failed := fun h => f.outside (Finset.mem_of_mem_erase h)
  distinct := fun h => f.outside (h.symm ▸ f.inside)
  present := by simpa [Finset.insert_erase f.inside] using f.present
  absent := f.absent

def boundaryEquiv (F : Finset (Finset V)) (r k : ℕ) : FaceFlag F r k ≃ SwapFlag F r k where
  toFun := toSwap
  invFun := toFace
  left_inv f := by
    apply FaceFlag.ext <;> simp [toSwap, toFace, f.new_added]
  right_inv f := by
    apply SwapFlag.ext <;> simp [toSwap, toFace, Finset.insert_erase f.inside]

theorem boundary_count (F : Finset (Finset V)) (r k : ℕ) :
    Nat.card (FaceFlag F r k) = Nat.card (SwapFlag F r k) :=
  Nat.card_congr (boundaryEquiv F r k)

section Count

variable [Fintype V]

@[simp] theorem addition_mem {F : Finset (Finset V)} {r : ℕ} {A : Finset V} {x : V} :
    x ∈ yes F r A ↔ x ∉ A ∧ Full F r (insert x A) := by
  classical
  simp [yes]

@[simp] theorem failure_mem {F : Finset (Finset V)} {r : ℕ} {A : Finset V} {x : V} :
    x ∈ no F r A ↔ x ∉ A ∧ ¬ Full F r (insert x A) := by
  classical
  simp [no]

abbrev FaceChoices (F : Finset (Finset V)) (r k : ℕ) :=
  (A : ↥((Finset.univ : Finset V).powersetCard k)) ×
    (↥(yes F r A.val) × ↥(no F r A.val))

abbrev SwapChoices (F : Finset (Finset V)) (r k : ℕ) :=
  (B : ↥(cliques F r (k+1))) × (x : ↥((Finset.univ : Finset V) \ B.val)) ×
    ↥(B.val \ goodSwaps F r B.val x.val)

noncomputable def faceEquiv (F : Finset (Finset V)) (r k : ℕ) :
    FaceFlag F r k ≃ FaceChoices F r k where
  toFun f := ⟨⟨f.base, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_base⟩⟩,
    ⟨f.added, addition_mem.mpr ⟨f.new_added, f.present⟩⟩,
    ⟨f.failed, failure_mem.mpr ⟨f.new_failed, f.absent⟩⟩⟩
  invFun f := {
    base := f.1.val
    added := f.2.1.val
    failed := f.2.2.val
    card_base := (Finset.mem_powersetCard.mp f.1.property).2
    new_added := (addition_mem.mp f.2.1.property).1
    new_failed := (failure_mem.mp f.2.2.property).1
    distinct := by
      intro h
      exact (failure_mem.mp f.2.2.property).2 (h.symm ▸ (addition_mem.mp f.2.1.property).2)
    present := (addition_mem.mp f.2.1.property).2
    absent := (failure_mem.mp f.2.2.property).2 }
  left_inv f := by cases f; rfl
  right_inv f := by rcases f with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

noncomputable def swapEquiv (F : Finset (Finset V)) (r k : ℕ) :
    SwapFlag F r k ≃ SwapChoices F r k where
  toFun f := ⟨⟨f.old, mem_cliques.mpr ⟨f.card_old, f.present⟩⟩,
    ⟨f.outsider, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, f.outside⟩⟩,
    ⟨f.removed, Finset.mem_sdiff.mpr ⟨f.inside, fun h =>
      f.absent (mem_goodSwaps.mp h).2⟩⟩⟩
  invFun f := {
    old := f.1.val
    removed := f.2.2.val
    outsider := f.2.1.val
    card_old := (mem_cliques.mp f.1.property).1
    inside := (Finset.mem_sdiff.mp f.2.2.property).1
    outside := (Finset.mem_sdiff.mp f.2.1.property).2
    present := (mem_cliques.mp f.1.property).2
    absent := fun h => (Finset.mem_sdiff.mp f.2.2.property).2
      (mem_goodSwaps.mpr ⟨(Finset.mem_sdiff.mp f.2.2.property).1, h⟩) }
  left_inv f := by cases f; rfl
  right_inv f := by rcases f with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

theorem physical_boundary_sum (F : Finset (Finset V)) (r k : ℕ) :
    (∑ A : ↥((Finset.univ : Finset V).powersetCard k),
      (yes F r A.val).card * (no F r A.val).card) =
    ∑ B : ↥(cliques F r (k + 1)), ∑ x : ↥((Finset.univ : Finset V) \ B.val),
      (B.val \ goodSwaps F r B.val x.val).card := by
  classical
  have eq := Fintype.card_congr (((faceEquiv F r k).symm.trans
    (boundaryEquiv F r k)).trans (swapEquiv F r k))
  simpa [FaceChoices, SwapChoices, Fintype.card_sigma, Fintype.card_prod] using eq

end Count

end FleetHelpers.CliqueBoundaryFlags
