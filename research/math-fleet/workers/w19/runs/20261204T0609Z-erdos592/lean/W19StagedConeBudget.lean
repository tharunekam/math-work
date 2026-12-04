/- SPDX-License-Identifier: Apache-2.0
Concrete height-three staged completion cones. All ordinal induction and
stage-rank hypotheses are derived from the genuine table. The remaining
geometric input is ordered separation of siblings of a head-zero slot.
-/
import W19StageFrontierUpdate
import W19OrderedFrontierCones
import W19OutsideOrdinal
namespace W19StagedConeBudget
open Set Ordinal Erdos591Proof W19OmegaRows W19OutsideOrdinal W19CursorTransfer W19PhysicalStages
  W19FrontierWeight W19RootFrontierWeight W19StageFrontierTrace W19StageFrontierUpdate W19OrderedFrontierCones
noncomputable section
abbrev N := Nest ℕ 3
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

def cone (g : ℕ → ℕ) (i : ℕ) : Set N :=
  {z | ∃ j,∃ v : Value 3,Relation.ReflTransGen HeightTwoGame.SlotChild i j ∧
    (table g 2 j).slot j=.inl v ∧ valueEquiv 3 v=z}

def whole (g : ℕ → ℕ) : Set N := (valueEquiv 3) '' staged 2 g

def ended (g : ℕ → ℕ) (i : ℕ) := ∃ u,trace g 2 i=u++[.cut]

def budgetAt (g : ℕ → ℕ) (F : Frontier) (S : Set N) :=
  ∃ i, parsed g 2 i=some F ∧ ended g i ∧ S=cone g i

def childIndex (i k : ℕ) := Nat.pair i k+1

theorem cone_nonempty (g : ℕ → ℕ) (i : ℕ) : (cone g i).Nonempty := by
  cases h : (table g 2 i).slot i with
  | inl x => exact ⟨_,i,x,.refl,h,rfl⟩
  | inr p =>
    obtain ⟨j,x,desc,done⟩ := HeightTwoGame.finalDescendant g (raw 2) p i h
    exact ⟨_,j,x,desc.to_reflTransGen,done,rfl⟩

theorem cone_sub_whole (g : ℕ → ℕ) (i : ℕ) : cone g i⊆whole g := by
  rintro _ ⟨j,v,_,done,rfl⟩
  exact ⟨v,⟨j,done⟩,rfl⟩

theorem child_sub (g : ℕ → ℕ) (i k : ℕ) : cone g (childIndex i k)⊆cone g i := by
  rintro _ ⟨j,v,desc,done,rfl⟩
  exact ⟨j,v,desc.head ⟨Nat.pair i k,rfl,by simp⟩,done,rfl⟩

theorem branch_end (g : ℕ → ℕ) {t : ℕ} (cellEnd : ∃ u,(cell g 2 t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u) :
    ended g (t+1) := by
  obtain ⟨u,eq,_⟩ := cellEnd
  exact ⟨trace g 2 (Nat.unpair t).1++u,by rw [trace,HeightTwoGame.branchTrace,eq,List.append_assoc]⟩

def Ordered (g : ℕ → ℕ) : Prop :=
  ∀ i F, parsed g 2 i=some (0::F) → ended g i →
    ∀ j k,j<k → ∀ x∈cone g (childIndex i j),∀ y∈cone g (childIndex i k),x<y

theorem rules {g : ℕ → ℕ} (hg : StrictMono g) (ordered : Ordered g) : Rules (budgetAt g) where
  done := by rintro S ⟨i,_,_,rfl⟩; exact cone_nonempty g i
  leaf := by
    rintro F S ⟨i,hp,ends,rfl⟩
    refine ⟨fun k => cone g (childIndex i k),child_sub g i,ordered i F hp ends,?_⟩
    intro k
    obtain ⟨_,next,_,cut⟩ := child_at_pair hg hp k
    exact ⟨_,next,branch_end g cut,rfl⟩
  branch := by
    rintro h F S ⟨i,hp,_,rfl⟩ k
    obtain ⟨le,next,_,cut⟩ := child_at_pair hg hp k
    exact ⟨_,le,_,child_sub g i k,_,next,branch_end g cut,rfl⟩

theorem starts {g : ℕ → ℕ} (hg : StrictMono g) (k : ℕ) :
    ∃ r≥k,∃ T⊆whole g,budgetAt g (initialPositive r) T := by
  obtain ⟨le,next,cut⟩ := initial_child hg 2 k
  exact ⟨_,le,_,cone_sub_whole g _,_,next,branch_end g cut,rfl⟩

/-- Full order type of this particular staged family under its one
outstanding sibling-ordering condition. All other cone rules are proved. -/
theorem full {g : ℕ → ℕ} (hg : StrictMono g) (ordered : Ordered g) :
    typeLT (whole g)=rank 3 := by
  have h := full_type (rules hg ordered) (S:=whole g)
    (ambient:=by simpa only [rank,opow_natCast] using level_type 3) (starts hg)
  simpa only [rank,opow_natCast] using h

end
end W19StagedConeBudget
