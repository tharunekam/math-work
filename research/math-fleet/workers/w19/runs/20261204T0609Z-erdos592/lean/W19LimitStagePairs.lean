/- SPDX-License-Identifier: Apache-2.0
One stage table for the first limit carrier. The Builder chooses the positive
finite height before the two ends of a pair execute their respective scripts.
Each completed physical vertex retains that height under pruning.
-/
import W19PrunableStages
import W19StagedWeaves

namespace W19LimitStagePairs
open Erdos591Proof W19OmegaRows W19OutsideOrdinal W19CursorTransfer W19ControlShape
  W19PhysicalStages W19PrunableStages W19PlainFinish W19RememberedPlay W19MarkedCuts
  W19WeaveTokens W19SparseBuilderLoss
noncomputable section

def pack (d : ℕ) (x : Value (d+1)) : Carrier := row (d+1) (valueEquiv (d+1) x)
def rootChoice : Script Carrier := .builder fun d => sMap (pack d) (root d)
abbrev raw := script rootChoice
abbrev table (g : ℕ → ℕ) (i : ℕ) := HeightTwoGame.stageTable g raw i
abbrev trace (g : ℕ → ℕ) (i : ℕ) := HeightTwoGame.branchTrace g raw i
abbrev cell (g : ℕ → ℕ) (i : ℕ) := HeightTwoGame.stageBatch g raw i
def family (g : ℕ → ℕ) : Set Carrier := {x | ∃ j,(table g j).slot j=.inl x}

theorem mapRead {A B : Type} (f : A → B) (p : Script A) {s y} :
    Reads (sMap f p) s y ↔ ∃ x,Reads p s x ∧ f x=y := by
  induction p generalizing s y with
  | done v =>
    constructor
    · intro seen; cases seen; exact ⟨v,.done _,rfl⟩
    · rintro ⟨x,seen,rfl⟩; cases seen; exact .done _
  | architect p ih =>
    constructor
    · intro seen; cases seen with | architect h => obtain ⟨v,r,rfl⟩ := (ih _).mp h; exact ⟨v,.architect r,rfl⟩
    · rintro ⟨v,r,rfl⟩; cases r with | architect h => exact .architect ((ih _).mpr ⟨v,h,rfl⟩)
  | builder p ih =>
    constructor
    · intro seen; cases seen with | builder h => obtain ⟨v,r,rfl⟩ := (ih _).mp h; exact ⟨v,.builder r,rfl⟩
    · rintro ⟨v,r,rfl⟩; cases r with | builder h => exact .builder ((ih _).mpr ⟨v,h,rfl⟩)
  | cut p ih =>
    constructor
    · intro seen; cases seen with | cut h => obtain ⟨v,r,rfl⟩ := ih.mp h; exact ⟨v,.cut r,rfl⟩
    · rintro ⟨v,r,rfl⟩; cases r with | cut h => exact .cut (ih.mpr ⟨v,h,rfl⟩)

theorem rootRead {s z} (seen : Reads rootChoice s z) :
    ∃ d t, ∃ v : Value (d+1),s=.builder d::t ∧ z=pack d v ∧ Reads (root d) t v := by
  cases seen with
  | @builder _ d t _ inner =>
    obtain ⟨v,rd,rfl⟩ := (mapRead _ _).mp inner
    exact ⟨d,t,v,rfl,rfl,rd⟩

theorem prune : Prunable rootChoice := by
  intro s z rd keep
  obtain ⟨d,t,v,rfl,rfl,seen⟩ := rootRead rd
  obtain ⟨u,chosen,mask⟩ := W19PhysicalPrune.rootPrune keep d seen
  exact ⟨.builder d::u,.builder ((mapRead _ _).mpr ⟨v,chosen,rfl⟩),.builder d mask⟩

def digit (g : ℕ → ℕ) (t : ℕ) := g ((table g t).bound+2)

theorem firstCell (g : ℕ → ℕ) (t : ℕ) (hp : (Nat.unpair t).1=0) :
    ∃ rest,(cell g t).events=.builder (digit g t)::rest := by
  have eq : Nat.pair 0 (Nat.unpair t).2=t := by simpa only [hp] using Nat.pair_unpair t
  have start := HeightTwoGame.stageBatchAtPair g raw 0 (Nat.unpair t).2 raw rfl
  rw [eq] at start
  rw [cell,start]
  exact ⟨_,rfl⟩

theorem firstHeight {g : ℕ → ℕ} {j : ℕ} {x : Carrier} (done : (table g j).slot j=.inl x) :
    height x = digit g (HeightTwoGame.firstStage j)+1 := by
  obtain ⟨hp,rs,times⟩ := HeightTwoGame.firstStageSpec (i:=j) (by rintro rfl; cases done)
  obtain ⟨tail,st⟩ := firstCell g _ hp
  have rd := reads _ (HeightTwoGame.finalStageReads g raw j x done).1
  obtain ⟨d,t,v,word,rfl,_⟩ := rootRead rd
  rw [W19StagePairs.branchTimes,times,List.flatMap_cons,st,List.cons_append,List.map_cons] at word
  have eq := (List.cons.inj word).1
  change Event.builder (digit g _) = Event.builder d at eq
  rw [Event.builder.inj eq]
  rfl

theorem weave {g : ℕ → ℕ} (hg : StrictMono g) {x y : Carrier} (xmem : x∈family g)
    (ymem : y∈family g) (lt : height x < height y) :
    ∃ l r s side,Reads rootChoice l x ∧ Reads rootChoice r y ∧ Weave true l r s side ∧
      (0::s.filterMap Event.number).Pairwise (·<·) ∧ Spaced g [] s := by
  classical
  change ∃ j,(table g j).slot j=.inl x at xmem
  change ∃ j,(table g j).slot j=.inl y at ymem
  have dx := Nat.find_spec xmem
  have dy := Nat.find_spec ymem
  have mono : StrictMono (digit g) := hg.comp (fun _ _ h =>
    Nat.add_lt_add_right (HeightTwoGame.stageBoundMono g raw h) 2)
  rw [firstHeight dx,firstHeight dy] at lt
  exact W19PrunableStages.pair prune g hg dx dy (fun _ h => Nat.find_min xmem h)
    (fun _ h => Nat.find_min ymem h) (mono.lt_iff_lt.mp (Nat.lt_of_succ_lt_succ lt))

end
end W19LimitStagePairs
