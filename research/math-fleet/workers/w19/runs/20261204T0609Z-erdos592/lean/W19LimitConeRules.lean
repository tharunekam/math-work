/- SPDX-License-Identifier: Apache-2.0
Ordered completion cones on one table whose physical heights can vary.
Leaves separate by the first Builder coordinate after the shared cut.
-/
import W19LimitStageFrontier
import W19StagedFullType

namespace W19LimitConeRules
open Erdos591Proof W19OmegaRows W19LimitStagePairs W19LimitStageFrontier W19PhysicalStages
  W19ControlShape W19MarkedCuts W19FrontierWeight W19StageSiblingReads W19OrderedFrontierCones
  W19OutsideOrdinal W19PhysicalLeafMask
noncomputable section

def cone (g : ℕ → ℕ) (i : ℕ) : Set Carrier := {z | ∃ j,
    Relation.ReflTransGen HeightTwoGame.SlotChild i j ∧ (tb g j).slot j=.inl z}
def ended (g : ℕ → ℕ) (i : ℕ) := ∃ u,tr g i=u++[.cut]
def budget (g : ℕ → ℕ) (F : Frontier) (S : Set Carrier) := ∃ i,cursor (tr g i)=some F ∧ ended g i ∧ S=cone g i
abbrev childIndex := W19StagedConeBudget.childIndex

theorem nonempty (g : ℕ → ℕ) (i : ℕ) : (cone g i).Nonempty := by
  cases e : (tb g i).slot i with
  | inl v => exact ⟨v,i,.refl,e⟩
  | inr p =>
    obtain ⟨j,v,desc,done⟩ := HeightTwoGame.finalDescendant g mixed p i e
    exact ⟨v,j,desc.to_reflTransGen,done⟩

theorem subset (g : ℕ → ℕ) (i : ℕ) : cone g i⊆family g :=
  fun _ ⟨j,_,done⟩ => ⟨j,done⟩

theorem nested (g : ℕ → ℕ) (i k : ℕ) : cone g (childIndex i k)⊆cone g i :=
  fun _ ⟨j,desc,done⟩ => ⟨j,desc.head ⟨Nat.pair i k,rfl,by simp⟩,done⟩

theorem branchEnd (g : ℕ → ℕ) {t : ℕ} (fin : ∃ u,(ce g t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u) :
    ended g (t+1) := by
  obtain ⟨u,eq,_⟩ := fin
  exact ⟨tr g (Nat.unpair t).1++u,by rw [tr,W19LimitStagePairs.trace,HeightTwoGame.branchTrace,eq,List.append_assoc]⟩

theorem cleanMask {k : ℕ → Bool} {s t} (mask : LeafMask k s t) (b : Bool) : Clean b t := by
  induction mask generalizing b with
  | nil => trivial
  | builder _ _ ih | architect _ _ ih | dropBuilder _ _ ih | dropArchitect _ _ ih => exact ih false
  | leaf _ _ ih => exact ⟨rfl,ih true⟩

theorem afterCut {x y : Carrier} {p s t : List Event} {a b : ℕ} (lt : a<b)
    (hx : Reads rootChoice (p++ .cut :: .builder a :: s) x)
    (hy : Reads rootChoice (p++ .cut :: .builder b :: t) y) : x<y := by
  cases p with
  | nil => cases hx
  | cons act p =>
    cases act with
    | cut | architect => cases hx
    | builder d =>
      cases hx with
      | builder xx =>
        cases hy with
        | builder yy =>
          obtain ⟨u,ru,rfl⟩ := (mapRead _ _).mp xx
          obtain ⟨v,rv,rfl⟩ := (mapRead _ _).mp yy
          exact row_mono (d+1) (W19PostCutTranscript.physicalOrderAfterCut d lt ru rv)

theorem firstBuilder {g : ℕ → ℕ} (hg : StrictMono g) {i : ℕ} {F : Frontier}
    (live : cursor (tr g i)=some (0::F)) {u : List OEvent} (start : tr g i=u++[.cut])
    (k : ℕ) {x : Carrier} (hx : x∈cone g (childIndex i k)) :
    ∃ a∈(ce g (Nat.pair i k)).events.filterMap HeightTwoGame.Event.number,
      ∃ tail,Reads rootChoice (u.map event ++ .cut :: .builder a :: tail) x := by
  let t := Nat.pair i k
  obtain ⟨j,desc,done⟩ := hx
  have extend : ∃ tail,tr g j=tr g (childIndex i k)++tail := by
    rcases desc.cases_tail with rfl|⟨p,ip,pj⟩
    · exact ⟨[],(List.append_nil _).symm⟩
    · exact HeightTwoGame.branchExtends _ _ (Relation.TransGen.tail' ip pj)
  obtain ⟨rest,ext⟩ := extend
  have eq : tr g (childIndex i k)=tr g i++(ce g t).events := by
    simp [tr,childIndex,W19StagedConeBudget.childIndex,W19LimitStagePairs.trace,HeightTwoGame.branchTrace,t]
  rw [eq,start] at ext
  have rd := reads _ (HeightTwoGame.finalStageReads g mixed j x done).1
  change Reads rootChoice ((tr g j).map event) x at rd
  obtain ⟨_,_,mask⟩ := prune rd (fun _ => true)
  have clean := cleanMask mask false
  rw [ext,List.map_append,List.map_append,List.map_append] at rd clean
  have con : W19StageFrontierTrace.control (ce g t).events=[.cut] := (child hg live k).2.2.1
  cases e : (ce g t).events with
  | nil => rw [e] at con; contradiction
  | cons act vs =>
    cases act with
    | architect a =>
      rw [e] at con
      change Event.architect a :: _=[.cut] at con
      cases (List.cons.inj con).1
    | cut =>
      rw [e] at clean
      exact (collision false (u.map event) (vs.map event++rest.map event)
        (by simpa only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,event] using clean)).elim
    | builder a =>
      refine ⟨a,List.mem_cons_self,vs.map event++rest.map event,?_⟩
      rw [e] at rd
      simpa only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,event] using rd

theorem ordered {g : ℕ → ℕ} (hg : StrictMono g) {i : ℕ} {F : Frontier}
    (live : cursor (tr g i)=some (0::F)) (end' : ended g i) {j k : ℕ} (lt : j<k)
    {x y : Carrier} (hx : x∈cone g (childIndex i j)) (hy : y∈cone g (childIndex i k)) : x<y := by
  obtain ⟨p,ep⟩ := end'
  obtain ⟨a,ha,_,rd⟩ := firstBuilder hg live ep j hx
  obtain ⟨b,hb,_,rd'⟩ := firstBuilder hg live ep k hy
  have hi := (HeightTwoGame.stageInterval g hg mixed ha).2
  have hj := (HeightTwoGame.stageInterval g hg mixed hb).1
  exact afterCut ((hi.trans ((HeightTwoGame.stageBoundMono g mixed).monotone (Nat.pair_lt_pair_right i lt))).trans_lt hj) rd rd'

theorem rules {g : ℕ → ℕ} (hg : StrictMono g) : Rules (budget g) where
  done := by rintro S ⟨i,_,_,rfl⟩; exact nonempty g i
  leaf := by
    rintro F S ⟨i,live,ends,rfl⟩
    refine ⟨fun k => cone g (childIndex i k),nested g i,fun _ _ lt _ hx _ hy => ordered hg live ends lt hx hy,?_⟩
    intro k
    obtain ⟨_,next,_,cut⟩ := child hg live k
    exact ⟨_,next,branchEnd g cut,rfl⟩
  branch := by
    rintro h F S ⟨i,live,_,rfl⟩ k
    obtain ⟨le,next,_,cut⟩ := child hg live k
    exact ⟨_,le,_,nested g i k,_,next,branchEnd g cut,rfl⟩

end
end W19LimitConeRules
