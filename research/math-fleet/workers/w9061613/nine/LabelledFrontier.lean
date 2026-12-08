import RowScan

namespace PentominoOrdinaryFrontier
open PentominoRowScan (successors)

/-- Fifteen exact prefix columns followed by six periodic supersets. -/
def stage (k : Nat) := if k<15 then k else 15+k%6
def phase (p k : Nat) := 21*p+stage k

def nextStage (j : Nat) :=
  if j<14 then j+1 else if j=14 then 18 else 15+(j-15+1)%6

def nextPhase (i : Nat) := 21*(i/21)+nextStage (i%21)

theorem stage_lt (k : Nat) : stage k < 21 := by
  unfold stage
  split <;> omega

theorem phase_lt {p : Nat} (hp : p<4) (k : Nat) : phase p k<84 := by
  have h := stage_lt k
  unfold phase
  omega

theorem step_stage (k : Nat) : nextStage (stage k) = stage (k+1) := by
  by_cases early : k<14
  · have prefix : k<15 := by omega
    have next : k+1<15 := by omega
    simp [stage,nextStage,early,prefix,next]
  · by_cases boundary : k=14
    · subst k
      decide
    · have late : ¬k<15 := by omega
      have later : ¬k+1<15 := by omega
      have high : ¬15+k%6<14 := by omega
      have different : 15+k%6≠14 := by omega
      simp [stage,nextStage,late,later,high,different] <;> omega

theorem step_phase (p k : Nat) : nextPhase (phase p k)=phase p (k+1) := by
  have bound := stage_lt k
  have divEq : (21*p+stage k)/21=p := by omega
  have modEq : (21*p+stage k)%21=stage k := by omega
  simp only [nextPhase,phase,divEq,modEq,step_stage]

/-- The four actual patterns, in the order of the independently verified
15-square corner classifier. All hole masks cease after the fourth column. -/
def holes (i : Nat) : Nat :=
  match i/21,i%21 with
  | 0,0 => 5
  | 1,0 | 1,2 => 1
  | 2,0 | 3,2 => 8
  | 2,3 => 4
  | 3,3 => 1
  | _,_ => 0

abbrev Entry := Nat × Nat
abbrev Buckets := Nat → List Entry

def seek (state : Nat) : List Entry → Nat
  | [] => 0
  | (k,labels)::rest => if state=k then labels else seek state rest

def labels (buckets : Buckets) (modulus state : Nat) :=
  seek state (buckets (state%modulus))

theorem seek_witness (xs : List Entry) (key p : Nat) (found : (seek key xs).testBit p=true) :
    ∃ v, (key,v)∈xs ∧ v.testBit p=true := by
  induction xs with
  | nil => simp [seek] at found
  | cons e rest ih =>
    obtain ⟨k,v⟩ := e
    by_cases h : key=k
    · subst k
      refine ⟨v,List.mem_cons_self,?_⟩
      simpa [seek] using found
    · have q : (seek key rest).testBit p=true := by simpa [seek,h] using found
      obtain ⟨b,mem,bit⟩ := ih q
      exact ⟨b,List.mem_cons_of_mem _ mem,bit⟩

def validEntry (d modulus : Nat) (buckets : Buckets) (entry : Entry) : Bool :=
  (List.range 84).all fun i =>
    !entry.2.testBit i ||
      (successors d entry.1 (holes i)).all fun out =>
        (labels buckets modulus out).testBit (nextPhase i)

/-- A post-fixed finite dictionary contains every physically reachable
successor. Hash collisions only affect lookup time: a found entry carries
its exact natural-number state, and no dictionary completeness axiom occurs. -/
theorem closed_step {d modulus i state out : Nat} (buckets : Buckets)
    (positive : 0<modulus) (hi : i<84)
    (cert : ∀ b<modulus, (buckets b).all (validEntry d modulus buckets)=true)
    (present : (labels buckets modulus state).testBit i=true)
    (legal : out∈successors d state (holes i)) :
    (labels buckets modulus out).testBit (nextPhase i)=true := by
  obtain ⟨v,mem,bit⟩ := seek_witness (buckets (state%modulus)) state i present
  have entry := List.all_eq_true.mp (cert (state%modulus) (Nat.mod_lt _ positive)) (state,v) mem
  have every := List.all_eq_true.mp entry i (List.mem_range.mpr hi)
  have step : (successors d state (holes i)).all
      (fun y => (labels buckets modulus y).testBit (nextPhase i))=true := by
    simpa [bit] using every
  exact List.all_eq_true.mp step out legal

end PentominoOrdinaryFrontier

#print axioms PentominoOrdinaryFrontier.step_phase
#print axioms PentominoOrdinaryFrontier.closed_step
