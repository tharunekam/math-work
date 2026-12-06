import Init

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Erdos132.NineCardReplacement

structure Model where
  frequency : List Nat
  degrees : List (List Nat)
  deriving DecidableEq

def vertices := List.range 9
def colours := List.range 4

def pairs : List (Nat × Nat) := vertices.flatMap fun x =>
  ((vertices.filter (fun y => decide (x<y))).map (fun y => (x,y)))

def readWord (word : List Nat) : Model :=
  let edges := pairs.zip word
  ⟨colours.map word.count, vertices.map (fun x => colours.map (fun c =>
    (edges.filter (fun e => (e.1.1==x || e.1.2==x) && e.2==c)).length))⟩

def word0 : List Nat := [0,0,1,2,0,2,3,1,0,0,1,2,3,1,2,2,0,1,1,2,3,3,3,2,2,1,3,2,1,2,1,2,2,2,2,2]
def model0 : Model := ⟨[6,9,15,6],[[3,2,2,1],[3,2,2,1],[3,2,2,1],[1,2,3,2],[1,2,3,2],[1,2,3,2],[0,2,5,1],[0,2,5,1],[0,2,5,1]]⟩
theorem read0 : readWord word0=model0 := by decide

def word1 : List Nat := [0,0,1,2,3,2,1,3,0,2,1,1,3,3,2,3,3,2,1,2,1,1,0,0,2,3,2,3,0,0,0,3,1,1,2,0]
def model1 : Model := ⟨[9,9,9,9],[[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2]]⟩
theorem read1 : readWord word1=model1 := by decide

def word2 : List Nat := [0,1,0,0,2,2,2,2,3,2,2,2,2,1,1,2,2,3,3,2,2,0,2,1,2,0,1,2,0,2,3,3,2,2,3,1]
def model2 : Model := ⟨[6,6,18,6],[[3,1,4,0],[1,2,4,1],[0,1,4,3],[3,1,4,0],[3,1,4,0],[0,1,4,3],[0,1,4,3],[1,2,4,1],[1,2,4,1]]⟩
theorem read2 : readWord word2=model2 := by decide

def word3 : List Nat := [0,1,2,1,3,2,3,0,2,1,1,2,3,3,0,0,3,2,3,0,3,3,3,2,0,3,0,0,2,3,0,3,3,3,3,3]
def model3 : Model := ⟨[9,4,7,16],[[2,2,2,2],[2,2,2,2],[2,1,2,3],[2,1,2,3],[2,2,1,3],[2,0,2,4],[2,0,2,4],[2,0,1,5],[2,0,0,6]]⟩
theorem read3 : readWord word3=model3 := by decide

def words := [word0,word1,word2,word3]
def models := [model0,model1,model2,model3]

theorem read_all : words.map readWord=models := by
  simp only [words,models,List.map_cons,List.map_nil,read0,read1,read2,read3]

def maxSpokes : Nat → Nat
  | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2
  | 10 => 6 | 11 => 5 | 12 => 4 | 13 => 3 | 14 => 4 | _ => 0

def atMost (m : Model) (row : List Nat) (c : Nat) : Bool :=
  let f := m.frequency[c]?.getD 0
  let s := row[c]?.getD 0
  decide (s ≤ maxSpokes (f-s))

def upper (m : Model) (a b : List Nat) (c : Nat) : Nat :=
  let f := m.frequency[c]?.getD 0
  f + maxSpokes (f-a[c]?.getD 0) + maxSpokes (f-b[c]?.getD 0) + 1

def regular (m : Model) := m.degrees.all (fun r => r.all (fun x=>x==2))

def survives (m : Model) (a b : List Nat) := colours.all (fun c=>decide (12≤upper m a b c))

def survivors (m : Model) := (m.degrees.flatMap fun a => m.degrees.map fun b=>survives m a b).count true

theorem incident_checks :
    models.all (fun m => m.degrees.all (fun r => colours.all (atMost m r)))=true := by decide

theorem all_cases : models.all (fun m => m.degrees.all (fun a =>
    m.degrees.all (fun b => !survives m a b || regular m)))=true := by decide

theorem exact_counts : models.map survivors=[0,81,0,0] := by decide

theorem replacement (m : Model) (member : m∈models) (a b : List Nat) (ha : a∈m.degrees)
    (hb : b∈m.degrees) (popular : ∀ c∈colours, 12≤upper m a b c) : regular m=true := by
  have all := List.all_eq_true.mp all_cases m member
  have cond := List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb
  have pass : survives m a b=true := List.all_eq_true.mpr (fun c hc=>decide_eq_true (popular c hc))
  simpa [pass] using cond

end Erdos132.NineCardReplacement

#print axioms Erdos132.NineCardReplacement.read_all
#print axioms Erdos132.NineCardReplacement.incident_checks
#print axioms Erdos132.NineCardReplacement.all_cases
#print axioms Erdos132.NineCardReplacement.exact_counts
#print axioms Erdos132.NineCardReplacement.replacement
