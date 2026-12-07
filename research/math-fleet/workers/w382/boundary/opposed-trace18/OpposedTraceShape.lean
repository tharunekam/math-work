import OpposedFourteen

namespace Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def sharedSteps : List Nat := [4,5,7,11,12,14,18,19,20,21,22,23,24,25,26,27,28]
def candidateA : List Nat := [4,5,6,7,11,12,14,18,19,20,21,22,23,24,25,26,27,28]
def candidateB : List Nat := [4,5,7,11,12,14,15,18,19,20,21,22,23,24,25,26,27,28]
def shapeClauses : List (List Nat) := (sharedSteps.map fun d => [d]) ++ [[6,15]]

private def shapeBoards : List Sample := [
  ⟨1037990836568793236066642103,[5]⟩,
  ⟨898369097785535680315459303,[12]⟩,
  ⟨1055298868892630324751743159,[19]⟩,
  ⟨1037990836604026807030766135,[20]⟩,
  ⟨573310772451936597246910903,[22]⟩,
  ⟨1146612644380029238596712631,[23]⟩,
  ⟨1147488597582887149472198094,[24]⟩,
  ⟨1146574865448166281435003063,[25]⟩,
  ⟨1037793917615096622908096925,[6,15]⟩,
  ⟨1000111075098567531428952247,[11,16]⟩,
  ⟨885924659107591675207342647,[4,17]⟩,
  ⟨1142101678075293747255038317,[8,21]⟩,
  ⟨1146621429668933291171441755,[3,26]⟩,
  ⟨1146621544903707452263116007,[14,26]⟩,
  ⟨1146621544903707177360939575,[17,26]⟩,
  ⟨1148609567893497645766838503,[10,27]⟩,
  ⟨840310159701499260038656237,[15,28]⟩,
  ⟨1053285007123359755252745143,[27,28]⟩,
  ⟨1143235712776443064421845911,[7,29]⟩,
  ⟨1055298868888176358797842999,[14,29]⟩,
  ⟨1142101678005243045536118967,[4,7,9]⟩,
  ⟨1146619949307740791073558893,[3,10,14]⟩,
  ⟨1146602905054450796555983963,[2,7,17]⟩,
  ⟨1142940673539381834610175259,[8,10,18]⟩,
  ⟨1146621535681480216921198135,[4,15,18]⟩,
  ⟨1055303062045603847851365223,[1,17,18]⟩,
  ⟨1059510925075268037772425399,[1,9,21]⟩,
  ⟨1061496605959513521707591911,[2,13,21]⟩,
  ⟨1061546445610215437607162039,[2,3,27]⟩,
  ⟨1065583951620503648995017655,[13,18,27]⟩,
  ⟨1101111999154789486790031543,[9,11,28]⟩,
  ⟨1064375234376582937786562743,[6,18,28]⟩,
  ⟨1147488570738442580044929591,[4,8,29]⟩,
  ⟨1149698963923286498128025783,[11,13,29]⟩,
  ⟨1067805617357068825578474299,[1,6,10,18]⟩,
  ⟨1126230414625304156181114219,[1,13,17,27]⟩,
  ⟨895402730127896652275062503,[9,10,13,28]⟩,
  ⟨1026898301186200043657042999,[3,4,18,28]⟩,
  ⟨1149704702613002884539130087,[1,4,6,14,18]⟩,
  ⟨1143197271388751730794682551,[7,9,13,14,18]⟩,
  ⟨281031573304116666276491629,[4,6,7,8,28]⟩,
  ⟨1065562339821489933127631591,[1,3,6,16,28]⟩]

private def dropClause (clause menu : List Nat) : List Nat :=
  menu.filter (fun d => !clause.contains d)

private theorem sampleFacts : shapeBoards.all checked = true := by decide +kernel

private theorem blocked : shapeClauses.all (fun c =>
    decide (possible 18 ((shapeBoards.map Sample.steps).map (dropClause c)) = false)) = true := by
  decide +kernel

/-- Any universal detector with at most eighteen distinct steps contains the
seventeen shared steps, together with at least one of 6 and 15. -/
theorem necessary_shape {D : List Nat} (small : D.eraseDups.length ≤ 18)
    (covers : ∀ w, Opposed w → ∃ a d, Window w a d ∧ d ∈ D) :
    (∀ d ∈ sharedSteps, d ∈ D) ∧ (6 ∈ D ∨ 15 ∈ D) := by
  have required : Meets D shapeClauses := by
    intro c member
    by_contra excluded
    have failed : possible 18 ((shapeBoards.map Sample.steps).map (dropClause c)) = false :=
      of_decide_eq_true (List.all_eq_true.mp blocked c member)
    have reaches := possible_of_meets (D := D.eraseDups)
      (menus := (shapeBoards.map Sample.steps).map (dropClause c)) 18 small (by
        intro m h
        obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp h
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ho
        have valid := facts (List.all_eq_true.mp sampleFacts s hs)
        obtain ⟨a,d,on,paid⟩ := covers s.word valid.1
        have absent : d ∉ c := fun present => excluded ⟨d,present,paid⟩
        refine ⟨d,List.mem_filter.mpr ⟨valid.2 a d on,?_⟩,List.mem_eraseDups.mpr paid⟩
        simpa using absent)
    exact Bool.noConfusion (failed.symm.trans reaches)
  constructor
  · intro d hd
    have one : [d] ∈ shapeClauses := List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨d,hd,rfl⟩))
    obtain ⟨x,hx,hD⟩ := required [d] one
    have eq : x = d := by simpa using hx
    exact eq ▸ hD
  · have two : [6,15] ∈ shapeClauses := by simp [shapeClauses]
    obtain ⟨x,hx,hD⟩ := required [6,15] two
    have eq : x = 6 ∨ x = 15 := by simpa using hx
    rcases eq with a | b
    · exact Or.inl (a ▸ hD)
    · exact Or.inr (b ▸ hD)

/-- The inclusion-minimal physical difference menus of the complete native trace. -/
def traceMenus : List (List Nat) := [
  [5],
  [12],
  [19],
  [20],
  [22],
  [23],
  [24],
  [25],
  [7,11],
  [6,15],
  [11,16],
  [4,17],
  [6,21],
  [7,21],
  [8,21],
  [15,21],
  [17,21],
  [3,26],
  [6,26],
  [13,26],
  [14,26],
  [17,26],
  [18,26],
  [21,26],
  [10,27],
  [15,28],
  [21,28],
  [26,28],
  [27,28],
  [7,29],
  [14,29],
  [28,29],
  [4,7,9],
  [3,10,14],
  [3,7,15],
  [4,8,15],
  [2,7,17],
  [8,10,18],
  [4,15,18],
  [10,15,18],
  [1,17,18],
  [14,17,18],
  [1,9,21],
  [10,11,21],
  [2,13,21],
  [10,13,21],
  [2,9,26],
  [10,15,26],
  [2,3,27],
  [15,16,27],
  [13,18,27],
  [15,18,27],
  [9,11,28],
  [10,11,28],
  [9,17,28],
  [6,18,28],
  [4,8,29],
  [11,13,29],
  [4,21,29],
  [11,26,29],
  [15,26,29],
  [26,27,29],
  [9,10,11,13],
  [3,7,8,17],
  [7,9,15,17],
  [1,6,10,18],
  [3,4,11,18],
  [2,7,15,18],
  [6,10,17,18],
  [2,4,11,21],
  [3,4,13,21],
  [13,14,16,21],
  [3,9,14,27],
  [1,13,17,27],
  [2,11,21,27],
  [3,11,21,27],
  [1,16,21,27],
  [4,9,26,27],
  [9,10,13,28],
  [6,7,17,28],
  [3,4,18,28],
  [8,11,18,28],
  [9,14,18,28],
  [13,16,18,28],
  [16,21,27,29],
  [2,3,7,9,10],
  [4,6,8,10,16],
  [1,4,6,14,18],
  [7,9,13,14,18],
  [10,14,16,18,21],
  [4,7,15,16,26],
  [4,9,13,14,27],
  [4,6,7,8,28],
  [3,4,10,13,28],
  [4,6,11,14,28],
  [1,3,6,16,28],
  [3,8,10,17,28],
  [6,8,13,17,28],
  [8,11,13,17,28],
  [2,8,9,18,28],
  [1,6,9,16,27,29]]

private def hits (D m : List Nat) : Bool := m.any (fun d => D.contains d)

private theorem candidatesHit : traceMenus.all (fun m => hits candidateA m && hits candidateB m) = true := by
  decide +kernel

/-- A physical board instantiates a menu if it contains a four-term progression
at each difference in that menu. -/
def Instantiates (w : Nat) (m : List Nat) : Prop :=
  ∀ d ∈ m, ∃ a, Window w a d

private theorem detect_of_hits {w : Nat} {D m : List Nat} (p : hits D m = true)
    (hm : Instantiates w m) : ∃ a d, Window w a d ∧ d ∈ D := by
  obtain ⟨d,inside,paid⟩ := List.any_eq_true.mp p
  obtain ⟨a,on⟩ := hm d inside
  exact ⟨a,d,on,List.contains_iff_mem.mp paid⟩

/-- Both candidates detect every board instantiating one of the 101 menus.
The complete native physical trace checks the remaining coverage premise. -/
theorem candidates_detect {w : Nat} (listed : ∃ m ∈ traceMenus, Instantiates w m) :
    (∃ a d, Window w a d ∧ d ∈ candidateA) ∧
    (∃ a d, Window w a d ∧ d ∈ candidateB) := by
  obtain ⟨m,member,hm⟩ := listed
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp candidatesHit m member)
  exact ⟨detect_of_hits both.1 hm,detect_of_hits both.2 hm⟩

#print axioms necessary_shape
#print axioms candidates_detect

end Erdos142Interval90.OpposedDifferences
