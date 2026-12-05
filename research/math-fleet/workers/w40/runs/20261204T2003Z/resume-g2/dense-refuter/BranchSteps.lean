import RankedPool

namespace W40BranchSteps
open W40MaskSolver W40DenseTree

def Dead (rs : Rows) (s : State) : Prop :=
  ∀ v : Nat → Bool, Sound v rs → Good v s.excluded → False

theorem dead {rs : Rows} {s : State} (proof : drain rs 2081 s = none) : Dead rs s := by
  intro v ok hg
  have h := drain_good rs ok 2081 s hg
  simp only [proof,Result] at h

theorem fork {rs : Rows} {s : State} (i : Nat) (t : State) (proof : drain rs 2081 s = some t)
    (yes : Dead rs (splitState t (flip i))) (no : Dead rs (splitState t i)) : Dead rs s := by
  intro v ok hg
  have h := drain_good rs ok 2081 s hg
  have gt : Good v t.excluded := by simpa only [proof,Result] using h
  by_cases p : truth v i
  · exact yes v ok (insert gt (fun neg => (opposite v _).mp neg p))
  · exact no v ok (insert gt p)

theorem start {v : Nat → Bool} {rs : Rows} {s : Nat} {t : State} (sound : Sound v rs)
    (initial : Good v s) (proof : query none rs ⟨s,[]⟩ = some t) (done : Dead rs t) : False := by
  have h := query_good none rs sound ⟨s,[]⟩ initial
  apply done v sound
  simpa only [proof,Result] using h

end W40BranchSteps
#print axioms W40BranchSteps.fork
