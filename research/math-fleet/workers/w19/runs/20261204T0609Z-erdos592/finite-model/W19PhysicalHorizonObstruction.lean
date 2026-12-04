/- SPDX-License-Identifier: Apache-2.0
A horizon indexed by the actual numerical Builder move can outrun every
common table, even for the exhaustion bit of valid height-one root words.
The example is one exposed Builder game with a deterministic terminal.
-/
import W19SimultaneousTables
import W19CutDepthWord
namespace W19PhysicalHorizonObstruction
open W19GamePrediction W19DiagonalTable W19SimultaneousTables W19CutDepthWord
  W19ShapeCodec W19ControlShape W19ObservedQuota W19PlainFinish W19PlainFinish.Script W19MarkedCuts W19CursorTransfer

private theorem flatParse (n : ℕ) : parseMany (parse 0) n [] =
    some (List.replicate n PUnit.unit,[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((parseMany (parse 0) n []).bind (fun x => some (PUnit.unit :: x.1, x.2))) = _
    rw [ih]
    rfl

theorem flatLength (n : ℕ) : ((rootWord 0 [n]).getD []).length = n := by
  let sh : List (Shape 0) := List.replicate n PUnit.unit
  have parse : parseRoot 0 [n] = some (sh,[]) := flatParse n
  have cnt : numLeaves 1 sh=n := by
    change (sh.map (fun _ => 1)).sum=n
    simp [sh]
    exact List.length_replicate
  cases n with
  | zero => rfl
  | succ n =>
    have non : sh ≠ [] := by
      change _ :: _ ≠ []
      exact List.cons_ne_nil _ _
    have len := gapSize 1 sh ⟨non,fun _ _ => trivial⟩
    rw [cnt] at len
    simpa [rootWord,parse,non] using len

private theorem readAbove {A : Type} (p : Script A) (a : ℕ) :
    ∃ s x, Reads p s x ∧ (a :: s.filterMap Event.number).Pairwise (·<·) := by
  induction p generalizing a with
  | done x => exact ⟨[],x,.done _,by simp⟩
  | cut p ih =>
    obtain ⟨s,x,hr,hs⟩ := ih a
    exact ⟨.cut::s,x,.cut hr,hs⟩
  | architect t ih =>
    obtain ⟨s,x,hr,hs⟩ := ih 0 a
    exact ⟨.architect 0::s,x,.architect hr,hs⟩
  | builder t ih =>
    obtain ⟨s,x,hr,hs⟩ := ih (a+1) (a+1)
    refine ⟨.builder (a+1)::s,x,.builder hr,List.pairwise_cons.mpr ⟨?_,hs⟩⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · exact (Nat.lt_succ_self _).trans ((List.pairwise_cons.mp hs).1 j hj)

private theorem filterControl (s : List Event) :
    (s.filter keepControl).filterMap countEvent=s.filterMap countEvent := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | architect n => exact congrArg (List.cons n) ih
    | builder => exact ih
    | cut => exact ih

/-- Each terminal quota used by the counterexample also occurs in a genuine
increasing read of the height-one root, with exactly that many marked cuts. -/
theorem realized (n : ℕ) : ∃ s x, Reads (root 0) s x ∧ (0 :: s.filterMap Event.number).Pairwise (·<·) ∧
    s.filterMap countEvent=[n] ∧ (depthsFrom 0 s).length=n := by
  obtain ⟨es,x,read,sorted⟩ := readAbove (node n (sub 0)) 0
  obtain ⟨sh,_,_,ctrl⟩ := nodeGroups (fun h s => actualMarkedControl 0 h s) n read sorted
  have nil : es.filterMap countEvent=[] := by
    rw [← filterControl es,ctrl,List.filterMap_flatMap]
    have empty : ∀ xs : List (Shape 0), xs.flatMap (fun a => (code 0 a).filterMap countEvent)=[] := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    exact empty sh
  have r : Reads (root 0) (.architect n::es) x := .architect read
  have digits : (.architect n::es).filterMap countEvent=[n] := congrArg (List.cons n) nil
  have word := readWord 0 r sorted
  rw [digits] at word
  have size := flatLength n
  rw [word] at size
  exact ⟨_,_,r,sorted,digits,size⟩

/-- Does a root cut exist at local index i? The physical move m selects
the completely specified height-one root quota m-1. -/
def observed (i m : ℕ) : Bool := decide (i < ((rootWord 0 [m-1]).getD []).length)

def game (m : ℕ) : LabelledGame ℕ := .terminal m

theorem exposedWins (f : ℕ → ℕ) : ((LabelledGame.builder game).score (fun _ => True)).outcome f true :=
  Filter.Eventually.of_forall (fun _ => trivial)

/-- The two chosen physical options g(1) and g(2) require opposite answers
to the same cut-existence question strictly inside both physical horizons. -/
theorem impossible (g : ℕ → ℕ) (hg : StrictMono g) (u : ℕ → Bool) :
    ¬ Predicts game (fun _ => True) observed u g g := by
  intro hw
  have p := hg (show 0<1 by decide)
  have q := hg (show 1<2 by decide)
  let i := g 1 - 1
  have at1 : observed i (g 1)=u i := (hw 1).2 i (by dsimp [i]; omega)
  have at2 : observed i (g 2)=u i := (hw 2).2 i (by dsimp [i]; omega)
  have b1 : observed i (g 1)=false := by simp [observed,flatLength,i]
  have b2 : observed i (g 2)=true := by
    simp only [observed,flatLength,decide_eq_true_eq]
    dsimp [i]
    omega
  exact Bool.noConfusion (b1.symm.trans (at1.trans (at2.symm.trans b2)))

end W19PhysicalHorizonObstruction
