/- SPDX-License-Identifier: Apache-2.0
For arbitrary finite height the native numerical root trace decodes to the
full physical preorder. At a cut the reader resets, so the next unequal
Builder values decide the actual nested-word order. The decoding algorithm,
bind splitting and readIndexLabels use @aliuyar1234's accepted Erdős 591
source, commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19ActualRootHeader
import W19OrderedTranscript
namespace W19PostCutTranscript
open Erdos591Proof W19PlainFinish W19PlainFinish.Script W19CursorTransfer
  W19MarkedCuts W19ControlShape W19PhysicalStages W19StageLeafPrune W19PhysicalTrace
  W19OutsideOrdinal
open HeightTwoGame (readWordLabels readIndexLabels)
private theorem splitRead {A B : Type} (p : Script A) (k : A → Script B)
    {s : List Event} {y : B} (h : Reads (p.bind k) s y) :
    ∃ x u v, Reads p u x ∧ Reads (k x) v y ∧ s = u ++ v := by
  induction p generalizing s with
  | done x => exact ⟨x,[],s,.done x,h,rfl⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.architect hu,hv,rfl⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.builder hu,hv,rfl⟩
  | cut p ih =>
    cases h with
    | cut h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih h
      exact ⟨x,_,v,.cut hu,hv,rfl⟩

private theorem indicesOfRead (n : ℕ) {s : List Event} {m : List ℕ}
    (h : Reads (indices n) s m) : m.length = n ∧ s = m.map Event.builder := by
  induction n generalizing s m with
  | zero => cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases h with
    | builder h =>
      obtain ⟨m,u,v,hu,hv,rfl⟩ := splitRead (indices n) _ h
      cases hv
      obtain ⟨hk,rfl⟩ := ih hu
      simp [hk]

private def Labels {d : ℕ} (p : Script (Value d)) : Prop :=
  ∀ {s x}, Reads p s x → ∀ z : List OEvent,
    readWordLabels false 0 (s.map legacy ++ z) = transcript d x ++ readWordLabels false 0 z

private theorem childrenLabels {d : ℕ} (c : ℕ → Script (Value d)) (decodeChild : ∀ j, Labels (c j))
    (n i : ℕ) {s : List Event} {x : W19CursorTransfer.Tuple (Value d) n}
    (r : Reads (children c n i) s x) (z : List OEvent) :
    readWordLabels false 0 (s.map legacy ++ z) =
      tupleTokens (transcript d) n x ++ readWordLabels false 0 z := by
  induction n generalizing i s z with
  | zero => cases r; rfl
  | succ n ih =>
    obtain ⟨v,u,w,hu,hw,rfl⟩ := splitRead _ _ r
    obtain ⟨tail,t,fin,ht,hf,rfl⟩ := splitRead (children _ n (i+1)) _ hw
    cases hf
    simp only [List.append_nil,List.map_append,List.append_assoc,tupleTokens]
    rw [decodeChild i hu,ih (i+1) ht]
    rfl

private theorem nodeLabels (d q : ℕ) (child : Bool → Script (Value d))
    (decodeChild : ∀ b, Labels (child b)) {s : List Event} {x : W19CursorTransfer.Word (Value d)}
    (r : Reads (node q child) s x) (z : List OEvent) :
    readWordLabels false q (s.map legacy ++ z) =
      transcript (d+1) x ++ readWordLabels false 0 z := by
  obtain ⟨ms,head,body,hm,rr,rfl⟩ := splitRead (indices q) _ r
  obtain ⟨rfl,rfl⟩ := indicesOfRead _ hm
  cases rr with
  | @builder _ total rest _ cr =>
    obtain ⟨xs,t,fin,hr,hz,rfl⟩ := splitRead (children _ total 1) _ cr
    cases hz
    have parsed := childrenLabels (fun i => child (decide (i ∈ ms))) (fun i => decodeChild _) total 1 hr z
    simpa only [List.append_nil,List.map_append,List.map_cons,List.map_map,List.append_assoc,
      Function.comp_def,legacy,List.cons_append,readIndexLabels,readWordLabels,transcript] using
      congrArg (List.cons total) parsed

theorem subLabels (d : ℕ) (b : Bool) {s : List Event} {x : Value d}
    (r : Reads (sub d b) s x) (z : List OEvent) :
    readWordLabels false 0 (s.map legacy ++ z) = transcript d x ++ readWordLabels false 0 z := by
  induction d generalizing b s z with
  | zero =>
    cases b with
    | false => cases r with | builder h => cases h; rfl
    | true => cases r with | builder h => cases h with | cut h => cases h; rfl
  | succ d ih =>
    have decodeChild (b : Bool) : Labels (sub d b) := fun {_ _} r z => ih b r z
    cases b with
    | false => exact nodeLabels d 0 (sub d) decodeChild r z
    | true => cases r with
      | @architect _ q s _ r => exact nodeLabels d (q+1) (sub d) decodeChild r z

theorem rootLabels (d : ℕ) {s : List Event} {x : Value (d+1)} (r : Reads (root d) s x)
    (z : List OEvent) :
    readWordLabels true 0 (s.map legacy ++ z) = transcript (d+1) x ++ readWordLabels false 0 z := by
  cases r with
  | @architect _ q s _ r => exact nodeLabels d q (sub d) (fun b {_ _} r z => subLabels d b r z) r z

theorem nativeLabels (d : ℕ) {s : List OEvent} {x : Value (d+1)}
    (r : HeightTwoGame.Reads (script (root d)) s x) :
    readWordLabels true 0 s = transcript (d+1) x := by
  have h := rootLabels d (reads _ r) []
  simpa only [(inverseEvents [] s).2,List.append_nil,readWordLabels] using h

theorem orderAfterCut (d : ℕ) {x y : Value (d+1)} {p s t : List OEvent} {a b : ℕ}
    (hab : a < b)
    (hx : HeightTwoGame.Reads (script (root d)) (p ++ .cut :: .builder a :: s) x)
    (hy : HeightTwoGame.Reads (script (root d)) (p ++ .cut :: .builder b :: t) y) :
    valueEquiv (d+1) x < valueEquiv (d+1) y := by
  have mono : StrictMono (W19OrderedTranscript.code (d+1)) := by
    intro v w lt
    change List.Lex (·<·) _ _
    simpa only [List.append_nil] using W19OrderedTranscript.ordered (d+1) v w lt [] []
  apply mono.lt_iff_lt.mp
  change List.Lex (·<·) _ _
  rw [← W19OrderedTranscript.agrees,← W19OrderedTranscript.agrees,
    ← nativeLabels d hx,← nativeLabels d hy,
    HeightTwoGame.decodeAcrossCut p (.builder a :: s),HeightTwoGame.decodeAcrossCut p (.builder b :: t)]
  exact List.Lex.append_left _ (List.Lex.rel hab) _
theorem physicalOrderAfterCut (d : ℕ) {x y : Value (d+1)} {p s t : List Event} {a b : ℕ}
    (hab : a < b) (hx : Reads (root d) (p ++ .cut :: .builder a :: s) x)
    (hy : Reads (root d) (p ++ .cut :: .builder b :: t) y) :
    valueEquiv (d+1) x < valueEquiv (d+1) y := by
  apply orderAfterCut d (p:=p.map legacy) (s:=s.map legacy) (t:=t.map legacy) hab
  · simpa [legacy] using nativeRead hx
  · simpa [legacy] using nativeRead hy
end W19PostCutTranscript
