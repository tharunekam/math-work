/- SPDX-License-Identifier: Apache-2.0
Expose the initial quota, index announcements and physical outer arity in an
actual root read or a specified completed stage-table branch. The split/bind
and index decoding lemmas are adapted from @aliuyar1234's accepted Erdős 591
proof, commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19StageLeafPrune
namespace W19ActualRootHeader
open Erdos591Proof W19PlainFinish W19PlainFinish.Script W19CursorTransfer
  W19MarkedCuts W19ControlShape W19PhysicalStages W19StageLeafPrune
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

def header (q : ℕ) (ms : List ℕ) (arity : ℕ) : List Event :=
  .architect q :: ms.map Event.builder ++ [.builder arity]

/-- All index requests precede the physical arity. The remaining trace is a
read of exactly the actual children, yielding the original root tuple. -/
theorem physical (d : ℕ) {s : List Event} {x : Value (d+1)} (read : Reads (root d) s x) :
    ∃ q ms tail, ms.length=q ∧ s=header q ms x.len ++ tail ∧
      Reads (children (fun i => sub d (decide (i ∈ ms))) x.len 1) tail x.letters := by
  cases read with
  | @architect _ q events _ r =>
    obtain ⟨ms,head,body,hm,rr,rfl⟩ := splitRead (indices q) _ r
    obtain ⟨size,rfl⟩ := indicesOfRead _ hm
    cases rr with
    | @builder _ total rest _ cr =>
      obtain ⟨xs,t,z,hr,hz,rfl⟩ := splitRead (children _ total 1) _ cr
      cases hz
      exact ⟨q,ms,t,size,by simp [header],hr⟩

theorem cutFree (q arity : ℕ) (ms : List ℕ) : Event.cut ∉ header q ms arity := by
  simp [header]

/-- Native accepted stage events, in the same order as the physical root read. -/
theorem native (d : ℕ) {s : List OEvent} {x : Value (d+1)}
    (read : HeightTwoGame.Reads (script (root d)) s x) :
    ∃ (q : ℕ) (ms : List ℕ) (tail : List OEvent), ms.length=q ∧
      s = .architect q :: ms.map HeightTwoGame.Event.builder ++ .builder x.len :: tail := by
  obtain ⟨q,ms,t,size,h,_⟩ := physical d (reads _ read)
  have mapped := congrArg (List.map legacy) h
  rw [(inverseEvents [] s).2] at mapped
  refine ⟨q,ms,t.map legacy,size,?_⟩
  simpa [header,legacy,List.map_map,Function.comp_def] using mapped

/-- The header occurs on the exact specified terminal stage branch. -/
theorem slot (d : ℕ) (g : ℕ → ℕ) (i : ℕ) (x : Value (d+1))
    (done : (HeightTwoGame.stageTable g (script (root d)) i).slot i = .inl x) :
    ∃ (q : ℕ) (ms : List ℕ) (tail : List OEvent), ms.length=q ∧
      HeightTwoGame.branchTrace g (script (root d)) i =
        .architect q :: ms.map HeightTwoGame.Event.builder ++ .builder x.len :: tail :=
  native d (HeightTwoGame.finalStageReads g _ i x done).1
end W19ActualRootHeader
