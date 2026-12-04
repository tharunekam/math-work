/-
SPDX-License-Identifier: Apache-2.0
Realize a prescribed alternating trace for two independent causal programs.
Every filler and both complete terminal tails are retained.
-/
import W19EmissionBlocks
namespace W19PairEmission
open W19FreedomProgram W19EmissionBlocks
variable {R S : Type}

def pref : {k : ℕ} → Program R k → List ℕ
  | _, .done xs _ => xs
  | _, .ask xs _ _ => xs

def nextAt {k : ℕ} : Program R (k+1) → ℕ → Program R k
  | .ask _ _ next, b => next b

def pick {k : ℕ} : Program R (k+1) → (b : ℕ) → {x : ℕ // b < x}
  | .ask _ fresh _, b => fresh b

def block {k : ℕ} (p : Program R (k+1)) (b : ℕ) :=
  ((pick p b).1,true)::plain (pref (nextAt p b))
def startBlock {k : ℕ} (p : Program R (k+1)) := plain (pref p) ++ block p 0

def TailRun {k : ℕ} (p : Program R k) (ts : List Token) (v : R) :=
  p.Runs (plain (pref p) ++ ts) v

theorem finish (p : Program R 0) : ∃ v, TailRun p [] v := by
  cases p with
  | done xs v => exact ⟨v, by simpa [TailRun,pref] using Program.Runs.done xs v⟩

theorem carry {k : ℕ} (p : Program R (k+1)) (b : ℕ) {ts : List Token} {v : R}
    (h : TailRun (nextAt p b) ts v) : TailRun p (block p b ++ ts) v := by
  cases p with
  | ask xs fresh next =>
    simp only [TailRun,nextAt] at h
    simpa [TailRun,block,pick,pref,List.append_assoc,nextAt] using Program.Runs.ask (pref := xs) (fresh := fresh) b h

theorem begin_run {k : ℕ} (p : Program R (k+1)) {ts : List Token} {v : R}
    (h : TailRun (nextAt p 0) ts v) : p.Runs (startBlock p ++ ts) v := by
  simpa [startBlock,List.append_assoc,TailRun] using carry p 0 h

private theorem chunk_gt {k : ℕ} (p : Program R (k+1)) (s f) :
    ∀ x ∈ labels s (block p f), f < x :=
  fresh_chunk _ _ _ (pick p f).2 _

private theorem end_gt {k : ℕ} (p : Program R (k+1)) (s f) : f ≤ lastAt s (block p f) := by
  have h := start_le_end (s+1+(pick p f).1) (plain (pref (nextAt p f)))
  have hf := (pick p f).2
  change f ≤ lastAt (s+1+(pick p f).1) (plain (pref (nextAt p f)))
  omega

private theorem ctrl {k : ℕ} (p : Program R (k+1)) (side : Bool) (b : ℕ) :
    Controlled (side,block p b) := ⟨_,_,rfl⟩

theorem alternate (n : ℕ) (p : Program R (n+1)) (q : Program S n) (a b f : ℕ) :
    ∃ gs v w, TailRun p (proj false gs) v ∧ TailRun q (proj true gs) w ∧
      Chron a b f gs ∧ gs.map Prod.fst = shape n ∧ ∀ g ∈ gs, Controlled g := by
  induction n generalizing a b f with
  | zero =>
    obtain ⟨v,hv⟩ := finish (nextAt p f)
    obtain ⟨w,hw⟩ := finish q
    refine ⟨[(false,block p f)],v,w,?_,?_,?_,rfl,?_⟩
    · simpa [proj] using carry p f hv
    · simpa [proj] using hw
    · apply prependA (chunk_gt p a f) (end_gt p a f)
      exact ⟨List.Pairwise.nil, by simp [keys]⟩
    · simpa using ctrl p false f
  | succ n ih =>
    let u := block p f
    let a' := lastAt a u
    let z := block q a'
    let b' := lastAt b z
    obtain ⟨gs,v,w,hv,hw,hc,hs,hg⟩ := ih (nextAt p f) (nextAt q a') a' b' b'
    refine ⟨(false,u)::(true,z)::gs,v,w,?_,?_,?_,?_,?_⟩
    · simpa [proj,u] using carry p f hv
    · simpa [proj,z] using carry q a' hw
    · exact prependA (chunk_gt _ _ _) (end_gt _ _ _) (prependB (chunk_gt _ _ _) (end_gt _ _ _) hc)
    · simp [shape,hs]
    · intro g h
      rcases List.mem_cons.mp h with rfl | ht
      · exact ctrl _ _ _
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ctrl _ _ _
      exact hg g ht

/-- A complete physical realization; the first block of each owner contains a
dummy mark and all intervening fillers. Every subsequent block begins at its
unique controlled leaf. The second seed may be chosen from any cofinal family. -/
theorem realize (n a : ℕ) (p : Program R (n+2))
    (P : ℕ → Program S (n+1) → Prop) (cof : ∀ t, ∃ b > t, ∃ q, P b q) :
    ∃ b q u z gs v w, P b q ∧ a < b ∧ Initial (false,u) ∧ Initial (true,z) ∧
      p.Runs (proj false ((false,u)::(true,z)::gs)) v ∧
      q.Runs (proj true ((false,u)::(true,z)::gs)) w ∧
      Chron a b a ((false,u)::(true,z)::gs) ∧
      gs.map Prod.fst = shape n ∧ ∀ g ∈ gs, Controlled g := by
  let u := startBlock p
  let a' := lastAt a u
  obtain ⟨b,hb,q,hq⟩ := cof a'
  let z := startBlock q
  let b' := lastAt b z
  obtain ⟨gs,v,w,hv,hw,hc,hs,hg⟩ := alternate n (nextAt p 0) (nextAt q 0) a' b' b'
  have ha : a ≤ a' := start_le_end _ _
  have hb' : b ≤ b' := start_le_end _ _
  refine ⟨b,q,u,z,gs,v,w,hq,lt_of_le_of_lt ha hb,?_,?_,?_,?_,?_,hs,hg⟩
  · exact ⟨pref p,(pick p 0).1,pref (nextAt p 0),by simp [u,startBlock,block,List.append_assoc]⟩
  · exact ⟨pref q,(pick q 0).1,pref (nextAt q 0),by simp [z,startBlock,block,List.append_assoc]⟩
  · simpa [proj,u] using begin_run p hv
  · simpa [proj,z] using begin_run q hw
  exact prependA (fun x hx => (labels_bounds _ _ x hx).1) ha
    (prependB (fun x hx => lt_trans hb (labels_bounds _ _ x hx).1) (Nat.le_trans (Nat.le_of_lt hb) hb') hc)

end W19PairEmission
