/- SPDX-License-Identifier: Apache-2.0
Fill as many marked children jointly as the two current quotas permit
at every newly opened node. A finite per-view statistic then exactly
recognizes whether the next two cut paths can continue in a common
already allocated child. The result returns the next genuine typed
stack, rather than only a comparison of two terminal profiles.
-/
import W19DiagonalOpening
namespace W19BalancedFrontier
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19PredictedHeader
  W19CausalCursor W19NestedFirstCut W19LateCursorStack

def overlap : ℕ → ℕ → List HeaderReader
  | 0,m => List.replicate m .second
  | n+1,0 => List.replicate (n+1) .first
  | n+1,m+1 => .both :: overlap n m

theorem counts (n m : ℕ) : headerCount false (overlap n m)=n ∧ headerCount true (overlap n m)=m := by
  induction n generalizing m with
  | zero => simp [overlap,headerCount,HeaderReader.reads]
  | succ n ih =>
    cases m with
    | zero => simp [overlap,headerCount,HeaderReader.reads]
    | succ m =>
      obtain ⟨hl,hr⟩ := ih m
      simpa [overlap,headerCount,HeaderReader.reads] using And.intro (congrArg Nat.succ hl) (congrArg Nat.succ hr)

def Balanced (fs : List (List HeaderReader)) : Prop := ∀ w∈fs, ∃ n m,w=overlap n m

def sideDepth (d : ℕ) (b : Bool) : List (List HeaderReader) → Option ℕ
  | [] => none
  | w::fs => if w.any (fun r => r.reads b) then some d else sideDepth (d+1) b fs

private theorem bound (d : ℕ) (b : Bool) (fs : List (List HeaderReader)) {j : ℕ}
    (h : sideDepth d b fs=some j) : d≤j := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w fs ih =>
    simp only [sideDepth] at h
    split at h
    · cases h; exact le_rfl
    · exact (Nat.le_succ d).trans (ih _ h)

private theorem balanceTail (w : List HeaderReader) {fs} (h : Balanced (w::fs)) : Balanced fs :=
  fun l hl => h l (List.mem_cons_of_mem _ hl)

private theorem balanceCons (n m : ℕ) {fs} (h : Balanced fs) : Balanced (overlap n m::fs) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hm
  · exact ⟨n,m,rfl⟩
  · exact h _ hm

private theorem only_second (d m : ℕ) (fs : List (List HeaderReader)) (j : ℕ)
    (hl : sideDepth d false (List.replicate (m+1) .second::fs)=some j)
    (hr : sideDepth d true (List.replicate (m+1) .second::fs)=some j) : False := by
  have a : sideDepth (d+1) false fs=some j := by simpa [sideDepth,HeaderReader.reads] using hl
  have b : d=j := by simpa [sideDepth,HeaderReader.reads] using hr
  have := bound (d+1) false fs a
  omega

private theorem only_first (d m : ℕ) (fs : List (List HeaderReader)) (j : ℕ)
    (hl : sideDepth d false (List.replicate (m+1) .first::fs)=some j)
    (hr : sideDepth d true (List.replicate (m+1) .first::fs)=some j) : False := by
  have a : sideDepth (d+1) true fs=some j := by simpa [sideDepth,HeaderReader.reads] using hr
  have b : d=j := by simpa [sideDepth,HeaderReader.reads] using hl
  have := bound (d+1) true fs a
  omega

/-- Equality of the two least pending child depths suffices on a balanced
stack, even when all larger quotas and their future continuations differ. -/
theorem sameDepth {fs : List (List HeaderReader)} (good : Balanced fs) (d j : ℕ)
    (hl : sideDepth d false fs=some j) (hr : sideDepth d true fs=some j) :
    ∃ rest, seek d fs=some (j,.both,rest) ∧ Balanced rest := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w fs ih =>
    have up := balanceTail w good
    obtain ⟨n,m,rfl⟩ := good w List.mem_cons_self
    cases n with
    | zero =>
      cases m with
      | zero => exact ih up (d+1) hl hr
      | succ m => exact (only_second d m fs j hl hr).elim
    | succ n =>
      cases m with
      | zero => exact (only_first d n fs j hl hr).elim
      | succ m =>
        have e : d=j := by simpa [sideDepth,overlap,HeaderReader.reads] using hl
        subst j
        exact ⟨_,rfl,balanceCons n m up⟩

/-- The converse has no balance assumption. A next jointly read child
has the displayed depth in each view. -/
theorem jointDepth {fs : List (List HeaderReader)} {d j : ℕ} {rest}
    (h : seek d fs=some (j,.both,rest)) :
    sideDepth d false fs=some j ∧ sideDepth d true fs=some j := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w fs ih =>
    cases w with
    | nil => exact ih h
    | cons r rs =>
      change some (d,r,rs::fs)=some (j,.both,rest) at h
      obtain ⟨e,t⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl,_⟩ := Prod.mk.inj t
      subst j
      simp [sideDepth,HeaderReader.reads]

/-- Each revealed component uses its own Architect digit, so unlike a
diagonal opening no equality of the two incoming wins is required. -/
theorem openBalanced {H : ℕ} (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (al : ArchitectStep L) (ar : ArchitectStep R) :
    ∀ d (k : Stack H d), Balanced (pending k) → ∀ a b floor,
      L ((sub d true).bind (render k false)) a → R ((sub d true).bind (render k true)) b →
      ∃ (out : Stack H 0) (t : ℕ), Balanced (pending out) ∧ floor<t ∧
        L (.cut (render out false t)) t ∧ R (.cut (render out true t)) t := by
  intro d
  induction d with
  | zero =>
    intro k good a b floor hp hq
    obtain ⟨t,lt,hl,hr⟩ := leafStep k HeaderReader.both f hf L R bl br a b floor hp hq
    exact ⟨k,t,good,lt,hl,hr⟩
  | succ d ih =>
    intro k good a b floor hl hr
    obtain ⟨n,hn⟩ := al _ _ hl
    obtain ⟨m,hm⟩ := ar _ _ hr
    let plan := overlap (n+1) (m+1)
    have l : L ((node (headerCount false plan) (sub d)).bind (render k false)) a := by rw [(counts _ _).1]; exact hn
    have r : R ((node (headerCount true plan) (sub d)).bind (render k true)) b := by rw [(counts _ _).2]; exact hm
    obtain ⟨c,total,lt,hp,hq⟩ := openHeader k plan f hf L R bl br a b floor l r
    obtain ⟨q,opt,roles,hi,p,r⟩ := enter c k f hf L R bl br total total total hp hq
    have gq : Balanced (pending q) := roles ▸ balanceCons n m good
    have te : total ≤ opt.getD total := by cases opt with | none => exact le_rfl | some t => exact (hi t rfl).le
    obtain ⟨out,t,go,gt,p',r'⟩ := ih q gq (opt.getD total) (opt.getD total) (opt.getD total) p r
    exact ⟨out,t,go,(lt.trans_le te).trans gt,p',r'⟩

/-- A genuine new common cut on the original f, keeping the next balanced
typed cursor and every pending outer frame. This conditional rule may
be iterated whenever the two current least-pending depths agree. -/
theorem nextAtSameDepth {H : ℕ} (f : ℕ → ℕ) (hf : StrictMono f) (k : Stack H 0) (x j : ℕ)
    (good : Balanced (pending k)) (hl : sideDepth 0 false (pending k)=some j)
    (hr : sideDepth 0 true (pending k)=some j) (L R : Script (Value H) → ℕ → Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (al : ArchitectStep L) (ar : ArchitectStep R)
    (a b floor : ℕ) (lp : L (render k false x) a) (rp : R (render k true x) b) :
    ∃ (out : Stack H 0) (t : ℕ), Balanced (pending out) ∧ floor<t ∧
      L (.cut (render out false t)) t ∧ R (.cut (render out true t)) t := by
  obtain ⟨rs,hs,gr⟩ := sameDepth good 0 j hl hr
  obtain ⟨n,aa,bb,lst,hp,ge,p,q⟩ := next k x j .both rs hs f hf L R bl br a b floor lp rp
  obtain ⟨out,t,go,high,lp',rp'⟩ := openBalanced f hf L R bl br al ar j n (hp ▸ gr) aa bb lst p q
  exact ⟨out,t,go,ge.trans_lt high,lp',rp'⟩
end W19BalancedFrontier
