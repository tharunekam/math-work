/- SPDX-License-Identifier: Apache-2.0
An arbitrary-height physical owner with consecutive first-only, then second-only
marked root children. While a first mark remains, descend through actual
positive Architect choices to a first-only leaf, preserving the second game.
-/
import W19OutsidePivot
import W19BalancedDescent

namespace W19OutsideAdvance
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19CausalCursor W19NestedFirstCut W19LateCursorStack W19OutsidePivot
  W19BalancedDescent

/-- The pending marks are read in chronological depth-first order. -/
inductive Phase : List HeaderReader → Prop where
  | seconds (m : ℕ) : Phase (List.replicate m .second)
  | first {rs} : Phase rs → Phase (.first::rs)

theorem prependFirsts {rs} (h : Phase rs) (n : ℕ) :
    Phase (List.replicate n .first ++ rs) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [List.replicate_succ,List.cons_append] using Phase.first ih

structure Port (H : ℕ) where
  stack : Stack H 0
  value : ℕ
  phase : Phase (pending stack).flatten

def Port.view {H} (p : Port H) (b : Bool) := render p.stack b p.value

private theorem seekFirst (d : ℕ) (fs : List (List HeaderReader)) (ts : List HeaderReader)
    (eq : fs.flatten=.first::ts) :
    ∃ j rest, seek d fs=some (j,.first,rest) ∧ rest.flatten=ts := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w ws ih =>
    cases w with
    | nil => exact ih (d+1) eq
    | cons r rs =>
      change r::(rs ++ ws.flatten)=.first::ts at eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨d,rs::ws,rfl,rfl⟩

private theorem select {H} (p : Port H) :
    Silent p.stack false ∨
    ∃ j rest, seek 0 (pending p.stack)=some (j,.first,rest) ∧ Phase rest.flatten := by
  have classify {ws : List HeaderReader} (phase : Phase ws) :
      (∀ r ∈ ws, r=.second) ∨ ∃ ts, ws=.first::ts ∧ Phase ts := by
    cases phase with
    | seconds m => exact Or.inl (fun _ h => (List.mem_replicate.mp h).2)
    | first h => exact Or.inr ⟨_,rfl,h⟩
  rcases classify p.phase with quiet|⟨ts,eq,pre⟩
  · left
    intro rs hm r hr
    rw [quiet r (List.mem_flatten.mpr ⟨rs,hm,hr⟩)]
    rfl
  · obtain ⟨j,rest,hit,hr⟩ := seekFirst 0 _ ts eq
    exact Or.inr ⟨j,rest,hit,hr ▸ pre⟩

/-- Play through an unbounded-depth first-only marked child. The idle
second view has no Architect move anywhere in this child. -/
theorem firstChild {H} (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) :
    ∀ d (s : Stack H d), Phase (pending s).flatten → ∀ a b floor,
      L ((sub d true).bind (render s false)) a →
      R ((sub d false).bind (render s true)) b →
      ∃ p : Port H, floor<p.value ∧ L (.cut (p.view false)) p.value ∧ R (p.view true) p.value := by
  intro d
  induction d with
  | zero =>
    intro s phase a b floor hl hr
    obtain ⟨t,hi,l,r⟩ := leafStep s .first f hf L R bl br a b floor hl hr
    exact ⟨⟨s,t,phase⟩,hi,l,r⟩
  | succ d ih =>
    intro s phase a b floor hl hr
    have live : L (.architect (fun n => (node (n+1) (sub d)).bind (render s false))) a := hl
    obtain ⟨n,hn⟩ := al _ _ live
    let tags := .first :: List.replicate n HeaderReader.first
    have lcnt : headerCount false tags=n+1 := by simp [tags,headerCount,HeaderReader.reads]
    have rcnt : headerCount true tags=0 := by simp [tags,headerCount,HeaderReader.reads]
    obtain ⟨c,t,high,l,r⟩ := openHeader s tags f hf L R bl br a b floor
      (lcnt.symm ▸ hn) (rcnt.symm ▸ hr)
    obtain ⟨s',opt,hs,after,liveL,liveR⟩ := enter c s f hf L R bl br t t t l r
    have ph : Phase (pending s').flatten := hs ▸ prependFirsts phase n
    obtain ⟨p,hp,lp,rp⟩ := ih s' ph _ _ (opt.getD t) liveL liveR
    have bound : t≤opt.getD t := by cases opt with
      | none => exact le_rfl
      | some j => exact (after j rfl).le
    exact ⟨p,(high.trans_le bound).trans hp,lp,rp⟩

/-- Either no first mark remains anywhere in this owner, or the next
physical leaf changes only the first pair's turn. Its real first script
has smaller ordinal rank, for well-founded continuation. -/
theorem advance {H} (p : Port H) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (a b floor : ℕ) (hl : L (p.view false) a) (hr : R (p.view true) b) :
    Plain (p.view false) ∨ ∃ q : Port H, floor<q.value ∧ rank (q.view false)<rank (p.view false) ∧
      L (.cut (q.view false)) q.value ∧ R (q.view true) q.value := by
  rcases select p with quiet|⟨j,rest,hit,phase⟩
  · exact Or.inl (plain_of_silent p.stack false quiet p.value)
  · right
    let T := Tracked (p.view false) L
    have bt : BuilderStep f T := fun t n h => (bl t n h.1).mono fun i hi => ⟨hi,h.2.builder (f i)⟩
    have at' : ArchitectStep T := by
      intro t n h
      obtain ⟨i,hi⟩ := al t n h.1
      exact ⟨i,hi,h.2.architect i⟩
    obtain ⟨s,a',b',t,hs,le,l,r⟩ := next p.stack p.value j .first rest hit f hf T R
      bt br a b floor ⟨hl,.refl⟩ hr
    obtain ⟨q,gt,l',r'⟩ := firstChild f hf T R bt br at' j s (hs ▸ phase) a' b' t l r
    exact ⟨q,le.trans_lt gt,cut_lt l'.2,l'.1,r'⟩

end W19OutsideAdvance
