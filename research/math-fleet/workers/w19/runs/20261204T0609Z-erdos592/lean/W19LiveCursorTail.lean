/- SPDX-License-Identifier: Apache-2.0
The independent late-quota tail theorem on literal exposed leaf cursors
of the original 591 scripts. Each header can come from a different time,
each row has independent physical arity and index lists. Only the
retained masks and the three real winning residuals need agree.
-/
import W19LateTailReplay
import W19HeaderReadback
import W19RememberedPlay
namespace W19LiveCursorTail
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19MarkedTape
  W19RealRowTape W19HeaderReadback W19LateTailReplay W19ClockTraps W19RememberedPlay

/-- A genuine already-opened leaf cursor. The common return constructor
can remember all previously built ancestors; the remaining plain script
may depend on it, and thus on all the (still unchosen) physical leaves. -/
structure Input (A : Type) where
  count : ℕ
  start : ℕ
  past : List Item
  before : ∀ p∈past, p.2<start
  retained : List Item
  sorted : retained.Pairwise (fun a b => a.2<b.2)
  bounds : ∀ p∈retained, start≤p.2 ∧ p.2<start+count
  next : Tuple ℕ count → Script A
  plain : ∀ v, Plain (next v)

def script {A : Type} (i : Input A) (side : Bool) : Script A :=
  cursorRun 0 i.count i.start id (headerIndices side (i.past++i.retained)) i.next

private theorem paired_cast {A : Type} {ws xs : List HeaderReader} (e : ws=xs) (t : Tape A ws)
    {p q : Script A} (hp : view t false=p) (hq : view t true=q) :
    ∃ t' : Tape A xs, view t' false=p ∧ view t' true=q := by
  subst xs
  exact ⟨t,hp,hq⟩

theorem extract {A : Type} (i : Input A) : ∃ t : Tape A (i.retained.map Prod.fst),
    view t false=script i false ∧ view t true=script i true := by
  obtain ⟨t,ht,hq⟩ := actual (headerIndices false (i.past++i.retained)) (headerIndices true (i.past++i.retained))
    i.count i.start id i.next i.plain
  have e : rangeTags (atSlot (i.past++i.retained)) i.count i.start []=i.retained.map Prod.fst := by
    simpa using suffix_readback i.count i.start i.past i.retained [] i.before i.sorted i.bounds
  exact paired_cast e t ht hq

/-- When the three last physical rows have reached the all-right seam,
the three live original payoffs have common endpoints. No future number
is supplied and no extra online realization premise is present here. -/
theorem replay {A B C : Type} (g : Games A B C) (u v r : ℕ)
    (x : Input A) (y : Input B) (z : Input C)
    (hx : x.retained.map Prod.fst=row v u) (hy : y.retained.map Prod.fst=row r u)
    (hz : z.retained.map Prod.fst=row r v) (s : Clocks) (floor : ℕ)
    (hp : PairTurn g.f g.P false (script x false) (script y false) s.ab)
    (hq : PairTurn g.f g.Q false (script x true) (script z false) s.ac)
    (hr : PairTurn g.f g.R false (script y true) (script z true) s.bc) : End g := by
  have tt {D : Type} (i : Input D) (pad : List HeaderReader) (hh : i.retained.map Prod.fst=pad) :
      ∃ t : Tape D pad, view t false=script i false ∧ view t true=script i true := hh ▸ extract i
  obtain ⟨p,pa,pb⟩ := tt x _ hx
  obtain ⟨q,qa,qb⟩ := tt y _ hy
  obtain ⟨j,ja,jb⟩ := tt z _ hz
  exact W19LateTailReplay.replay g u v r p q j s floor
    ⟨by simpa only [pa,qa] using hp,by simpa only [pb,ja] using hq,by simpa only [qb,jb] using hr⟩

/-- Each incident pair may tag a common physical endpoint differently
(e.g. with its own previously seen Architect digits). Such labels are
never identified between views. Payoffs on the six original labelled
views hold for just three underlying physical vertices. -/
theorem labelled {A B C A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A₁ × B₁ × Bool) → Prop) (Q : Option (A₂ × C₁ × Bool) → Prop)
    (R : Option (B₂ × C₂ × Bool) → Prop) (bp : ¬ P none) (bq : ¬ Q none) (br : ¬ R none)
    (a₁ : A → A₁) (a₂ : A → A₂) (b₁ : B → B₁) (b₂ : B → B₂) (c₁ : C → C₁) (c₂ : C → C₂)
    (u v r : ℕ) (x : Input A) (y : Input B) (z : Input C)
    (hx : x.retained.map Prod.fst=row v u) (hy : y.retained.map Prod.fst=row r u)
    (hz : z.retained.map Prod.fst=row r v) (s : Clocks) (floor : ℕ)
    (hp : PairTurn f P false (sMap a₁ (script x false)) (sMap b₁ (script y false)) s.ab)
    (hq : PairTurn f Q false (sMap a₂ (script x true)) (sMap c₁ (script z false)) s.ac)
    (hr : PairTurn f R false (sMap b₂ (script y true)) (sMap c₂ (script z true)) s.bc) :
    ∃ a b c side, P (some (a₁ a,b₁ b,side)) ∧ Q (some (a₂ a,c₁ c,true)) ∧
      R (some (b₂ b,c₂ c,true)) := by
  let g : Games A B C := ⟨f,hf,P ∘ bothMap a₁ b₁,Q ∘ bothMap a₂ c₁,R ∘ bothMap b₂ c₂,bp,bq,br⟩
  exact replay g u v r x y z hx hy hz s floor
    ((turnMap _ _ _ _ P f false _).mpr hp)
    ((turnMap _ _ _ _ Q f false _).mpr hq)
    ((turnMap _ _ _ _ R f false _).mpr hr)

end W19LiveCursorTail
