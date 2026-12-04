/- SPDX-License-Identifier: Apache-2.0
Exact physical events along one prescribed splitting address in the
height-three game. The readFinish/readInterleave proofs are from the
Apache-2.0 accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents@618a8ba165fb9d0097808c5bf546444d1790f289,
as adapted to the W19WeaveTokens types.
-/
import W19PhysicalRecordGrowth
import W19UnifiedInsideBranch
namespace W19SplitTracePrefix
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19MarkedCuts
  W19WeaveTokens W19RecordedChoice W19ControlShape W19CursorTransfer
  W19GlobalTurns W19FamilyReduction W19ActualTraceCover W19IncreasingRecordBarrier
  W19SingleClockBarrier W19ShapeCodec W19LateBranchRules
noncomputable section

/-- Physical moves selected by an address. Architect choices are literal;
Builder indices are mapped by the address clock. A terminal has no moves. -/
def addressEvents {A : Type} (f : ℕ → ℕ) (t : LabelledGame A) : List ℕ → List Event
  | [] => []
  | n::ns => match t with
    | .terminal _ => []
    | .architect q => .architect n :: addressEvents f (q n) ns
    | .builder q => .builder (f n) :: addressEvents f (q (f n)) ns

theorem terminal_at {A : Type} (f : ℕ→ℕ) (a : A) (p : List ℕ) :
    original f (.terminal a) p=.terminal a := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem extend {A : Type} (f : ℕ→ℕ) (t : LabelledGame A) (p : List ℕ)
    {kids : ℕ→LabelledGame A} (h : original f t p=.builder kids)
    {n : ℕ} {s : List Event} {z : A} (hs : Follows (kids n) s z) :
    Follows t (addressEvents f t p ++ .builder n::s) z := by
  induction p generalizing t with
  | nil =>
    change t=.builder kids at h
    subst t
    exact .builder hs
  | cons v vs ih =>
    cases t with
    | terminal a => rw [terminal_at] at h; contradiction
    | architect q => exact .architect (ih (q v) h)
    | builder q => exact .builder (ih (q (f v)) h)

/-- Every Builder in the suffix can be chosen on the common continuation clock. -/
theorem finish {A : Type} (f : ℕ→ℕ) (t : LabelledGame A) (P : A→Prop)
    (w : (t.score P).outcome f true) :
    ∃ z s,P z ∧ Follows t s z ∧ ∀ v∈s.filterMap Event.number,v∈Set.range f := by
  induction t with
  | terminal a => exact ⟨a,[],w,.done _,by simp⟩
  | architect q ih =>
    obtain ⟨n,hn⟩ := w
    obtain ⟨z,s,hz,hs,hr⟩ := ih n hn
    exact ⟨z,.architect n::s,hz,.architect hs,hr⟩
  | builder q ih =>
    obtain ⟨n,hn⟩ := w.exists
    obtain ⟨z,s,hz,hs,hr⟩ := ih (f n) hn
    refine ⟨z,.builder (f n)::s,hz,.builder hs,?_⟩
    intro v hv
    change v∈f n::s.filterMap Event.number at hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact ⟨n,rfl⟩
    · exact hr _ h

theorem unwrap {A : Type} (t : LabelledGame (Option A)) (a : ℕ)
    {s : List Event} {z : A} (h : Follows (increasing t a) s (some z)) :
    Follows t s (some z) ∧ (a::s.filterMap Event.number).Pairwise (·<·) := by
  induction t generalizing a s with
  | terminal v => cases h; exact ⟨.done _,by simp⟩
  | architect q ih =>
    cases h with
    | architect h =>
      obtain ⟨p,o⟩ := ih _ _ h
      exact ⟨.architect p,o⟩
  | builder q ih =>
    cases h with
    | @builder _ n s _ h =>
      change Follows (if a<n then increasing (q n) n else .terminal none) s (some z) at h
      split at h
      next lt =>
        obtain ⟨p,o⟩ := ih n n h
        refine ⟨.builder p,List.pairwise_cons.mpr ⟨?_,o⟩⟩
        intro v hv
        change v∈n::s.filterMap Event.number at hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact lt
        · exact lt.trans ((List.pairwise_cons.mp o).1 _ hv)
      next => cases h

private theorem readFinish {A B : Type} (p : Script A) (k : A → B)
    {s : List Event} {v : B} (h : Follows (p.finish (some ∘ k) none) s (some v)) :
    ∃ a, Reads p s a ∧ k a = v ∧ Event.cut ∉ s := by
  induction p generalizing s with
  | done x => cases h; exact ⟨_,.done _,rfl,by simp⟩
  | cut => cases h
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨a,ha,hv,hs⟩ := ih _ h
      exact ⟨a,.architect ha,hv,by simpa using hs⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨a,ha,hv,hs⟩ := ih _ h
      exact ⟨a,.builder ha,hv,by simpa using hs⟩

theorem readInterleave {A B : Type} (p : Script A) (q : Script B)
    {s : List Event} {x : A} {y : B} {b : Bool} (h : Follows (p.interleave q) s (some (x,y,b))) :
    ∃ l r, Reads p l x ∧ Reads q r y ∧ Weave true l r s b := by
  induction p generalizing q s with
  | done a =>
    obtain ⟨z,hz,he,hs⟩ := readFinish q (fun z => (a,z,false)) h
    cases he
    exact ⟨[],_,.done _,hz,.finishLeft hs⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨l,r,hl,hr,hw⟩ := ih _ q h
      exact ⟨_,_,.architect hl,hr,.leftMove (by simp) hw⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨l,r,hl,hr,hw⟩ := ih _ q h
      exact ⟨_,_,.builder hl,hr,.leftMove (by simp) hw⟩
  | cut p ih =>
    suffices aux : ∃ l r, Reads p l x ∧ Reads q r y ∧ Weave false l r s b by
      obtain ⟨l,r,hl,hr,hw⟩ := aux
      exact ⟨_,r,.cut hl,hr,.leftCut hw⟩
    induction q generalizing s with
    | done a =>
      obtain ⟨z,hz,he,hs⟩ := readFinish p (fun z => (z,a,true)) h
      cases he
      exact ⟨_,[],hz,.done _,.finishRight hs⟩
    | cut q =>
      obtain ⟨l,r,hl,hr,hw⟩ := ih q h
      exact ⟨l,_,hl,.cut hr,.rightCut hw⟩
    | architect t iq =>
      cases h with
      | architect h =>
        obtain ⟨l,r,hl,hr,hw⟩ := iq _ h
        exact ⟨l,_,hl,.architect hr,.rightMove (by simp) hw⟩
    | builder t iq =>
      cases h with
      | builder h =>
        obtain ⟨l,r,hl,hr,hw⟩ := iq _ h
        exact ⟨l,_,hl,.builder hr,.rightMove (by simp) hw⟩


theorem physical {floor : ℕ} {s : List Event} {z : (List ℕ × V) × (List ℕ × V) × Bool}
    (h : Follows (rootGame floor) s (some z)) :
    ∃ t : Trace floor,t.allEvents=s ∧ t.label=some z := by
  rcases z with ⟨⟨ls,x⟩,⟨rs,y⟩,side⟩
  let p := markCounts (root 2) []
  have hh := unwrap (p.interleave p) floor h
  obtain ⟨l,r,hl,hr,hw⟩ := readInterleave p p hh.1
  obtain ⟨xl,el⟩ := readCountHistory (root 2) [] hl
  obtain ⟨yr,er⟩ := readCountHistory (root 2) [] hr
  change ls=l.filterMap countEvent at el
  change rs=r.filterMap countEvent at er
  subst ls rs
  exact ⟨⟨x,y,side,l,r,s,xl,yr,hw,hh.2⟩,rfl,rfl⟩

theorem through {f g : ℕ→ℕ} {floor : ℕ} {P : Pay V V} (bad : ¬P none)
    {p : List ℕ} {kids : ℕ→LabelledGame Result}
    (entry : original f (rootGame floor) p=.builder kids)
    {n : ℕ} (win : ((kids n).score P).outcome g true) :
    ∃ (t : Trace floor) (suffix : List Event),P t.label ∧
      t.allEvents=addressEvents f (rootGame floor) p ++ .builder n::suffix ∧
      ∀ v∈suffix.filterMap Event.number,v∈Set.range g := by
  obtain ⟨z,s,h,hs,hg⟩ := finish g (kids n) P win
  cases z with
  | none => exact (bad h).elim
  | some z =>
    obtain ⟨t,eq,label⟩ := physical (extend f _ p entry hs)
    exact ⟨t,s,label ▸ h,eq,hg⟩
end
end W19SplitTracePrefix
