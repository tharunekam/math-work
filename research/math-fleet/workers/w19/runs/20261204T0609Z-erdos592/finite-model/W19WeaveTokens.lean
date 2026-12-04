/-
Accepted 591 Weave, Follows and completePairPosition: @aliuyar1234,
Apache 2.0, lefttosolve2/open-math-agents@618a8ba165fb9d0097808c5bf546444d1790f289.
The token weave and the one-dimensional physical decoding statements are new.
-/
import W19PhysicalTrace
namespace W19WeaveTokens
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19PhysicalTrace
inductive Weave : Bool → List Event → List Event → List Event → Bool → Prop
  | finishLeft {s} : Event.cut ∉ s → Weave true [] s s false
  | finishRight {s} : Event.cut ∉ s → Weave false s [] s true
  | leftMove {e s t u b} : e ≠ .cut → Weave true s t u b →
      Weave true (e :: s) t (e :: u) b
  | rightMove {e s t u b} : e ≠ .cut → Weave false s t u b →
      Weave false s (e :: t) (e :: u) b
  | leftCut {s t u b} : Weave false s t u b → Weave true (.cut :: s) t u b
  | rightCut {s t u b} : Weave true s t u b → Weave false s (.cut :: t) u b

inductive Follows {A : Type} : LabelledGame A → List Event → A → Prop
  | done (a : A) : Follows (.terminal a) [] a
  | architect {t : ℕ → LabelledGame A} {n s a} :
      Follows (t n) s a → Follows (.architect t) (.architect n :: s) a
  | builder {t : ℕ → LabelledGame A} {n s a} :
      Follows (t n) s a → Follows (.builder t) (.builder n :: s) a

private theorem clockedWitness {A : Type} (f : ℕ → ℕ) (P : Option A → Prop) (hb : ¬ P none)
    (t : LabelledGame (Option A)) (last : ℕ)
    (h : ((increasing t last).score P).outcome f true) :
    ∃ a s, P (some a) ∧ Follows t s (some a) ∧ (last :: s.filterMap Event.number).Pairwise (· < ·) := by
  induction t generalizing last with
  | terminal a =>
    cases a with
    | none => exact (hb h).elim
    | some a => exact ⟨a,[],h,.done _,by simp⟩
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨a,s,ha,hs,hl⟩ := ih i last hi
    exact ⟨a,.architect i :: s,ha,.architect hs,hl⟩
  | builder t ih =>
    obtain ⟨i,hi⟩ := h.exists
    change ((if last < f i then increasing (t (f i)) (f i) else LabelledGame.terminal none).score
      P).outcome f true at hi
    split at hi
    next lt =>
      obtain ⟨a,s,ha,hs,hl⟩ := ih _ _ hi
      refine ⟨a,.builder (f i) :: s,ha,.builder hs,List.pairwise_cons.mpr ⟨?_,hl⟩⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact lt
      · exact lt.trans ((List.pairwise_cons.mp hl).1 _ hv)
    next => exact (hb hi).elim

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

private theorem readInterleave {A B : Type} (p : Script A) (q : Script B)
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

-- An isolated completion of any live pair position exposes the actual
-- two scripts, their interleaving, and the increasing numerical history.
theorem completePairPosition {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (p : Script A) (q : Script B) (last : ℕ)
    (h : ((increasing (p.interleave q) last).score P).outcome f true) :
    ∃ x y b l r s, P (some (x,y,b)) ∧ Reads p l x ∧ Reads q r y ∧ Weave true l r s b ∧
      (last :: s.filterMap Event.number).Pairwise (· < ·) := by
  obtain ⟨⟨x,y,b⟩,s,hv,hs,ht⟩ := clockedWitness f P hb _ last h
  obtain ⟨l,r,hl,hr,hw⟩ := readInterleave p q hs
  exact ⟨x,y,b,l,r,s,hv,hl,hr,hw,ht⟩
theorem Weave.localNumbers {c b : Bool} {l r s : List Event} (h : Weave c l r s b) :
    (l.filterMap Event.number).Sublist (s.filterMap Event.number) ∧
    (r.filterMap Event.number).Sublist (s.filterMap Event.number) := by
  induction h with
  | finishLeft => exact ⟨List.nil_sublist _,List.Sublist.refl _⟩
  | finishRight => exact ⟨List.Sublist.refl _,List.nil_sublist _⟩
  | @leftMove e _ _ _ _ _ _ ih =>
    cases e with
    | builder n => exact ⟨ih.1.cons_cons n,ih.2.cons n⟩
    | cut | architect => exact ih
  | @rightMove e _ _ _ _ _ _ ih =>
    cases e with
    | builder n => exact ⟨ih.1.cons n,ih.2.cons_cons n⟩
    | cut | architect => exact ih
  | leftCut _ ih | rightCut _ ih => exact ih


def Token.event : Token → Event
  | .arch n => .architect n
  | .cell n | .index n | .marked n => .builder n

def Token.isMarked : Token → Bool
  | .marked _ => true
  | _ => false

/-- The ordered tagged tickets before projecting away nonphysical marks
and indices; the second list is the currently inactive owner. -/
inductive TicketWeave : Bool → List Token → List Token → List (Bool × Token) → Bool → Prop
  | finish {p ys} (h : ∀ t ∈ ys, Token.isMarked t = false) :
      TicketWeave p [] ys (ys.map (fun t => (!p,t))) (!p)
  | stay {p xs ys us b} (t : Token) (h : Token.isMarked t = false)
      (next : TicketWeave p xs ys us b) : TicketWeave p (t::xs) ys ((p,t)::us) b
  | pass {p xs ys us b} (n : ℕ) (next : TicketWeave (!p) ys xs us b) :
      TicketWeave p (.marked n ::xs) ys ((p,.marked n)::us) b

def At (p : Bool) (xs ys s : List Event) (b : Bool) : Prop :=
  if p then Weave true xs ys s b else Weave false ys xs s b

private theorem nilAt {p b : Bool} {ys s : List Event} (h : At p [] ys s b) :
    s = ys ∧ b = !p ∧ Event.cut ∉ ys := by
  cases p <;> cases h <;> simp_all

private theorem normalAt {p b : Bool} {xs ys s : List Event} {e : Event}
    (he : e ≠ .cut) (h : At p (e::xs) ys s b) :
    ∃ u, s = e::u ∧ At p xs ys u b := by
  cases p <;> cases h <;> simp_all [At]

private theorem cutAt {p b : Bool} {xs ys s : List Event} (h : At p (.cut::xs) ys s b) :
    At (!p) ys xs s b := by
  cases p <;> cases h <;> simp_all [At]

private theorem noLastCut (xs : List Token) (h : Event.cut ∉ xs.flatMap Token.trace) :
    ∀ t ∈ xs, Token.isMarked t = false := by
  intro t ht
  cases t with
  | marked n => exact (h (List.mem_flatMap.mpr ⟨_,ht,by simp [Token.trace]⟩)).elim
  | arch | index | cell => rfl

private theorem plainRawEvents (ys : List Token) (h : ∀ t ∈ ys, Token.isMarked t=false) :
    ys.map Token.event = ys.flatMap Token.trace := by
  induction ys with
  | nil => rfl
  | cons t ys ih =>
    have hh := h t List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases t <;> simp_all [Token.trace,Token.isMarked,Token.event]

/-- The full chronology of a genuine Weave can be annotated, preserving the
exact two fibres and every global administrative/numerical event. -/
private theorem liftTokensAux (m : ℕ) (p : Bool) (xs ys : List Token) (bound : xs.length+ys.length ≤ m) {s : List Event} {b : Bool}
    (h : At p (xs.flatMap Token.trace) (ys.flatMap Token.trace) s b) :
    ∃ us, TicketWeave p xs ys us b ∧ us.map (fun z => Token.event z.2) = s := by
  induction m generalizing p xs ys s with
  | zero =>
    have nil : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    obtain ⟨rfl,rfl,hn⟩ := nilAt h
    have hh := noLastCut ys hn
    exact ⟨_,.finish hh, by simp [List.map_map,Function.comp_def,plainRawEvents ys hh]⟩
  | succ m ih =>
    cases xs with
    | nil =>
      obtain ⟨rfl,rfl,hn⟩ := nilAt h
      have hh := noLastCut ys hn
      exact ⟨_,.finish hh, by simp [List.map_map,Function.comp_def,plainRawEvents ys hh]⟩
    | cons t xs =>
      cases t with
      | marked n =>
        obtain ⟨u,rfl,hu⟩ := normalAt (e:=.builder n) (by simp) h
        obtain ⟨us,hw,he⟩ := ih (!p) ys xs (by simp at bound; omega) (cutAt hu)
        exact ⟨_,.pass n hw, congrArg (List.cons _) he⟩
      | arch n =>
        obtain ⟨u,rfl,hu⟩ := normalAt (e:=.architect n) (by simp) h
        obtain ⟨us,hw,he⟩ := ih p xs ys (by simp at bound; omega) hu
        exact ⟨_,.stay (.arch n) rfl hw, congrArg (List.cons _) he⟩
      | index n =>
        obtain ⟨u,rfl,hu⟩ := normalAt (e:=.builder n) (by simp) h
        obtain ⟨us,hw,he⟩ := ih p xs ys (by simp at bound; omega) hu
        exact ⟨_,.stay (.index n) rfl hw, congrArg (List.cons _) he⟩
      | cell n =>
        obtain ⟨u,rfl,hu⟩ := normalAt (e:=.builder n) (by simp) h
        obtain ⟨us,hw,he⟩ := ih p xs ys (by simp at bound; omega) hu
        exact ⟨_,.stay (.cell n) rfl hw, congrArg (List.cons _) he⟩

theorem liftTokens (p : Bool) (xs ys : List Token) {s : List Event} {b : Bool}
    (h : At p (xs.flatMap Token.trace) (ys.flatMap Token.trace) s b) :
    ∃ us, TicketWeave p xs ys us b ∧ us.map (fun z => Token.event z.2) = s :=
  liftTokensAux _ p xs ys le_rfl h

end W19WeaveTokens
