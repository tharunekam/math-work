/-
Tag the real physical preorder cells inside a genuine 591-style completed
one-tree trace without treating marked-index announcements as vertex cells.
Ordinary cells and marked leaves expose which Builder move each cut follows.
-/
import W19ControlShape
namespace W19PhysicalTrace
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts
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

private theorem separateSorted (u v : List Event)
    (h : (0 :: (u++v).filterMap Event.number).Pairwise (· < ·)) :
    (0 :: u.filterMap Event.number).Pairwise (· < ·) ∧
    (0 :: v.filterMap Event.number).Pairwise (· < ·) := by
  rw [List.filterMap_append] at h
  exact ⟨h.sublist ((List.sublist_append_left _ _).cons_cons 0),
    h.sublist ((List.sublist_append_right _ _).cons_cons 0)⟩

inductive Token where
  | arch (n : ℕ)
  | index (n : ℕ)
  | cell (n : ℕ)
  | marked (n : ℕ)
deriving DecidableEq

def Token.trace : Token → List Event
  | .arch n => [.architect n]
  | .index n | .cell n => [.builder n]
  | .marked n => [.builder n,.cut]

def Token.physical : Token → Option ℕ
  | .cell n | .marked n => some n
  | _ => none

def tupleTokens {A : Type} (emit : A → List ℕ) : (n : ℕ) → Tuple A n → List ℕ
  | 0,_ => []
  | n+1,t => emit (ofLex t).1 ++ tupleTokens emit n (ofLex t).2

def transcript : (d : ℕ) → Value d → List ℕ
  | 0,n => [n]
  | d+1,w => w.len :: tupleTokens (transcript d) w.len w.letters

def EndsPlain (ts : List Token) : Prop := ∃ pre n, ts = pre ++ [.cell n]

private theorem appendEnds (us : List Token) {vs : List Token} (h : EndsPlain vs) : EndsPlain (us++vs) := by
  obtain ⟨p,n,rfl⟩ := h
  exact ⟨us++p,n,(List.append_assoc ..).symm⟩

private theorem headerRaw (ms : List ℕ) :
    (ms.map Token.index).flatMap Token.trace = ms.map Event.builder ∧
    (ms.map Token.index).filterMap Token.physical = [] := by
  induction ms with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih => simp [Token.trace,Token.physical,ih.1]

private theorem childRecord {A : Type} (c : ℕ → Script A) (emit : A → List ℕ)
    (endIdx n i : ℕ) (bound : i+n = endIdx+1)
    (record : ∀ j, ∀ {s x}, Reads (c j) s x → (0 :: s.filterMap Event.number).Pairwise (· < ·) →
      ∃ ts : List Token, ts.flatMap Token.trace = s ∧ ts.filterMap Token.physical = emit x ∧
        (j=endIdx → EndsPlain ts))
    {s : List Event} {v : Tuple A n} (hr : Reads (children c n i) s v)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ ts : List Token, ts.flatMap Token.trace = s ∧ ts.filterMap Token.physical = tupleTokens emit n v ∧
      (0<n → EndsPlain ts) := by
  induction n generalizing i s with
  | zero => cases hr; exact ⟨[],rfl,rfl,by omega⟩
  | succ n ih =>
    obtain ⟨a,u,w,hu,hw,rfl⟩ := splitRead (c i) _ hr
    obtain ⟨v,t,z,ht,hz,rfl⟩ := splitRead (children c n (i+1)) _ hw
    cases hz
    obtain ⟨us,ur,up,ue⟩ := record i hu (separateSorted _ _ hs).1
    obtain ⟨ts,tr,tp,te⟩ := ih (i+1) (by omega) ht (separateSorted _ _ (separateSorted _ _ hs).2).1
    refine ⟨us++ts,by simp [ur,tr],by simp [tupleTokens,up,tp],?_⟩
    intro _
    cases n with
    | zero =>
      cases ht
      have tsnil : ts = [] := by
        cases ts with
        | nil => rfl
        | cons z zs => cases z <;> simp [Token.trace] at tr
      subst ts
      simpa using ue (by omega)
    | succ n => exact appendEnds us (te (by omega))

private theorem nodeRecord {A : Type} (child : Bool → Script A) (emit : A → List ℕ)
    (record : ∀ b, ∀ {s x}, Reads (child b) s x → (0 :: s.filterMap Event.number).Pairwise (· < ·) →
      ∃ ts : List Token, ts.flatMap Token.trace = s ∧ ts.filterMap Token.physical = emit x ∧
        (b=false → EndsPlain ts))
    (q : ℕ) {s : List Event} {v : Word A} (hr : Reads (node q child) s v)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ ts : List Token, ts.flatMap Token.trace = s ∧
      ts.filterMap Token.physical = v.len :: tupleTokens emit v.len v.letters ∧ EndsPlain ts := by
  obtain ⟨ms,head,rest,hm,hb,rfl⟩ := splitRead (indices q) _ hr
  obtain ⟨_,rfl⟩ := indicesOfRead _ hm
  cases hb with
  | @builder _ total tail _ hb =>
    obtain ⟨ys,w,z,hw,hz,rfl⟩ := splitRead (children _ total 1) _ hb
    cases hz
    have ord : (0 :: ms ++ total :: w.filterMap Event.number).Pairwise (· < ·) := by
      simpa [List.filterMap_map,Function.comp_def,Event.number] using hs
    have positive : 0<total := (List.pairwise_cons.mp ord).1 total (List.mem_append_right _ List.mem_cons_self)
    have excluded : total ∉ ms := fun h =>
      Nat.lt_irrefl _ ((List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.2 total h total List.mem_cons_self)
    have ow : (0 :: w.filterMap Event.number).Pairwise (· < ·) :=
      ord.sublist (((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).cons_cons 0)
    obtain ⟨ts,tr,tp,te⟩ := childRecord (fun i => child (decide (i ∈ ms))) emit total total 1 (by omega)
      (fun j {_ _} hh ss => by
        obtain ⟨us,ur,up,ue⟩ := record (decide (j ∈ ms)) hh ss
        exact ⟨us,ur,up,fun e => ue (by subst j; simp [excluded])⟩) hw ow
    let header := ms.map Token.index ++ [.cell total]
    refine ⟨header++ts,?_,?_,appendEnds header (te positive)⟩
    · simp [header,Token.trace,(headerRaw ms).1,tr]
    · simp [header,Token.physical,(headerRaw ms).2,tp]

/-- Every genuine increasing endpoint has a physical-token annotation
expanding to its exact original event trace. Each cut is attached to the
same numeric leaf; every positive-depth endpoint has a final visible cell. -/
theorem subPhysical (d : ℕ) (b : Bool) {s : List Event} {x : Value d}
    (hr : Reads (sub d b) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ ts : List Token, ts.flatMap Token.trace = s ∧ ts.filterMap Token.physical = transcript d x ∧
      (0<d ∨ b=false → EndsPlain ts) := by
  induction d generalizing s b with
  | zero =>
    cases b with
    | false =>
      cases hr with
      | builder h => cases h; exact ⟨[.cell _],rfl,rfl,fun _ => ⟨[],_,rfl⟩⟩
    | true =>
      cases hr with
      | builder h => cases h with
        | cut h => cases h; exact ⟨[.marked _],rfl,rfl,by simp⟩
  | succ d ih =>
    have decodeChild (b : Bool) {u x} (h : Reads (sub d b) u x) (o : (0 :: u.filterMap Event.number).Pairwise (· < ·)) :
        ∃ ts : List Token, ts.flatMap Token.trace = u ∧ ts.filterMap Token.physical = transcript d x ∧
          (b=false → EndsPlain ts) := by
      obtain ⟨ts,tr,tp,te⟩ := ih b h o
      exact ⟨ts,tr,tp,fun e => te (.inr e)⟩
    cases b with
    | false =>
      obtain ⟨ts,tr,tp,te⟩ := nodeRecord (sub d) (transcript d) decodeChild 0 hr hs
      exact ⟨ts,tr,tp,fun _ => te⟩
    | true =>
      cases hr with
      | @architect _ n tail _ h =>
        obtain ⟨ts,tr,tp,te⟩ := nodeRecord (sub d) (transcript d) decodeChild (n+1) h hs
        exact ⟨.arch n :: ts,by simp [Token.trace,tr],tp,fun _ => appendEnds [.arch n] te⟩

theorem rootPhysical (d : ℕ) {s : List Event} {x : Value (d+1)}
    (hr : Reads (W19ControlShape.root d) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ ts : List Token, ts.flatMap Token.trace = s ∧ ts.filterMap Token.physical = transcript (d+1) x ∧
      EndsPlain ts := by
  cases hr with
  | @architect _ q tail _ h =>
    obtain ⟨ts,tr,tp,te⟩ := nodeRecord (sub d) (transcript d) (fun b {_ _} hh oo => by
      obtain ⟨us,ur,up,ue⟩ := subPhysical d b hh oo
      exact ⟨us,ur,up,fun e => ue (.inr e)⟩) q h hs
    exact ⟨.arch q :: ts,by simp [Token.trace,tr],tp,appendEnds [.arch q] te⟩

end W19PhysicalTrace
