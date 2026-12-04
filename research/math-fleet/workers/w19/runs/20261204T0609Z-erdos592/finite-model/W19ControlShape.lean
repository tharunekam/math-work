/-
A complete increasing play of the positive-child script at any finite depth
records its entire ordered marked skeleton in its Architect/cut control trace.
This generalizes the height-two control-shape argument of the accepted Erdős
591 proof, @aliuyar1234, Apache 2.0, commit
618a8ba165fb9d0097808c5bf546444d1790f289. It is a one-endpoint result.
-/
import W19MarkedCuts
namespace W19ControlShape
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

def Shape : ℕ → Type
  | 0 => PUnit
  | d+1 => List (Shape d)

def NonemptyNodes : (d : ℕ) → Shape d → Prop
  | 0,_ => True
  | d+1,xs =>
    let ys : List (Shape d) := xs
    ys ≠ [] ∧ ∀ x ∈ ys, NonemptyNodes d x

def keepControl : Event → Bool
  | .builder _ => false
  | _ => true

def code : (d : ℕ) → Shape d → List Event
  | 0,_ => [.cut]
  | d+1,xs => .architect (xs.length-1) :: xs.flatMap (code d)

private theorem plainControl {A : Type} {p : Script A} (hp : Plain p)
    {s : List Event} {x : A} (h : Reads p s x) : s.filter keepControl = [] := by
  induction h with
  | done => rfl
  | cut | architect => exact hp.elim
  | builder _ ih => exact ih (hp _)

private theorem builderControl (ms : List ℕ) : (ms.map Event.builder).filter keepControl = [] := by
  induction ms with
  | nil => rfl
  | cons i ms ih => exact ih

private theorem markedRangeCount (ms : List ℕ) (total : ℕ)
    (ord : (0 :: ms ++ [total]).Pairwise (· < ·)) :
    ((List.range' 1 total).filter (fun j => decide (j ∈ ms))).length = ms.length := by
  have pair := (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).1
  have nd : ms.Nodup := pair.imp (fun h => Nat.ne_of_lt h)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range' (s:=1) (n:=total)).filter _) nd).mpr
  intro j
  simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  refine ⟨fun h => h.2,fun hj => ⟨⟨?_,?_⟩,hj⟩⟩
  · exact (List.pairwise_cons.mp ord).1 j (List.mem_append_left _ hj)
  · have h := (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.2 j hj total List.mem_cons_self
    omega

private theorem groups {d : ℕ}
    (decode : ∀ {s x}, Reads (sub d true) s x → (0 :: s.filterMap Event.number).Pairwise (· < ·) →
      ∃ sh : Shape d, NonemptyNodes d sh ∧ s.filter keepControl = code d sh)
    (ms : List ℕ) (n start : ℕ) {s : List Event} {v : Tuple (Value d) n}
    (hr : Reads (children (fun i => sub d (decide (i ∈ ms))) n start) s v)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ shapes : List (Shape d), (∀ sh ∈ shapes, NonemptyNodes d sh) ∧
      shapes.length = ((List.range' start n).filter (fun i => decide (i ∈ ms))).length ∧
      s.filter keepControl = shapes.flatMap (code d) := by
  induction n generalizing start s with
  | zero => cases hr; exact ⟨[],by simp,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,u,w,hu,hw,rfl⟩ := splitRead _ _ hr
    obtain ⟨tail,t,z,ht,hz,rfl⟩ := splitRead (children _ n (start+1)) _ hw
    cases hz
    have su := (separateSorted _ _ hs).1
    have st := (separateSorted _ _ (separateSorted _ _ hs).2).1
    obtain ⟨sh,g,sz,enc⟩ := ih (start+1) ht st
    by_cases h : start ∈ ms
    · simp only [h,decide_true] at hu
      obtain ⟨x,hx,ex⟩ := decode hu su
      refine ⟨x::sh,by simpa using And.intro hx g,?_,?_⟩
      · simp [List.range'_succ,h,sz]
      · simp [ex,enc]
    · simp only [h,decide_false] at hu
      refine ⟨sh,g,?_,?_⟩
      · simpa [List.range'_succ,h] using sz
      · simp [plainControl (subFalsePlain d) hu,enc]

/-- Exact shape of a node after its n index requests have been fixed. The
raw root convention accepts n=0; positive interior nodes use n=e+1. -/
theorem nodeGroups {d : ℕ}
    (decode : ∀ {s x}, Reads (sub d true) s x → (0 :: s.filterMap Event.number).Pairwise (· < ·) →
      ∃ sh : Shape d, NonemptyNodes d sh ∧ s.filter keepControl = code d sh)
    (n : ℕ) {s : List Event} {x : Word (Value d)} (hr : Reads (node n (sub d)) s x)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ sh : List (Shape d), sh.length = n ∧ (∀ t ∈ sh, NonemptyNodes d t) ∧
      s.filter keepControl = sh.flatMap (code d) := by
  obtain ⟨ms,u,v,hu,hv,rfl⟩ := splitRead (indices n) _ hr
  obtain ⟨hn,rfl⟩ := indicesOfRead _ hu
  cases hv with
  | @builder _ total tail _ hv =>
    obtain ⟨ys,w,z,hw,hz,rfl⟩ := splitRead (children _ total 1) _ hv
    cases hz
    have ord : (0 :: ms ++ total :: w.filterMap Event.number).Pairwise (· < ·) := by
      simpa [List.filterMap_map,Function.comp_def,Event.number] using hs
    have header : (0 :: ms ++ [total]).Pairwise (· < ·) :=
      ord.sublist (((List.singleton_sublist.mpr (List.mem_cons_self (a:=total) (l:=w.filterMap Event.number))).append_left ms).cons_cons 0)
    have ow : (0 :: w.filterMap Event.number).Pairwise (· < ·) :=
      ord.sublist (((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).cons_cons 0)
    obtain ⟨sh,g,sz,ec⟩ := groups decode ms total 1 hw ow
    refine ⟨sh,sz.trans ((markedRangeCount ms total header).trans hn),g,?_⟩
    simp [List.filter_append,builderControl,keepControl,ec]

theorem actualMarkedControl (d : ℕ) {s : List Event} {x : Value d}
    (hr : Reads (sub d true) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ sh : Shape d, NonemptyNodes d sh ∧ s.filter keepControl = code d sh := by
  induction d generalizing s with
  | zero =>
    cases hr with
    | builder hr => cases hr with
      | cut hr => cases hr; exact ⟨PUnit.unit,trivial,rfl⟩
  | succ d ih =>
    cases hr with
    | @architect _ n tail _ h =>
      obtain ⟨sh,len,good,enc⟩ := nodeGroups (fun h s => ih h s) (n+1) h hs
      refine ⟨sh,⟨by intro e; simp [e] at len,good⟩,?_⟩
      change Event.architect n :: tail.filter keepControl = Event.architect (sh.length-1) :: sh.flatMap (code d)
      rw [len,enc]
      rfl

/-- Raw root quota, in the original 591 convention. -/
def root (d : ℕ) : Script (Value (d+1)) := architect fun n => node n (sub d)

theorem actualRootControl (d : ℕ) {s : List Event} {x : Value (d+1)}
    (hr : Reads (root d) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ sh : List (Shape d), (∀ t ∈ sh, NonemptyNodes d t) ∧
      s.filter keepControl = .architect sh.length :: sh.flatMap (code d) := by
  cases hr with
  | @architect _ n tail _ h =>
    obtain ⟨sh,len,good,enc⟩ := nodeGroups (fun h s => actualMarkedControl d h s) n h hs
    refine ⟨sh,good,?_⟩
    change Event.architect n :: tail.filter keepControl = _
    rw [len,enc]

end W19ControlShape
