/-
Exact marked/empty cut obligations for all finite depths of the positive
child script. Event, Reads, splitting and indices lemmas are from the
accepted 591 proof, @aliuyar1234, Apache 2.0, upstream commit
618a8ba165fb9d0097808c5bf546444d1790f289. The all-depth induction is new.
-/
import W19CursorTransfer
namespace W19MarkedCuts
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer
inductive Event
  | architect (n : ℕ)
  | builder (n : ℕ)
  | cut
deriving DecidableEq

inductive Reads {A : Type} : Script A → List Event → A → Prop
  | done (x : A) : Reads (.done x) [] x
  | architect {t : ℕ → Script A} {n s x} :
      Reads (t n) s x → Reads (.architect t) (.architect n :: s) x
  | builder {t : ℕ → Script A} {n s x} :
      Reads (t n) s x → Reads (.builder t) (.builder n :: s) x
  | cut {t : Script A} {s x} : Reads t s x → Reads (.cut t) (.cut :: s) x

def Event.number : Event → Option ℕ
  | .builder n => some n
  | _ => none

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

private theorem plainBind {A B : Type} (p : Script A) (k : A → Script B)
    (hp : Plain p) (hk : ∀ x, Plain (k x)) : Plain (p.bind k) := by
  induction p with
  | done x => exact hk x
  | builder t ih => exact fun n => ih n (hp n)
  | cut | architect => exact hp.elim

private theorem plainChildren {A : Type} (c : ℕ → Script A) (n i : ℕ)
    (h : ∀ j ≥ i, Plain (c j)) : Plain (children c n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact plainBind _ _ (h i le_rfl) fun _ =>
      plainBind _ _ (ih _ (fun _ hj => h _ (by omega))) fun _ => trivial

private theorem plainZeroNode {A : Type} (t : Bool → Script A) (h : Plain (t false)) :
    Plain (node 0 t) := by
  intro total
  exact plainBind _ _ (plainChildren _ _ _ (fun _ _ => h)) fun _ => trivial

def Mandatory {A : Type} (p : Script A) : Prop :=
  ∀ {s x}, Reads p s x → (0 :: s.filterMap Event.number).Pairwise (· < ·) → 0 < s.count .cut

/-- A named child in the actual range yields a mandatory hit, independent
of every other physical child and of the eventual returned tuple. -/
theorem childHit {A : Type} (child : ℕ → Script A) (j : ℕ) (h : Mandatory (child j))
    (n start : ℕ) (lo : start ≤ j) (hi : j < start+n) :
    Mandatory (children child n start) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    intro s t hr sorted
    obtain ⟨x,u,v,hu,hv,rfl⟩ := splitRead (child start) _ hr
    by_cases e : j = start
    · subst j
      have hh := h hu (separateSorted _ _ sorted).1
      rw [List.count_append]
      omega
    · obtain ⟨y,w,z,hw,hz,rfl⟩ := splitRead (children child n (start+1)) _ hv
      have hh := ih (start+1) (by omega) (by omega) hw
        (separateSorted _ _ (separateSorted _ _ sorted).2).1
      simp only [List.count_append]
      omega

/-- A positive disclosed quota really selects physical in-range children.
The first selected mark suffices here. The childHit theorem applies to
*each* marked index, including any strictly after a chosen pivot. -/
theorem positiveNodeHit {A : Type} (child : Bool → Script A) (h : Mandatory (child true)) (n : ℕ) :
    Mandatory (node (n+1) child) := by
  intro s x hr hs
  obtain ⟨ms,header,rest,hm,body,rfl⟩ := splitRead (indices (n+1)) _ hr
  obtain ⟨hlen,rfl⟩ := indicesOfRead _ hm
  cases body with
  | @builder _ total tail _ hb =>
    obtain ⟨ys,w,z,hw,hz,rfl⟩ := splitRead (children _ total 1) _ hb
    cases hz
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (l := ms) (by
      intro he
      simp [he] at hlen)
    have order : (0 :: ms ++ total :: w.filterMap Event.number).Pairwise (· < ·) := by
      simpa [List.filterMap_map,Function.comp_def,Event.number] using hs
    have lo : 0 < j := (List.pairwise_cons.mp order).1 j (List.mem_append_left _ hj)
    have hi : j < total := (List.pairwise_append.mp (List.pairwise_cons.mp order).2).2.2
      j hj total List.mem_cons_self
    have ow : (0 :: w.filterMap Event.number).Pairwise (· < ·) :=
      order.sublist (((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).cons_cons 0)
    have hitTag : decide (j ∈ ms) = true := decide_eq_true hj
    have mh : Mandatory (child (decide (j ∈ ms))) := hitTag ▸ h
    have hit := childHit (fun i => child (decide (i ∈ ms))) j mh total 1 (by omega) (by omega) hw ow
    simp only [List.count_append,List.count_cons]
    omega

theorem subTrueMandatory (d : ℕ) : Mandatory (sub d true) := by
  induction d with
  | zero =>
    intro s x h _
    cases h with
    | builder h =>
      cases h with
      | cut h => cases h; simp
  | succ d ih =>
    intro s x h hs
    cases h with
    | @architect _ n tail _ h =>
      have hit := positiveNodeHit (sub d) ih n h hs
      simpa using hit

theorem subFalsePlain (d : ℕ) : Plain (sub d false) := by
  induction d with
  | zero => exact fun _ => trivial
  | succ d ih => exact plainZeroNode (sub d) ih

theorem plainNoCuts {A : Type} (p : Script A) (hp : Plain p) {s : List Event} {x : A}
    (h : Reads p s x) : s.count .cut = 0 := by
  induction h with
  | done => rfl
  | cut | architect => exact hp.elim
  | builder _ ih => simpa using ih (hp _)

theorem subFalseNoCuts (d : ℕ) {s : List Event} {x : Value d} (h : Reads (sub d false) s x) :
    s.count .cut = 0 := plainNoCuts _ (subFalsePlain d) h

end W19MarkedCuts
