import ShiftPaint

namespace W117FastOriginal
open W117ShiftPaint

def ap (a d len : Nat) := (List.range len).map fun j => a+j*d

def edge (w : Nat) : Option (List Nat) :=
  if w = 8191 then some (ap 261 1 15) else
    let a := w % 278
    let d := w / 278 + 1
    if a+16*d < 278 then some (ap a d 17) else none

structure HasEdges (f : Nat → Bool) : Prop where
  long : ∀ a d, 0 < d → a+16*d < 278 → ∃ x ∈ ap a d 17, f x = true
  tail : ∃ x ∈ ap 261 1 15, f x = true

private theorem edge_positive {f : Nat → Bool} (h : HasEdges f) {w : Nat} {xs : List Nat}
    (he : edge w = some xs) : ∃ x ∈ xs, f x = true := by
  unfold edge at he
  split at he
  · cases he
    exact h.tail
  · dsimp only at he
    split at he
    · cases he
      exact h.long _ _ (by omega) (by assumption)
    · contradiction

/-- A chunk contains base-8192 words in least-significant-first order, with a leading sentinel 1. -/
def read : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs =>
    if x < 8192 then none else
      let rest := x / 8192
      some (x % 8192, if rest = 1 then xs else rest :: xs)

def branches (child : State → List Nat → Option (List Nat)) (xs : List Nat) (s : State)
    (data : List Nat) : Option (List Nat) :=
  match xs with
  | [] => some data
  | x :: tail =>
    if s.blue.testBit x then branches child tail s data else
      match child (red s x) data with
      | none => none
      | some next => branches child tail (blue s x) next

def visit : Nat → State → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, s, data => do
    let (w, tail) ← read data
    let candidates ← edge w
    branches (visit fuel) candidates s tail

private theorem branches_sound {f : Nat → Bool} (hn : NoTriple f)
    {child : State → List Nat → Option (List Nat)}
    (hchild : ∀ s i j, W117ShiftPaint.OK f s → child s i = some j → False)
    (xs : List Nat) (s : State) (i j : List Nat) (hs : W117ShiftPaint.OK f s)
    (hv : branches child xs s i = some j) : ∀ x ∈ xs, f x = false := by
  induction xs generalizing s i with
  | nil => simp
  | cons x xs ih =>
    unfold branches at hv
    split at hv
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hs.blue _ (by assumption)
      · exact ih s i hs hv y hy
    · split at hv
      · contradiction
      · rename_i next hnext
        have hx : f x = false := by
          apply Bool.eq_false_iff.mpr
          intro hr
          exact hchild _ _ _ (red_ok hn hs hr) hnext
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih _ next (blue_ok hs hx) hv y hy

theorem visit_sound {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) (fuel : Nat)
    (s : State) (i j : List Nat) (hs : W117ShiftPaint.OK f s) (hv : visit fuel s i = some j) : False := by
  induction fuel generalizing s i j with
  | zero => simp [visit] at hv
  | succ fuel ih =>
    cases hr : read i with
    | none => simp [visit, hr] at hv
    | some p =>
      rcases p with ⟨w, tail⟩
      cases he : edge w with
      | none => simp [visit, hr, he] at hv
      | some xs =>
        have hb : branches (visit fuel) xs s tail = some j := by simpa [visit, hr, he] using hv
        obtain ⟨x, hx, hxred⟩ := edge_positive hp he
        exact Bool.noConfusion ((branches_sound hn ih xs s tail j hs hb x hx).symm.trans hxred)

def initial : State := blue (blue (red empty 278) 276) 277

def assumeRed (xs : List Nat) := xs.foldl red initial

theorem initial_ok {f : Nat → Bool} (hn : NoTriple f) (hr : f 278 = true) (h₁ : f 276 = false)
    (h₂ : f 277 = false) : W117ShiftPaint.OK f initial :=
  blue_ok (blue_ok (red_ok hn (empty_ok f) hr) h₁) h₂

theorem assume_ok {f : Nat → Bool} (hn : NoTriple f) (hi : W117ShiftPaint.OK f initial) (xs : List Nat)
    (h : ∀ x ∈ xs, f x = true) : W117ShiftPaint.OK f (assumeRed xs) := by
  have aux (s : State) (hs : W117ShiftPaint.OK f s) (ys : List Nat) (hh : ∀ x ∈ ys, f x = true) :
      W117ShiftPaint.OK f (ys.foldl red s) := by
    induction ys generalizing s with
    | nil => exact hs
    | cons y ys ih =>
      exact ih _ (red_ok hn hs (hh _ (by simp))) (fun z hz => hh _ (by simp [hz]))
  exact aux _ hi xs h

end W117FastOriginal

namespace W117FastOriginal
open W117ShiftPaint

def same (u v : State) : Bool := decide (u=v)

theorem same_eq {a b : State} (h : same a b = true) : a = b := of_decide_eq_true h

def cutVisit (cuts : List State) : Nat → State → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, s, data => do
    let (w, tail) ← read data
    if 5000 ≤ w ∧ w < 8191 then
      let t ← cuts[w-5000]?
      if same t s then some tail else none
    else
      let xs ← edge w
      branches (cutVisit cuts fuel) xs s tail

def AllBad (f : Nat → Bool) : List State → Prop
  | [] => True
  | s :: tail => (¬W117ShiftPaint.OK f s) ∧ AllBad f tail

private theorem bad_mem {f : Nat → Bool} {cuts : List State} (h : AllBad f cuts) {t : State}
    (hm : t ∈ cuts) : ¬W117ShiftPaint.OK f t := by
  induction cuts with
  | nil => simp at hm
  | cons u us ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem refuteChunk (s : State) (cuts : List State) (data : List Nat)
    (hcheck : cutVisit cuts 20 s data = some [])
    {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) (hc : AllBad f cuts) : ¬W117ShiftPaint.OK f s := by
  have aux (fuel : Nat) (s : State) (i j : List Nat) (hs : W117ShiftPaint.OK f s)
      (h : cutVisit cuts fuel s i = some j) : False := by
    induction fuel generalizing s i j with
    | zero => simp [cutVisit] at h
    | succ fuel ih =>
      cases hr : read i with
      | none => simp [cutVisit,hr] at h
      | some p =>
        rcases p with ⟨w,tail⟩
        by_cases hh : 5000≤w ∧ w<8191
        · cases hg : cuts[w-5000]? with
          | none => simp [cutVisit,hr,hh,hg] at h
          | some t =>
            by_cases he : same t s = true
            · exact bad_mem hc (List.mem_of_getElem? hg) ((same_eq he).symm ▸ hs)
            · simp [cutVisit,hr,hh,hg,he] at h
        · cases he : edge w with
          | none => simp [cutVisit,hr,hh,he] at h
          | some xs =>
            have hb : branches (cutVisit cuts fuel) xs s tail = some j := by
              simpa [cutVisit,hr,hh,he] using h
            obtain ⟨x,hx,hxr⟩ := edge_positive hp he
            exact Bool.noConfusion ((branches_sound hn ih xs s tail j hs hb x hx).symm.trans hxr)
  exact fun hs => aux 20 s data [] hs hcheck

end W117FastOriginal

#print axioms W117FastOriginal.refuteChunk
