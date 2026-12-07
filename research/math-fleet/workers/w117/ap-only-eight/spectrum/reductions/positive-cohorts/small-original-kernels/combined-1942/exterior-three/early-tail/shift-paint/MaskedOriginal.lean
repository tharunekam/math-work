import ShiftPaint

namespace W117MaskedOriginal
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

end W117MaskedOriginal

namespace W117MaskedOriginal
open W117ShiftPaint

def same (u v : State) : Bool := decide (u=v)

theorem same_eq {a b : State} (h : same a b = true) : a = b := of_decide_eq_true h

private def stencil : Nat → Nat
  | 0 => 1
  | 1 => 131071
  | 2 => 5726623061
  | 3 => 321685687669321
  | 4 => 19676527011956855057
  | 5 => 1247923426698972051309601
  | 6 => 80485752395443136602965282881
  | 7 => 5233181085767385326392941182206081
  | 8 => 341616807575530379006368233343265341697
  | 9 => 22344386578566886591910543553025364170375681
  | 10 => 1462930280182643781271332618476513990349633356801
  | 11 => 95827762203631545613028050549701795556032539149731841
  | 12 => 6278634605163331967929522216717607238181989719297847463937
  | 13 => 411426362274915147641725904758570850226424496742469974378946561
  | 14 => 26961592272147719123226782346684345294321612294384712173008701112321
  | 15 => 1766900986317273406530518280719747121391491205567195105433173375773081601
  | 16 => 115793856111341331857467735920185713421406907988821545813533107889564276555777
  | 17 => 7588608256743087977590500540116743445925584618982806531428980886590618779326218241
  | _ => 0

set_option maxRecDepth 20000 in
private theorem stencil_hit : ∀ (d : Fin 18) (j : Fin 17),
    (stencil d.val).testBit (j.val*d.val) = true := by decide

private theorem tail_hit : ∀ (j : Fin 15), (32767:Nat).testBit j.val = true := by decide

private def rowMask (w : Nat) : Nat :=
  if w=8191 then 32767 <<< 261 else stencil (w/278+1) <<< (w%278)

private theorem shift_hit (m a x : Nat) (h : m.testBit x = true) :
    (m <<< a).testBit (a+x) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨by simp, by simpa only [show a+x-a=x by omega] using h⟩

private theorem member_mask {w : Nat} {xs : List Nat} (he : edge w = some xs)
    (x : Nat) (hx : x ∈ xs) : (rowMask w).testBit x = true := by
  by_cases hw : w=8191
  · have eq : ap 261 1 15=xs := by simpa [edge,hw] using he
    rw [←eq] at hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have jlt := List.mem_range.mp hj
    have bt := tail_hit ⟨j,jlt⟩
    simpa [rowMask,hw] using shift_hit 32767 261 j bt
  · have fit : w%278+16*(w/278+1)<278 := by
      by_contra h
      simp [edge,hw,h] at he
    have eq : ap (w%278) (w/278+1) 17 = xs := by simpa [edge,hw,fit] using he
    rw [←eq] at hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have jlt := List.mem_range.mp hj
    have dlt : w/278+1<18 := by omega
    have bt := stencil_hit ⟨w/278+1,dlt⟩ ⟨j,jlt⟩
    simpa [rowMask,hw] using shift_hit (stencil (w/278+1)) (w%278) (j*(w/278+1)) bt

private def available (w : Nat) (s : State) : Nat :=
  let all := rowMask w
  all ^^^ (all &&& s.blue)

private theorem red_available {f : Nat → Bool} {w : Nat} {xs : List Nat} {s : State}
    (hs : W117ShiftPaint.OK f s) (he : edge w = some xs) {x : Nat} (hx : x∈xs)
    (hr : f x=true) : (available w s).testBit x=true := by
  have hb : s.blue.testBit x=false := by
    cases q : s.blue.testBit x with
    | false => rfl
    | true => exact Bool.noConfusion ((hs.blue x q).symm.trans hr)
  have hm := member_mask he x hx
  simp [available,Nat.testBit_xor,Nat.testBit_and,hm,hb]

private def maskedBranches (child : State → List Nat → Option (List Nat)) (w : Nat)
    (xs : List Nat) (s : State) (data : List Nat) : Option (List Nat) :=
  let live := available w s
  if live=0 then some data
  else if live=2^live.log2 then child (red s live.log2) data
  else branches child xs s data

private theorem masked_sound {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f)
    {child : State → List Nat → Option (List Nat)}
    (ih : ∀ s i j, W117ShiftPaint.OK f s → child s i=some j → False)
    {w : Nat} {xs : List Nat} {s : State} {i j : List Nat} (hs : W117ShiftPaint.OK f s)
    (he : edge w=some xs) (hc : maskedBranches child w xs s i=some j) : False := by
  obtain ⟨x,hm,hr⟩ := edge_positive hp he
  have hb := red_available hs he hm hr
  let live := available w s
  change live.testBit x=true at hb
  change (if live=0 then some i else if live=2^live.log2 then child (red s live.log2) i else branches child xs s i)=some j at hc
  by_cases hz : live=0
  · simp [hz] at hb
  · by_cases h1 : live=2^live.log2
    · have eq : x=live.log2 := by
        have htemp : (2^live.log2 : Nat).testBit x = true :=
          (congrArg (fun n : Nat => n.testBit x) h1).symm.trans hb
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at htemp
        omega
      have check : child (red s live.log2) i=some j := by
        simpa only [if_neg hz,if_pos h1] using hc
      exact ih _ _ _ (red_ok hn hs (eq ▸ hr)) check
    · have check : branches child xs s i=some j := by
        simpa only [if_neg hz,if_neg h1] using hc
      exact Bool.noConfusion ((branches_sound hn ih xs s i j hs check x hm).symm.trans hr)

def cutVisit (cuts : List State) : Nat → State → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, s, data => do
    let (w, tail) ← read data
    if 5000 ≤ w ∧ w < 8191 then
      let t ← cuts[w-5000]?
      if same t s then some tail else none
    else
      let xs ← edge w
      maskedBranches (cutVisit cuts fuel) w xs s tail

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
            have hb : maskedBranches (cutVisit cuts fuel) w xs s tail = some j := by
              simpa [cutVisit,hr,hh,he] using h
            exact masked_sound hn hp ih hs he hb
  exact fun hs => aux 20 s data [] hs hcheck

end W117MaskedOriginal

#print axioms W117MaskedOriginal.refuteChunk
