import Lean

namespace W117Pure183

def NoTriple (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → f a = true → f (a+d) = true → f (a+2*d) = true → False

def Off (f : Nat → Bool) (b : Nat) : Prop := ∀ i, b.testBit i = true → f i = false

private theorem off_zero (f : Nat → Bool) : Off f 0 := by simp [Off]

private theorem off_bit {f : Nat → Bool} {i : Nat} (h : f i = false) : Off f (2^i) := by
  intro j h'
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h'
  simpa [← h'] using h

private theorem off_or {f : Nat → Bool} {a b : Nat} (h : Off f a) (k : Off f b) :
    Off f (a ||| b) := by
  intro i t
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  exact t.elim (h i) (k i)

def ordered (a b : Nat) : Nat :=
  let d := b-a
  (if d ≤ a then 2^(a-d) else 0) ||| (2^(b+d)) |||
    (if d%2 = 0 then 2^(a+d/2) else 0)

private theorem ordered_safe {f : Nat → Bool} (h : NoTriple f) {a b : Nat} (hlt : a < b)
    (ha : f a = true) (hb : f b = true) : Off f (ordered a b) := by
  unfold ordered
  apply off_or
  · apply off_or
    · split
      · apply off_bit
        apply Bool.eq_false_iff.mpr
        intro hc
        apply h (a-(b-a)) (b-a) (by omega) hc
        · simpa only [show a-(b-a)+(b-a)=a by omega] using ha
        · simpa only [show a-(b-a)+2*(b-a)=b by omega] using hb
      · exact off_zero _
    · apply off_bit
      apply Bool.eq_false_iff.mpr
      intro hc
      apply h a (b-a) (by omega) ha
      · simpa only [show a+(b-a)=b by omega] using hb
      · simpa only [show a+2*(b-a)=b+(b-a) by omega] using hc
  · split
    · apply off_bit
      apply Bool.eq_false_iff.mpr
      intro hc
      apply h a ((b-a)/2) (by omega) ha hc
      simpa only [show a+2*((b-a)/2)=b by omega] using hb
    · exact off_zero _

def completions (a b : Nat) : Nat :=
  if a<b then ordered a b else if b<a then ordered b a else 0

private theorem completions_safe {f : Nat → Bool} (h : NoTriple f) {a b : Nat}
    (ha : f a = true) (hb : f b = true) : Off f (completions a b) := by
  unfold completions
  split
  · exact ordered_safe h ‹a<b› ha hb
  · split
    · exact ordered_safe h ‹b<a› hb ha
    · exact off_zero _

structure State where
  red : List Nat
  blue : Nat

def State.OK (s : State) (f : Nat → Bool) := (∀ x ∈ s.red, f x = true) ∧ Off f s.blue

def red (s : State) (x : Nat) : State :=
  ⟨x :: s.red, s.red.foldl (fun m y => m ||| completions x y) s.blue⟩

def blue (s : State) (x : Nat) : State := {s with blue := s.blue ||| 2^x}

private theorem red_ok {f : Nat → Bool} (h : NoTriple f) {s : State} (hs : s.OK f)
    {x : Nat} (hx : f x = true) : (red s x).OK f := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hs.1 y hy
  · have aux (rs : List Nat) (m : Nat) (hr : ∀ y ∈ rs, f y = true) (hm : Off f m) :
        Off f (rs.foldl (fun a y => a ||| completions x y) m) := by
      induction rs generalizing m with
      | nil => exact hm
      | cons y rs ih =>
        exact ih _ (fun z hz => hr z (by simp [hz]))
          (off_or hm (completions_safe h hx (hr y (by simp))))
    exact aux s.red s.blue hs.1 hs.2

private theorem blue_ok {f : Nat → Bool} {s : State} (hs : s.OK f)
    {x : Nat} (hx : f x = false) : (blue s x).OK f := ⟨hs.1, off_or hs.2 (off_bit hx)⟩

def ap (a d len : Nat) := (List.range len).map fun j => a+j*d

def edge (word : Nat) : Option (List Nat) :=
  let a := word % 183
  let d := word / 183 + 1
  if a+16*d < 183 then some (ap a d 17) else none

structure HasEdges (f : Nat → Bool) : Prop where
  long : ∀ a d, 0 < d → a+16*d < 183 → ∃ x ∈ ap a d 17, f x = true

private theorem edge_positive {f : Nat → Bool} (h : HasEdges f) {w : Nat} {xs : List Nat}
    (he : edge w = some xs) : ∃ x ∈ xs, f x = true := by
  unfold edge at he
  dsimp only at he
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
    (hchild : ∀ s i j, s.OK f → child s i = some j → False)
    (xs : List Nat) (s : State) (i j : List Nat) (hs : s.OK f)
    (hv : branches child xs s i = some j) : ∀ x ∈ xs, f x = false := by
  induction xs generalizing s i with
  | nil => simp
  | cons x xs ih =>
    unfold branches at hv
    split at hv
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hs.2 _ (by assumption)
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
    (s : State) (i j : List Nat) (hs : s.OK f) (hv : visit fuel s i = some j) : False := by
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

def initial : State := ⟨[], 0⟩

def assumeRed (xs : List Nat) := xs.foldl red initial

theorem initial_ok (f : Nat → Bool) : initial.OK f := by
  exact ⟨by simp [initial], off_zero f⟩

theorem assume_ok {f : Nat → Bool} (hn : NoTriple f) (hi : initial.OK f) (xs : List Nat)
    (h : ∀ x ∈ xs, f x = true) : (assumeRed xs).OK f := by
  have aux (s : State) (hs : s.OK f) (ys : List Nat) (hh : ∀ x ∈ ys, f x = true) :
      (ys.foldl red s).OK f := by
    induction ys generalizing s with
    | nil => exact hs
    | cons y ys ih =>
      exact ih _ (red_ok hn hs (hh _ (by simp))) (fun z hz => hh _ (by simp [hz]))
  exact aux _ hi xs h


def Legal (n : Nat) (f : Nat → Bool) : Prop :=
  (∀ a d, 0 < d → a+2*d < n → f a = true → f (a+d) = true → f (a+2*d) = true → False) ∧
  (∀ a d, 0 < d → a+16*d < n → ∃ t < 17, f (a+t*d) = true)

def PatternExcluded (xs : List Nat) : Prop :=
  ∀ f : Nat → Bool, Legal 183 f → (∀ x ∈ xs, f x = true) → False

theorem numeric_excludes (xs : List Nat) (allIn : ∀ x ∈ xs, x < 183) (data : List Nat)
    (kernel : visit 31 (assumeRed xs) data = some []) : PatternExcluded xs := by
  intro f legal seeds
  let g (n : Nat) := if n < 183 then f n else false
  have free : NoTriple g := by
    intro a d hd h0 h1 h2
    by_cases h : a+2*d < 183
    · exact legal.1 a d hd h (by simpa [g, (show a<183 by omega)] using h0)
        (by simpa [g, (show a+d<183 by omega)] using h1) (by simpa [g,h] using h2)
    · simp [g,h] at h2
  have hits : HasEdges g := by
    constructor
    intro a d hd h
    obtain ⟨t,ht,hr⟩ := legal.2 a d hd h
    have le : t*d ≤ 16*d := Nat.mul_le_mul_right d (by omega)
    refine ⟨a+t*d, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, ?_⟩
    simpa [g, (show a+t*d<183 by omega)] using hr
  have rs := assume_ok free (initial_ok g) xs
    (fun x hx => by simpa [g, allIn x hx] using seeds x hx)
  exact visit_sound free hits 31 (assumeRed xs) data [] rs kernel

end W117Pure183
#print axioms W117Pure183.numeric_excludes
