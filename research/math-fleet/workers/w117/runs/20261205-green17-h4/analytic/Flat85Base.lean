import PackedCover

/-! Two disjoint blue-forbidden progressions avoid four chosen red points in every
85-cell interval, unless three of the four already form a red arithmetic progression. -/

namespace Green17TwoRows
open Green17Packed

structure Pair where
  a : Nat
  d : Nat
  b : Nat
  e : Nat

def misses (a d x : Nat) : Bool := decide (x < a ∨ a + 16*d < x ∨ x % d ≠ a % d)

def clearBoth (p : Pair) (x : Nat) :=
  misses p.a p.d x && misses p.b p.e x

def geom (p : Pair) : Prop :=
  0 < p.d ∧ p.a+16*p.d < 85 ∧ 0 < p.e ∧ p.b+16*p.e < 85 ∧
    ∀ i j : Fin 17, p.a+i.val*p.d ≠ p.b+j.val*p.e

instance (p : Pair) : Decidable (geom p) := by unfold geom; infer_instance

def entries : List (Box × Pair) :=
  [(⟨96119, 113595, 122333, 61166⟩, ⟨68, 1, 3, 4⟩),
   (⟨122333, 61166, 96119, 113595⟩, ⟨68, 1, 1, 4⟩),
   (⟨61166, 96119, 113595, 122333⟩, ⟨68, 1, 0, 4⟩),
   (⟨113595, 122333, 61166, 96119⟩, ⟨68, 1, 2, 4⟩),
   (⟨56319, 112347, 93622, 130925⟩, ⟨68, 1, 10, 3⟩),
   (⟨112639, 93622, 56173, 130779⟩, ⟨68, 1, 11, 3⟩),
   (⟨93695, 56173, 112347, 130998⟩, ⟨68, 1, 9, 3⟩),
   (⟨131071, 511, 130560, 131071⟩, ⟨26, 1, 68, 1⟩),
   (⟨131071, 131071, 63, 131008⟩, ⟨40, 1, 68, 1⟩),
   (⟨2047, 129024, 131071, 131071⟩, ⟨11, 1, 68, 1⟩),
   (⟨43690, 87381, 131071, 43690⟩, ⟨0, 2, 51, 2⟩),
   (⟨87383, 43690, 131069, 87381⟩, ⟨3, 2, 52, 2⟩),
   (⟨131071, 43690, 87381, 87381⟩, ⟨17, 2, 52, 2⟩),
   (⟨131071, 87381, 43690, 43690⟩, ⟨18, 2, 51, 2⟩),
   (⟨131071, 112347, 93622, 56173⟩, ⟨68, 1, 19, 3⟩),
   (⟨131071, 63, 131008, 131071⟩, ⟨23, 1, 68, 1⟩),
   (⟨131071, 56173, 112347, 93622⟩, ⟨68, 1, 18, 3⟩),
   (⟨131071, 93622, 56173, 112347⟩, ⟨68, 1, 17, 3⟩),
   (⟨112347, 93622, 37449, 93622⟩, ⟨2, 3, 36, 3⟩),
   (⟨56173, 112347, 93622, 131071⟩, ⟨68, 1, 1, 3⟩),
   (⟨93622, 56173, 112347, 131071⟩, ⟨68, 1, 0, 3⟩),
   (⟨105703, 59193, 80334, 118387⟩, ⟨3, 5, 4, 5⟩),
   (⟨109931, 93018, 88790, 54965⟩, ⟨2, 5, 4, 5⟩),
   (⟨118387, 29596, 105703, 59193⟩, ⟨2, 5, 3, 5⟩),
   (⟨46509, 109931, 93018, 88790⟩, ⟨1, 5, 4, 5⟩),
   (⟨54965, 46509, 109931, 93018⟩, ⟨1, 5, 3, 5⟩),
   (⟨59193, 80334, 118387, 29596⟩, ⟨1, 5, 2, 5⟩),
   (⟨88790, 54965, 46509, 109931⟩, ⟨0, 5, 3, 5⟩),
   (⟨93018, 88790, 54965, 46509⟩, ⟨0, 5, 2, 5⟩),
   (⟨29596, 105703, 59193, 80334⟩, ⟨0, 5, 1, 5⟩)]

def boxes : List Box := entries.map Prod.fst

def valid (t : Box) (q : Pair) :=
  all17 (fun j =>
    ((!t.x.testBit j) || clearBoth q j) &&
    ((!t.y.testBit j) || clearBoth q (17+j)) &&
    ((!t.z.testBit j) || clearBoth q (34+j)) &&
    ((!t.w.testBit j) || clearBoth q (51+j)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem rowCheck0 : geom ((⟨96119, 113595, 122333, 61166⟩, ⟨68, 1, 3, 4⟩) : Box × Pair).2 ∧ valid ((⟨96119, 113595, 122333, 61166⟩, ⟨68, 1, 3, 4⟩) : Box × Pair).1 ((⟨96119, 113595, 122333, 61166⟩, ⟨68, 1, 3, 4⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck1 : geom ((⟨122333, 61166, 96119, 113595⟩, ⟨68, 1, 1, 4⟩) : Box × Pair).2 ∧ valid ((⟨122333, 61166, 96119, 113595⟩, ⟨68, 1, 1, 4⟩) : Box × Pair).1 ((⟨122333, 61166, 96119, 113595⟩, ⟨68, 1, 1, 4⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck2 : geom ((⟨61166, 96119, 113595, 122333⟩, ⟨68, 1, 0, 4⟩) : Box × Pair).2 ∧ valid ((⟨61166, 96119, 113595, 122333⟩, ⟨68, 1, 0, 4⟩) : Box × Pair).1 ((⟨61166, 96119, 113595, 122333⟩, ⟨68, 1, 0, 4⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck3 : geom ((⟨113595, 122333, 61166, 96119⟩, ⟨68, 1, 2, 4⟩) : Box × Pair).2 ∧ valid ((⟨113595, 122333, 61166, 96119⟩, ⟨68, 1, 2, 4⟩) : Box × Pair).1 ((⟨113595, 122333, 61166, 96119⟩, ⟨68, 1, 2, 4⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck4 : geom ((⟨56319, 112347, 93622, 130925⟩, ⟨68, 1, 10, 3⟩) : Box × Pair).2 ∧ valid ((⟨56319, 112347, 93622, 130925⟩, ⟨68, 1, 10, 3⟩) : Box × Pair).1 ((⟨56319, 112347, 93622, 130925⟩, ⟨68, 1, 10, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck5 : geom ((⟨112639, 93622, 56173, 130779⟩, ⟨68, 1, 11, 3⟩) : Box × Pair).2 ∧ valid ((⟨112639, 93622, 56173, 130779⟩, ⟨68, 1, 11, 3⟩) : Box × Pair).1 ((⟨112639, 93622, 56173, 130779⟩, ⟨68, 1, 11, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck6 : geom ((⟨93695, 56173, 112347, 130998⟩, ⟨68, 1, 9, 3⟩) : Box × Pair).2 ∧ valid ((⟨93695, 56173, 112347, 130998⟩, ⟨68, 1, 9, 3⟩) : Box × Pair).1 ((⟨93695, 56173, 112347, 130998⟩, ⟨68, 1, 9, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck7 : geom ((⟨131071, 511, 130560, 131071⟩, ⟨26, 1, 68, 1⟩) : Box × Pair).2 ∧ valid ((⟨131071, 511, 130560, 131071⟩, ⟨26, 1, 68, 1⟩) : Box × Pair).1 ((⟨131071, 511, 130560, 131071⟩, ⟨26, 1, 68, 1⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck8 : geom ((⟨131071, 131071, 63, 131008⟩, ⟨40, 1, 68, 1⟩) : Box × Pair).2 ∧ valid ((⟨131071, 131071, 63, 131008⟩, ⟨40, 1, 68, 1⟩) : Box × Pair).1 ((⟨131071, 131071, 63, 131008⟩, ⟨40, 1, 68, 1⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck9 : geom ((⟨2047, 129024, 131071, 131071⟩, ⟨11, 1, 68, 1⟩) : Box × Pair).2 ∧ valid ((⟨2047, 129024, 131071, 131071⟩, ⟨11, 1, 68, 1⟩) : Box × Pair).1 ((⟨2047, 129024, 131071, 131071⟩, ⟨11, 1, 68, 1⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck10 : geom ((⟨43690, 87381, 131071, 43690⟩, ⟨0, 2, 51, 2⟩) : Box × Pair).2 ∧ valid ((⟨43690, 87381, 131071, 43690⟩, ⟨0, 2, 51, 2⟩) : Box × Pair).1 ((⟨43690, 87381, 131071, 43690⟩, ⟨0, 2, 51, 2⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck11 : geom ((⟨87383, 43690, 131069, 87381⟩, ⟨3, 2, 52, 2⟩) : Box × Pair).2 ∧ valid ((⟨87383, 43690, 131069, 87381⟩, ⟨3, 2, 52, 2⟩) : Box × Pair).1 ((⟨87383, 43690, 131069, 87381⟩, ⟨3, 2, 52, 2⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck12 : geom ((⟨131071, 43690, 87381, 87381⟩, ⟨17, 2, 52, 2⟩) : Box × Pair).2 ∧ valid ((⟨131071, 43690, 87381, 87381⟩, ⟨17, 2, 52, 2⟩) : Box × Pair).1 ((⟨131071, 43690, 87381, 87381⟩, ⟨17, 2, 52, 2⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck13 : geom ((⟨131071, 87381, 43690, 43690⟩, ⟨18, 2, 51, 2⟩) : Box × Pair).2 ∧ valid ((⟨131071, 87381, 43690, 43690⟩, ⟨18, 2, 51, 2⟩) : Box × Pair).1 ((⟨131071, 87381, 43690, 43690⟩, ⟨18, 2, 51, 2⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck14 : geom ((⟨131071, 112347, 93622, 56173⟩, ⟨68, 1, 19, 3⟩) : Box × Pair).2 ∧ valid ((⟨131071, 112347, 93622, 56173⟩, ⟨68, 1, 19, 3⟩) : Box × Pair).1 ((⟨131071, 112347, 93622, 56173⟩, ⟨68, 1, 19, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck15 : geom ((⟨131071, 63, 131008, 131071⟩, ⟨23, 1, 68, 1⟩) : Box × Pair).2 ∧ valid ((⟨131071, 63, 131008, 131071⟩, ⟨23, 1, 68, 1⟩) : Box × Pair).1 ((⟨131071, 63, 131008, 131071⟩, ⟨23, 1, 68, 1⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck16 : geom ((⟨131071, 56173, 112347, 93622⟩, ⟨68, 1, 18, 3⟩) : Box × Pair).2 ∧ valid ((⟨131071, 56173, 112347, 93622⟩, ⟨68, 1, 18, 3⟩) : Box × Pair).1 ((⟨131071, 56173, 112347, 93622⟩, ⟨68, 1, 18, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck17 : geom ((⟨131071, 93622, 56173, 112347⟩, ⟨68, 1, 17, 3⟩) : Box × Pair).2 ∧ valid ((⟨131071, 93622, 56173, 112347⟩, ⟨68, 1, 17, 3⟩) : Box × Pair).1 ((⟨131071, 93622, 56173, 112347⟩, ⟨68, 1, 17, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck18 : geom ((⟨112347, 93622, 37449, 93622⟩, ⟨2, 3, 36, 3⟩) : Box × Pair).2 ∧ valid ((⟨112347, 93622, 37449, 93622⟩, ⟨2, 3, 36, 3⟩) : Box × Pair).1 ((⟨112347, 93622, 37449, 93622⟩, ⟨2, 3, 36, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck19 : geom ((⟨56173, 112347, 93622, 131071⟩, ⟨68, 1, 1, 3⟩) : Box × Pair).2 ∧ valid ((⟨56173, 112347, 93622, 131071⟩, ⟨68, 1, 1, 3⟩) : Box × Pair).1 ((⟨56173, 112347, 93622, 131071⟩, ⟨68, 1, 1, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck20 : geom ((⟨93622, 56173, 112347, 131071⟩, ⟨68, 1, 0, 3⟩) : Box × Pair).2 ∧ valid ((⟨93622, 56173, 112347, 131071⟩, ⟨68, 1, 0, 3⟩) : Box × Pair).1 ((⟨93622, 56173, 112347, 131071⟩, ⟨68, 1, 0, 3⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck21 : geom ((⟨105703, 59193, 80334, 118387⟩, ⟨3, 5, 4, 5⟩) : Box × Pair).2 ∧ valid ((⟨105703, 59193, 80334, 118387⟩, ⟨3, 5, 4, 5⟩) : Box × Pair).1 ((⟨105703, 59193, 80334, 118387⟩, ⟨3, 5, 4, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck22 : geom ((⟨109931, 93018, 88790, 54965⟩, ⟨2, 5, 4, 5⟩) : Box × Pair).2 ∧ valid ((⟨109931, 93018, 88790, 54965⟩, ⟨2, 5, 4, 5⟩) : Box × Pair).1 ((⟨109931, 93018, 88790, 54965⟩, ⟨2, 5, 4, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck23 : geom ((⟨118387, 29596, 105703, 59193⟩, ⟨2, 5, 3, 5⟩) : Box × Pair).2 ∧ valid ((⟨118387, 29596, 105703, 59193⟩, ⟨2, 5, 3, 5⟩) : Box × Pair).1 ((⟨118387, 29596, 105703, 59193⟩, ⟨2, 5, 3, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck24 : geom ((⟨46509, 109931, 93018, 88790⟩, ⟨1, 5, 4, 5⟩) : Box × Pair).2 ∧ valid ((⟨46509, 109931, 93018, 88790⟩, ⟨1, 5, 4, 5⟩) : Box × Pair).1 ((⟨46509, 109931, 93018, 88790⟩, ⟨1, 5, 4, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck25 : geom ((⟨54965, 46509, 109931, 93018⟩, ⟨1, 5, 3, 5⟩) : Box × Pair).2 ∧ valid ((⟨54965, 46509, 109931, 93018⟩, ⟨1, 5, 3, 5⟩) : Box × Pair).1 ((⟨54965, 46509, 109931, 93018⟩, ⟨1, 5, 3, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck26 : geom ((⟨59193, 80334, 118387, 29596⟩, ⟨1, 5, 2, 5⟩) : Box × Pair).2 ∧ valid ((⟨59193, 80334, 118387, 29596⟩, ⟨1, 5, 2, 5⟩) : Box × Pair).1 ((⟨59193, 80334, 118387, 29596⟩, ⟨1, 5, 2, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck27 : geom ((⟨88790, 54965, 46509, 109931⟩, ⟨0, 5, 3, 5⟩) : Box × Pair).2 ∧ valid ((⟨88790, 54965, 46509, 109931⟩, ⟨0, 5, 3, 5⟩) : Box × Pair).1 ((⟨88790, 54965, 46509, 109931⟩, ⟨0, 5, 3, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck28 : geom ((⟨93018, 88790, 54965, 46509⟩, ⟨0, 5, 2, 5⟩) : Box × Pair).2 ∧ valid ((⟨93018, 88790, 54965, 46509⟩, ⟨0, 5, 2, 5⟩) : Box × Pair).1 ((⟨93018, 88790, 54965, 46509⟩, ⟨0, 5, 2, 5⟩) : Box × Pair).2 = true := by decide +kernel

private theorem rowCheck29 : geom ((⟨29596, 105703, 59193, 80334⟩, ⟨0, 5, 1, 5⟩) : Box × Pair).2 ∧ valid ((⟨29596, 105703, 59193, 80334⟩, ⟨0, 5, 1, 5⟩) : Box × Pair).1 ((⟨29596, 105703, 59193, 80334⟩, ⟨0, 5, 1, 5⟩) : Box × Pair).2 = true := by decide +kernel


theorem entries_checked (v : Box × Pair) (hv : v ∈ entries) : geom v.2 ∧ valid v.1 v.2 = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst v
  · exact rowCheck0
  · exact rowCheck1
  · exact rowCheck2
  · exact rowCheck3
  · exact rowCheck4
  · exact rowCheck5
  · exact rowCheck6
  · exact rowCheck7
  · exact rowCheck8
  · exact rowCheck9
  · exact rowCheck10
  · exact rowCheck11
  · exact rowCheck12
  · exact rowCheck13
  · exact rowCheck14
  · exact rowCheck15
  · exact rowCheck16
  · exact rowCheck17
  · exact rowCheck18
  · exact rowCheck19
  · exact rowCheck20
  · exact rowCheck21
  · exact rowCheck22
  · exact rowCheck23
  · exact rowCheck24
  · exact rowCheck25
  · exact rowCheck26
  · exact rowCheck27
  · exact rowCheck28
  · exact rowCheck29

def eqAt (a b c : Nat) := decide (triple a b c ||| covers boxes a b c = 131071)

theorem all17_of_fin {f : Nat → Bool} (h : ∀ n : Fin 17, f n.val = true) : all17 f = true := by
  apply List.all_eq_true.mpr
  intro n hn
  exact h ⟨n, List.mem_range.mp hn⟩

theorem enumerate {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) (h12 : p 12) (h13 : p 13) (h14 : p 14) (h15 : p 15) (h16 : p 16) (k : Fin 17) : p k.val := by
  obtain ⟨k, hk⟩ := k
  have cs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases cs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k <;> assumption

end Green17TwoRows
