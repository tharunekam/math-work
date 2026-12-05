import PackedCover

namespace Green17FourBlocks

def rows : List (Nat × Nat) :=
  [(8, 4), (6, 4), (39, 2), (5, 2), (23, 3), (24, 3), (22, 3), (17, 2), (18, 2), (40, 2), (28, 1), (11, 1), (1, 4), (3, 4), (45, 1), (56, 1), (15, 1), (32, 1)]

def misses (a d x : Nat) : Bool :=
  decide (x < a ∨ a + 16*d < x ∨ x % d ≠ a % d)

def hasTriple (x y z w : Nat) : Bool :=
  decide (x+z = 2*y ∨ x+w = 2*y ∨ x+w = 2*z ∨ y+w = 2*z)

def good (x b c e : Nat) : Bool :=
  let y := 17 + b
  let z := 34 + c
  let w := 51 + e
  hasTriple x y z w ||
    rows.any (fun h => misses h.1 h.2 x && misses h.1 h.2 y &&
      misses h.1 h.2 z && misses h.1 h.2 w)

open Green17Packed

def entries : List (Box × (Nat × Nat)) :=
  [(⟨61183, 96119, 113595, 122333⟩, (8, 4)),
   (⟨113599, 122333, 61166, 96119⟩, (6, 4)),
   (⟨131071, 131071, 87391, 43690⟩, (39, 2)),
   (⟨87391, 43690, 131061, 131071⟩, (5, 2)),
   (⟨131071, 93631, 56173, 112347⟩, (23, 3)),
   (⟨131071, 56191, 112347, 93622⟩, (24, 3)),
   (⟨131071, 112351, 93622, 56173⟩, (22, 3)),
   (⟨131071, 43690, 87381, 131071⟩, (17, 2)),
   (⟨131071, 87381, 43690, 131071⟩, (18, 2)),
   (⟨131071, 131071, 43711, 87381⟩, (40, 2)),
   (⟨131071, 2047, 129024, 131071⟩, (28, 1)),
   (⟨2047, 129024, 131071, 131071⟩, (11, 1)),
   (⟨122333, 61166, 96119, 113595⟩, (1, 4)),
   (⟨96119, 113595, 122333, 61166⟩, (3, 4)),
   (⟨131071, 131071, 2047, 129024⟩, (45, 1)),
   (⟨131071, 131071, 131071, 31⟩, (56, 1)),
   (⟨32767, 98304, 131071, 131071⟩, (15, 1)),
   (⟨131071, 32767, 98304, 131071⟩, (32, 1))]

def boxes : List Box := entries.map Prod.fst

def valid (t : Box) (q : Nat × Nat) :=
  all17 (fun j =>
    ((!t.x.testBit j) || misses q.1 q.2 j) &&
    ((!t.y.testBit j) || misses q.1 q.2 (17+j)) &&
    ((!t.z.testBit j) || misses q.1 q.2 (34+j)) &&
    ((!t.w.testBit j) || misses q.1 q.2 (51+j)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem entries_checked : ∀ v ∈ entries, v.2 ∈ rows ∧ valid v.1 v.2 = true := by decide +kernel

def eqAt (a b c : Nat) := decide (triple a b c ||| covers boxes a b c = 131071)

theorem all17_of_fin {f : Nat → Bool} (h : ∀ n : Fin 17, f n.val = true) : all17 f = true := by
  apply List.all_eq_true.mpr
  intro n hn
  exact h ⟨n, List.mem_range.mp hn⟩

theorem enumerate {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) (h12 : p 12) (h13 : p 13) (h14 : p 14) (h15 : p 15) (h16 : p 16) (k : Fin 17) : p k.val := by
  obtain ⟨k, hk⟩ := k
  have cs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases cs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k <;> assumption

end Green17FourBlocks
