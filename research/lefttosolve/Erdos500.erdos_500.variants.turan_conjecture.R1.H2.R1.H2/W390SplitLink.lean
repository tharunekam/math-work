import Mathlib.Tactic

/-! A six-vertex split graph that cannot be the link of a clean triple system.
The seven slots are the pivot 0, clique vertices 1,2,3,4, and nonadjacent
vertices 5,6. The last two have disjoint two-vertex neighborhoods in the clique.
Every access to a triple uses its three indices in increasing order. -/

namespace W390SplitLink

abbrev Faces := Fin 7 → Fin 7 → Fin 7 → Fin 2

def sumFour (e : Faces) (i j k l : Fin 7) : ℕ :=
  (e i j k : ℕ) + e i j l + e i k l + e j k l

def Legal (n : ℕ) : Prop := n ≠ 1 ∧ n ≠ 4

def LocallyClean (e : Faces) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → Legal (sumFour e i j k l)

/-- Applied only to strictly increasing, nonzero indices. -/
def splitBit (i j : Fin 7) : ℕ :=
  if j ≤ 4 then 1 else if j = 5 ∧ i ≤ 2 then 1
    else if j = 6 ∧ 3 ≤ i ∧ i ≤ 4 then 1 else 0

def HasSplitLink (e : Faces) : Prop :=
  ∀ i j, 0 < i → i < j → (e 0 i j : ℕ) = splitBit i j

/-- Zero or three present pivot faces force absence of the opposite face.
One present pivot face forces its presence. -/
private theorem forced {e : Faces} (hc : LocallyClean e) (hL : HasSplitLink e)
    (i j k : Fin 7) (n : ℕ) (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hn : splitBit i j + splitBit i k + splitBit j k = n)
    (hd : n = 0 ∨ n = 1 ∨ n = 3) :
    (e i j k : ℕ) = if n = 1 then 1 else 0 := by
  have h := hc 0 i j k hi hij hjk
  unfold Legal sumFour at h
  rw [hL i j hi hij, hL i k hi (lt_trans hij hjk),
    hL j k (lt_trans hi hij) hjk, hn] at h
  have hbit := (e i j k).isLt
  rcases hd with rfl | rfl | rfl <;> simp <;> omega

/-- In the link of a clean triple system, the six-vertex split graph specified
above is forbidden. The two rows of unknown faces give a full column and a full
row, whose intersection would create a tetrahedron. -/
theorem split_link_forbidden {e : Faces} (hc : LocallyClean e) (hL : HasSplitLink e) : False := by
  have f123 : (e 1 2 3 : ℕ) = 0 :=
    forced hc hL 1 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f124 : (e 1 2 4 : ℕ) = 0 :=
    forced hc hL 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f125 : (e 1 2 5 : ℕ) = 0 :=
    forced hc hL 1 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f126 : (e 1 2 6 : ℕ) = 1 :=
    forced hc hL 1 2 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f134 : (e 1 3 4 : ℕ) = 0 :=
    forced hc hL 1 3 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f156 : (e 1 5 6 : ℕ) = 1 :=
    forced hc hL 1 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f234 : (e 2 3 4 : ℕ) = 0 :=
    forced hc hL 2 3 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f256 : (e 2 5 6 : ℕ) = 1 :=
    forced hc hL 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f345 : (e 3 4 5 : ℕ) = 1 :=
    forced hc hL 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f346 : (e 3 4 6 : ℕ) = 0 :=
    forced hc hL 3 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f356 : (e 3 5 6 : ℕ) = 1 :=
    forced hc hL 3 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f456 : (e 4 5 6 : ℕ) = 1 :=
    forced hc hL 4 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have eq135 : (e 1 3 5 : ℕ) = e 2 3 5 := by
    have h := hc 1 2 3 5 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f123, f125] at h
    have b135 := (e 1 3 5).isLt
    have b235 := (e 2 3 5).isLt
    omega
  have eq145 : (e 1 4 5 : ℕ) = e 2 4 5 := by
    have h := hc 1 2 4 5 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f124, f125] at h
    have b145 := (e 1 4 5).isLt
    have b245 := (e 2 4 5).isLt
    omega
  have eq136 : (e 1 3 6 : ℕ) = e 1 4 6 := by
    have h := hc 1 3 4 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f134, f346] at h
    have b136 := (e 1 3 6).isLt
    have b146 := (e 1 4 6).isLt
    omega
  have eq236 : (e 2 3 6 : ℕ) = e 2 4 6 := by
    have h := hc 2 3 4 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f234, f346] at h
    have b236 := (e 2 3 6).isLt
    have b246 := (e 2 4 6).isLt
    omega
  have pos135 : (e 1 3 5 : ℕ) = 1 ∨ (e 1 4 5 : ℕ) = 1 := by
    have h := hc 1 3 4 5 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f134, f345] at h
    have b135 := (e 1 3 5).isLt
    have b145 := (e 1 4 5).isLt
    omega
  have pos136 : (e 1 3 6 : ℕ) = 1 ∨ (e 2 3 6 : ℕ) = 1 := by
    have h := hc 1 2 3 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f123, f126] at h
    have b136 := (e 1 3 6).isLt
    have b236 := (e 2 3 6).isLt
    omega
  have no13 : (e 1 3 5 : ℕ) + e 1 3 6 ≠ 2 := by
    have h := hc 1 3 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f156, f356] at h
    omega
  have no14 : (e 1 4 5 : ℕ) + e 1 4 6 ≠ 2 := by
    have h := hc 1 4 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f156, f456] at h
    omega
  have no23 : (e 2 3 5 : ℕ) + e 2 3 6 ≠ 2 := by
    have h := hc 2 3 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f256, f356] at h
    omega
  have no24 : (e 2 4 5 : ℕ) + e 2 4 6 ≠ 2 := by
    have h := hc 2 4 5 6 (by decide) (by decide) (by decide)
    simp only [sumFour, Legal, f256, f456] at h
    omega
  omega

end W390SplitLink
