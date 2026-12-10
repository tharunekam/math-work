import ClassifierPetersenSplit

/-!
# Sheet shifts along paths of same-sheet intersections

Any pair of mates of different ranks rules out a length-three path
between those lifts. Two such paths from a common start must therefore
arrive on the same sheet. Adjacent base edges cannot both be forced to
pair their twin lifts.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

abbrev EdgeBits := Color → Rank3 → Sheet

def chartBits (c : Chart) (v : VoltageMap) : EdgeBits :=
  fun a r => v (leftLabel c a r) (rightLabel c a r)

def transit (w : EdgeBits) (a b : Color) (r : Rank3) : Sheet :=
  let s := transport a b r
  if firstPair a r = firstPair b s then 0
  else if firstPair a r = secondPair b s then w b s
  else if secondPair a r = firstPair b s then w a r
  else w a r + w b s

def route (w : EdgeBits) (a b d : Color) (r : Rank3) : Sheet :=
  transit w a b r + transit w b d (transport a b r) +
  transit w d a (transport b d (transport a b r))

def Landing (a b d : Color) (r s : Rank3) : Prop :=
  a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ transport d a (transport b d (transport a b r)) = s

def MeetsMate (R : Matrix35) (p : LiftMap) (a : Color) (r s : Rank3) : Prop :=
  ∃ i j, linked R (p a r i) (p a s j)

def Coherent (w : EdgeBits) (a : Color) (r s : Rank3) : Prop :=
  ∀ b d u t, Landing a b d r s → Landing a u t r s →
    route w a b d r = route w a u t r

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap} {a b d : Color} {r s : Rank3}

theorem add_twice : ∀ i j : Sheet, i + j + j = i := by decide

theorem transit_link (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hab : a ≠ b) (r : Rank3) (i : Sheet) :
    linked R (p a r i) (p b (transport a b r) (i + transit (chartBits c v) a b r)) := by
  refine ⟨distinct_colors h hs hc hl hp hab _ _ _ _, ?_⟩
  let s := transport a b r
  let j := i + transit (chartBits c v) a b r
  change ∃ z, R (p a r i) z = true ∧ R (p b s j) z = true
  have hj : j = i + (if firstPair a r = firstPair b s then 0
      else if firstPair a r = secondPair b s then chartBits c v b s
      else if secondPair a r = firstPair b s then chartBits c v a r
      else chartBits c v a r + chartBits c v b s) := rfl
  have x := hp a r i
  have y := hp b s j
  change R (p a r i) (l (leftLabel c a r) i) = true ∧
    R (p a r i) (l (rightLabel c a r) (i + chartBits c v a r)) = true at x
  change R (p b s j) (l (leftLabel c b s) j) = true ∧
    R (p b s j) (l (rightLabel c b s) (j + chartBits c v b s)) = true at y
  obtain ⟨xa, xb⟩ := x
  obtain ⟨ya, yb⟩ := y
  unfold leftLabel at xa ya
  unfold rightLabel at xb yb
  by_cases e1 : firstPair a r = firstPair b s
  · have eq : i = j := by
      rw [hj, if_pos e1, add_zero]
    rw [e1] at xa
    exact ⟨_, xa, by rw [eq]; exact ya⟩
  by_cases e2 : firstPair a r = secondPair b s
  · have eq : i = j + chartBits c v b s := by
      rw [hj, if_neg e1, if_pos e2, add_twice]
    rw [e2] at xa
    exact ⟨_, xa, by rw [eq]; exact yb⟩
  by_cases e3 : secondPair a r = firstPair b s
  · have eq : i + chartBits c v a r = j := by
      rw [hj, if_neg e1, if_neg e2, if_pos e3]
    rw [e3] at xb
    exact ⟨_, xb, by rw [eq]; exact ya⟩
  have e4 : secondPair a r = secondPair b s :=
    (((transport_adjacent a b hab r).resolve_left e1).resolve_left e2).resolve_left e3
  have eq : i + chartBits c v a r = j + chartBits c v b s := by
    rw [hj, if_neg e1, if_neg e2, if_neg e3, ← add_assoc, add_twice]
  rw [e4] at xb
  exact ⟨_, xb, by rw [eq]; exact yb⟩

theorem route_excluded (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (land : Landing a b d r s) (i : Sheet) :
    ¬ linked R (p a r i) (p a s (i + route (chartBits c v) a b d r)) := by
  intro he
  obtain ⟨hab, hbd, had, hfinal⟩ := land
  let w := chartBits c v
  let x := transport a b r
  let y := transport b d x
  let j := i + transit w a b r
  let k := j + transit w b d x
  have e1 := transit_link h hs hc hl hp hab r i
  have e2 := transit_link h hs hc hl hp hbd x j
  have e3 := transit_link h hs hc hl hp had.symm y k
  have stop : transport d a y = s := hfinal
  have shift : k + transit w d a y = i + route w a b d r := by
    dsimp only [k, j, route, y, x]
    simp only [add_assoc]
  change linked R (p d y k) (p a (transport d a y) (k + transit w d a y)) at e3
  rw [stop, shift] at e3
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp had _ _ _ _) e1 (rev_link e2) he e3)

theorem mate_coherent (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hm : MeetsMate R p a r s) : Coherent (chartBits c v) a r s := by
  obtain ⟨i, j, he⟩ := hm
  have miss (b d : Color) (ht : Landing a b d r s) :
      j ≠ i + route (chartBits c v) a b d r := by
    intro eq
    apply route_excluded h hs hc hl hp ht i
    rw [← eq]
    exact he
  have aux : ∀ i j x y : Sheet, j ≠ i + x → j ≠ i + y → x = y := by decide
  intro b d u t one two
  exact aux i j _ _ (miss b d one) (miss u t two)

def ForcedTwin (w : EdgeBits) (a : Color) (r : Rank3) : Prop :=
  ∀ s, r ≠ s → ¬ Coherent w a r s

theorem forced_mate (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (forced : ForcedTwin (chartBits c v) a r) (i : Sheet) :
    linked R (p a r i) (p a r (i + 1)) := by
  obtain ⟨y, ⟨hy, he⟩, _⟩ := unique_mate h (coordinate_group h hs hc hl hp a r i)
  rw [← coordinate_range h hs hc hl hp a] at hy
  obtain ⟨⟨s, j⟩, _, eq⟩ := mem_image.mp hy
  change p a s j = y at eq
  subst y
  have hrs : r = s := by
    by_contra ne
    exact forced s ne (mate_coherent h hs hc hl hp ⟨i, j, he⟩)
  subst s
  have ne : i ≠ j := by
    intro eq
    subst j
    exact he.1 rfl
  have aux : ∀ i j : Sheet, i ≠ j → j = i + 1 := by decide
  rw [← aux i j ne]
  exact he

theorem no_adjacent_forced (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hab : a ≠ b) (x : ForcedTwin (chartBits c v) a r)
    (y : ForcedTwin (chartBits c v) b (transport a b r)) : False := by
  have front := transit_link h hs hc hl hp hab r 0
  have back := transit_link h hs hc hl hp hab r 1
  rw [zero_add] at front
  rw [add_comm (1 : Sheet)] at back
  have mate1 := forced_mate h hs hc hl hp x 0
  rw [zero_add] at mate1
  have mate2 := forced_mate h hs hc hl hp y (transit (chartBits c v) a b r)
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp hab _ _ _ _)
      front (rev_link mate2) mate1 (rev_link back))

end Cage70.Petersen

#print axioms Cage70.Petersen.transit_link
#print axioms Cage70.Petersen.route_excluded
#print axioms Cage70.Petersen.mate_coherent
#print axioms Cage70.Petersen.forced_mate
#print axioms Cage70.Petersen.no_adjacent_forced
