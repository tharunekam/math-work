import ClassifierPetersenChart

/-!
# From split sheet coordinates to the eighteen mate tuples

For the split cover there is no search over pairings: an automatic
length-three path between different ranks of the same color excludes
any same-sheet mate, and the square axiom excludes each commuting pair
of transports. The finite rank classification then applies directly.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

def SplitAt (c : Chart) (v : VoltageMap) : Prop :=
  ∀ a r, v (leftLabel c a r) (rightLabel c a r) = 0

def Mated (R : Matrix35) (p : LiftMap) (f : Color → Rank3 → Rank3) : Prop :=
  ∀ a r, linked R (p a r 0) (p a (f a r) 1)

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap} {f : Color → Rank3 → Rank3}

theorem distinct_colors (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    {a b : Color} (hab : a ≠ b) (r s : Rank3) (i j : Sheet) :
    p a r i ≠ p b s j := by
  intro he
  have hx := coordinate_group h hs hc hl hp a r i
  rw [he] at hx
  exact Finset.disjoint_left.mp (groups_disjoint hs (chart_mem hc a)
    (chart_mem hc b) (c.injective.ne hab)) hx (coordinate_group h hs hc hl hp b s j)

theorem split_incidents (hp : Coordinates R c l v p) (hv : SplitAt c v)
    (a : Color) (r : Rank3) (i : Sheet) :
    R (p a r i) (l (leftLabel c a r) i) = true ∧
    R (p a r i) (l (rightLabel c a r) i) = true := by
  have edges := hp a r i
  rw [hv a r, add_zero] at edges
  exact edges

theorem transport_link (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) {a b : Color} (hab : a ≠ b) (r : Rank3) (i : Sheet) :
    linked R (p a r i) (p b (transport a b r) i) := by
  refine ⟨distinct_colors h hs hc hl hp hab _ _ _ _, ?_⟩
  obtain ⟨xa, xb⟩ := split_incidents hp hv a r i
  obtain ⟨ya, yb⟩ := split_incidents hp hv b (transport a b r) i
  unfold leftLabel at xa ya
  unfold rightLabel at xb yb
  rcases transport_adjacent a b hab r with e | e | e | e
  · rw [e] at xa
    exact ⟨_, xa, ya⟩
  · rw [e] at xa
    exact ⟨_, xa, yb⟩
  · rw [e] at xb
    exact ⟨_, xb, ya⟩
  · rw [e] at xb
    exact ⟨_, xb, yb⟩

set_option maxHeartbeats 1000000 in
theorem three_steps : ∀ (a : Color) (r s : Rank3), r ≠ s →
    ∃ b d, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
    transport d a (transport b d (transport a b r)) = s := by
  decide +kernel

theorem rev_link {x y : Vertex35} (e : linked R x y) : linked R y x := by
  obtain ⟨hne, l, hx, hy⟩ := e
  exact ⟨hne.symm, l, hy, hx⟩

theorem same_sheet_forbidden (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (a : Color) (r s : Rank3) (i : Sheet) :
    ¬ linked R (p a r i) (p a s i) := by
  intro he
  have hrs : r ≠ s := by
    intro eq
    subst s
    exact he.1 rfl
  obtain ⟨b, d, hab, hbd, had, eq⟩ := three_steps a r s hrs
  have e1 := transport_link h hs hc hl hp hv hab r i
  have e2 := transport_link h hs hc hl hp hv hbd (transport a b r) i
  have e3 := transport_link h hs hc hl hp hv had.symm (transport b d (transport a b r)) i
  rw [eq] at e3
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp had _ _ _ _) e1 (rev_link e2) he e3)

theorem choose_mates (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) : ∃ f, Mated R p f := by
  have ex (a : Color) (r : Rank3) : ∃ s, linked R (p a r 0) (p a s 1) := by
    obtain ⟨y, ⟨hy, he⟩, _⟩ :=
      unique_mate h (coordinate_group h hs hc hl hp a r 0)
    rw [← coordinate_range h hs hc hl hp a] at hy
    obtain ⟨⟨s, i⟩, _, eq⟩ := mem_image.mp hy
    change p a s i = y at eq
    subst y
    rcases sheet_cases i with rfl | rfl
    · exact (same_sheet_forbidden h hs hc hl hp hv a r s 0 he).elim
    · exact ⟨s, he⟩
  choose f hf using ex
  exact ⟨f, hf⟩

theorem mate_injective (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hf : Mated R p f) (a : Color) : Function.Injective (f a) := by
  intro r s eq
  have mate := unique_mate h (coordinate_group h hs hc hl hp a (f a s) 1)
  have hr := hf a r
  rw [eq] at hr
  have same : p a r 0 = p a s 0 :=
    mate.unique ⟨coordinate_group h hs hc hl hp a r 0, rev_link hr⟩
      ⟨coordinate_group h hs hc hl hp a s 0, rev_link (hf a s)⟩
  have pairEq : ((r, 0) : Rank3 × Sheet) = (s, 0) :=
    coordinate_injective h hs hc hl hp a same
  exact congrArg Prod.fst pairEq

theorem no_commuting_square (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hf : Mated R p f) (a b : Color) (hab : a ≠ b) (r : Rank3) :
    f b (transport a b r) ≠ transport a b (f a r) := by
  intro he
  have front := transport_link h hs hc hl hp hv hab r 0
  have back := transport_link h hs hc hl hp hv hab (f a r) 1
  rw [← he] at back
  have nb := hf b (transport a b r)
  have na := hf a r
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp hab _ _ _ _)
      front (rev_link nb) na (rev_link back))

/-- Every split geometry has one of the eighteen explicit match systems.
The first sheet of each color is matched to the rank `act sign (r a) x`
on the other sheet. -/
theorem classify_split (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) :
    ∃ (sign : Bool) (r : Color → Rank3),
      [r 0, r 1, r 2, r 3, r 4] ∈ assignments sign ∧
      ∀ a x, linked R (p a x 0) (p a (act sign (r a) x) 1) := by
  obtain ⟨f, hf⟩ := choose_mates h hs hc hl hp hv
  obtain ⟨sign, r, shape, hlist⟩ :=
    Cage70.PetersenMates.classify f (mate_injective h hs hc hl hp hf)
      (no_commuting_square h hs hc hl hp hv hf)
  refine ⟨sign, r, hlist, ?_⟩
  intro a x
  rw [← shape a x]
  exact hf a x

end Cage70.Petersen

#print axioms Cage70.Petersen.transport_link
#print axioms Cage70.Petersen.same_sheet_forbidden
#print axioms Cage70.Petersen.choose_mates
#print axioms Cage70.Petersen.mate_injective
#print axioms Cage70.Petersen.no_commuting_square
#print axioms Cage70.Petersen.classify_split
