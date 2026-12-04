import Mathlib

set_option warningAsError true

namespace A214294.EdgeHoles

abbrev Cell := ℤ × ℤ

/-- The elbow and two signed coordinate directions of a V-pentomino. -/
structure V where
  x : ℤ
  y : ℤ
  sx : ℤ
  sy : ℤ
  sx_sign : sx = -1 ∨ sx = 1
  sy_sign : sy = -1 ∨ sy = 1

def V.cells (p : V) : Set Cell :=
  {c | c = (p.x, p.y) ∨
       c = (p.x + p.sx, p.y) ∨ c = (p.x + 2 * p.sx, p.y) ∨
       c = (p.x, p.y + p.sy) ∨ c = (p.x, p.y + 2 * p.sy)}

/-- The interior of the old board is above its straight edge at y = 0. -/
def IsolatedEdgeHole (s : Set Cell) (h : ℤ) : Prop :=
  (h, 0) ∈ s ∧ (h - 1, 0) ∉ s ∧ (h + 1, 0) ∉ s ∧ (h, 1) ∉ s

/-- The candidate with terminal tip at (h,0) and tangential direction d. -/
def outwardTip (h d : ℤ) : Set Cell :=
  {c | c = (h, 0) ∨ c = (h, -1) ∨ c = (h, -2) ∨
       c = (h + d, -2) ∨ c = (h + 2 * d, -2)}

theorem forced_elbow {p : V} {h : ℤ} (hi : IsolatedEdgeHole p.cells h) :
    p.x = h ∧ p.y = -2 ∧ p.sy = 1 := by
  rcases p with ⟨x, y, sx, sy, hsx, hsy⟩
  rcases hi with ⟨hit, hleft, hright, hin⟩
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    simp only [V.cells, Set.mem_ofPred_eq, Prod.mk.injEq] at hit hleft hright hin ⊢ <;>
    rcases hit with hit | hit | hit | hit | hit <;>
    rcases hit with ⟨hx, hy⟩ <;>
    first | omega | exact ⟨by omega, by omega, trivial⟩

theorem isolated_shape {p : V} {h : ℤ} (hi : IsolatedEdgeHole p.cells h) :
    p.cells = outwardTip h p.sx := by
  obtain ⟨hx, hy, hsy⟩ := forced_elbow hi
  ext c
  simp only [V.cells, outwardTip, Set.mem_ofPred_eq, hx, hy, hsy]
  norm_num
  tauto

theorem isolated_shape_cases {p : V} {h : ℤ} (hi : IsolatedEdgeHole p.cells h) :
    p.cells = outwardTip h (-1) ∨ p.cells = outwardTip h 1 := by
  rcases p.sx_sign with hneg | hpos
  · exact Or.inl (by simpa only [hneg] using isolated_shape hi)
  · exact Or.inr (by simpa only [hpos] using isolated_shape hi)

private theorem elbow_mem (h d : ℤ) : (h, -2) ∈ outwardTip h d :=
  Or.inr (Or.inr (Or.inl rfl))

private theorem tangential_end_mem (h d : ℤ) :
    (h + 2 * d, -2) ∈ outwardTip h d :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- The middle tangential endpoint meets the elbow of a specified neighbor. -/
theorem three_tips_overlap (h left mid right : ℤ) (hm : mid = -1 ∨ mid = 1) :
    ((h, -2) ∈ outwardTip h left ∧ (h, -2) ∈ outwardTip (h + 2) mid) ∨
    ((h + 4, -2) ∈ outwardTip (h + 2) mid ∧
      (h + 4, -2) ∈ outwardTip (h + 4) right) := by
  rcases hm with rfl | rfl
  · left
    refine ⟨elbow_mem h left, ?_⟩
    have heq : h + 2 + 2 * (-1 : ℤ) = h := by ring
    simpa only [heq] using tangential_end_mem (h + 2) (-1)
  · right
    refine ⟨?_, elbow_mem (h + 4) right⟩
    have heq : h + 2 + 2 * (1 : ℤ) = h + 4 := by ring
    simpa only [heq] using tangential_end_mem (h + 2) 1

/-- Three V's preserving the three old neighbors at h, h+2, h+4 cannot
even have both adjacent pairs disjoint. -/
theorem no_three_isolated_disjoint (h : ℤ) (a b c : V)
    (ha : IsolatedEdgeHole a.cells h)
    (hb : IsolatedEdgeHole b.cells (h + 2))
    (hc : IsolatedEdgeHole c.cells (h + 4)) :
    ¬ (Disjoint a.cells b.cells ∧ Disjoint b.cells c.cells) := by
  intro ⟨hab, hbc⟩
  rw [isolated_shape ha, isolated_shape hb] at hab
  rw [isolated_shape hb, isolated_shape hc] at hbc
  rcases three_tips_overlap h a.sx b.sx c.sx b.sx_sign with ⟨hl, hm⟩ | ⟨hm, hr⟩
  · exact Set.disjoint_left.mp hab hl hm
  · exact Set.disjoint_left.mp hbc hm hr

end A214294.EdgeHoles

namespace A214294.EdgeHoles

/-- The three neighbors on the old side of the straight edge already contain tiles. -/
def neighborsOccupied (old : Set Cell) (h : ℤ) : Prop :=
  (h - 1, 0) ∈ old ∧ (h + 1, 0) ∈ old ∧ (h, 1) ∈ old

/-- Membership in the union of all cells of the proposed new tiles. -/
def coveredBy (tiles : Set V) (c : Cell) : Prop :=
  ∃ p ∈ tiles, c ∈ p.cells

private theorem isolated_of_preserving {old : Set Cell} {p : V} {h : ℤ}
    (hn : neighborsOccupied old h) (hdis : Disjoint p.cells old)
    (hcover : (h, 0) ∈ p.cells) : IsolatedEdgeHole p.cells h := by
  rcases hn with ⟨hl, hr, hu⟩
  exact ⟨hcover, fun hx => Set.disjoint_left.mp hdis hx hl,
    fun hx => Set.disjoint_left.mp hdis hx hr,
    fun hx => Set.disjoint_left.mp hdis hx hu⟩

private theorem distinct_at_isolated_holes {p q : V} {u v : ℤ}
    (hp : IsolatedEdgeHole p.cells u) (hq : IsolatedEdgeHole q.cells v)
    (huv : u ≠ v) : p ≠ q := by
  intro heq
  apply huv
  calc
    u = p.x := (forced_elbow hp).1.symm
    _ = q.x := congrArg V.x heq
    _ = v := (forced_elbow hq).1

/-- A family of mutually disjoint new V's that preserves the old occupied cells
cannot fill all three isolated straight-edge holes at h, h+2, h+4. -/
theorem retained_extension_cannot_cover_three
    (old : Set Cell) (tiles : Set V) (h : ℤ)
    (hpair : tiles.PairwiseDisjoint V.cells)
    (hpres : ∀ p ∈ tiles, Disjoint p.cells old)
    (hn₀ : neighborsOccupied old h)
    (hn₂ : neighborsOccupied old (h + 2))
    (hn₄ : neighborsOccupied old (h + 4)) :
    ¬ (coveredBy tiles (h, 0) ∧ coveredBy tiles (h + 2, 0) ∧
      coveredBy tiles (h + 4, 0)) := by
  rintro ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩
  have haIso := isolated_of_preserving hn₀ (hpres a ha) hca
  have hbIso := isolated_of_preserving hn₂ (hpres b hb) hcb
  have hcIso := isolated_of_preserving hn₄ (hpres c hc) hcc
  have hab : a ≠ b := distinct_at_isolated_holes haIso hbIso (by omega)
  have hbc : b ≠ c := distinct_at_isolated_holes hbIso hcIso (by omega)
  exact no_three_isolated_disjoint h a b c haIso hbIso hcIso
    ⟨hpair ha hb hab, hpair hb hc hbc⟩

end A214294.EdgeHoles

#eval Lean.versionString
#check @A214294.EdgeHoles.retained_extension_cannot_cover_three
#print axioms A214294.EdgeHoles.retained_extension_cannot_cover_three
#print axioms A214294.EdgeHoles.forced_elbow
