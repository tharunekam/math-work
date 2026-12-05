import Std

namespace W241Bounds.ConvexGeometry

abbrev Coloring (n : Nat) := Fin n → Fin n → Fin n → Bool

def Packet {n : Nat} (h : Coloring n) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

variable {n : Nat}

/-- When the two middle values of a four-point packet differ, the outer
values are forced by their adjacent middle values. -/
private theorem packet_switch {a b c d : Bool}
    (hp : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d))
    (different : b ≠ c) : a = b ∧ d = c := by
  rcases hp with ⟨_, q⟩ | ⟨u, v⟩ | ⟨q, _⟩
  · exact (different q).elim
  · exact ⟨u, v.symm⟩
  · exact (different q).elim

/-- Point sets indexed by color, each monochromatic on all its ordered triples. -/
def MonochromaticSides (h : Coloring n) (side : Bool → Fin n → Prop) : Prop :=
  ∀ t x y z, side t x → side t y → side t z →
    x < y → y < z → h x y z = t

private theorem boundary_pair {h : Coloring n} (packet : Packet h)
    {side : Bool → Fin n → Prop} (mono : MonochromaticSides h side)
    {lo hi : Fin n} (ends : ∀ t, side t lo ∧ side t hi)
    {x y : Fin n} {sx sy : Bool} (hx : side sx x) (hy : side sy y)
    (lx : lo < x) (xy : x < y) (yr : y < hi) :
    h lo x y = sx ∧ h x y hi = sy := by
  have xr := Nat.lt_trans xy yr
  have ly := Nat.lt_trans lx xy
  by_cases same : sx = sy
  · subst sy
    exact ⟨mono sx lo x y (ends sx).1 hx hy lx xy,
      mono sx x y hi hx hy (ends sx).2 xy yr⟩
  · have cx := mono sx lo x hi (ends sx).1 hx (ends sx).2 lx xr
    have cy := mono sy lo y hi (ends sy).1 hy (ends sy).2 ly yr
    have flip : h lo x hi ≠ h lo y hi := fun eq => same (cx.symm.trans (eq.trans cy))
    obtain ⟨a, b⟩ := packet_switch (packet lo x y hi lx xy yr) flip
    exact ⟨a.trans cx, b.trans cy⟩

/-- On the union of two oppositely monochromatic chains with common endpoints,
the color of an ordered triple is the color of its middle vertex's chain. -/
theorem chain_union_triple {h : Coloring n} (packet : Packet h)
    {side : Bool → Fin n → Prop} (mono : MonochromaticSides h side)
    {lo hi : Fin n} (ends : ∀ t, side t lo ∧ side t hi)
    (bounds : ∀ t p, side t p → lo ≤ p ∧ p ≤ hi)
    {x y z : Fin n} {sx sy sz : Bool}
    (hx : side sx x) (hy : side sy y) (hz : side sz z)
    (xy : x < y) (yz : y < z) : h x y z = sy := by
  have lxw := (bounds sx x hx).1
  have zrw := (bounds sz z hz).2
  by_cases xlo : x = lo
  · subst x
    by_cases zhi : z = hi
    · subst z
      exact mono sy lo y hi (ends sy).1 hy (ends sy).2 xy yz
    · exact (boundary_pair packet mono ends hy hz xy yz (by omega)).1
  have lx : lo < x := by omega
  by_cases zhi : z = hi
  · subst z
    exact (boundary_pair packet mono ends hx hy lx xy yz).2
  have zr : z < hi := by omega
  have xz := Nat.lt_trans xy yz
  have ly := Nat.lt_trans lx xy
  have yr := Nat.lt_trans yz zr
  have across := boundary_pair packet mono ends hx hz lx xz zr
  by_cases left : sx = sy
  · by_cases right : sy = sz
    · subst sx
      subst sz
      exact mono sy x y z hx hy hz xy yz
    · have earlier := boundary_pair packet mono ends hx hy lx xy yr
      have flip : h x y hi ≠ h x z hi := fun eq =>
        right (earlier.2.symm.trans (eq.trans across.2))
      exact (packet_switch (packet x y z hi xy yz zr) flip).1.trans earlier.2
  · have later := boundary_pair packet mono ends hy hz ly yz zr
    have flip : h lo x z ≠ h lo y z := fun eq =>
      left (across.1.symm.trans (eq.trans later.1))
    exact (packet_switch (packet lo x y z lx xy yz) flip).2.trans later.1

/-- The endpoint test decides the orientation of every triple in the union.
In particular, opposite orientations at one middle vertex are impossible. -/
theorem chain_union_convex {h : Coloring n} (packet : Packet h)
    {side : Bool → Fin n → Prop} (mono : MonochromaticSides h side)
    {lo hi : Fin n} (ends : ∀ t, side t lo ∧ side t hi)
    (bounds : ∀ t p, side t p → lo ≤ p ∧ p ≤ hi)
    {x y z : Fin n} (hx : ∃ t, side t x) (hy : ∃ t, side t y) (hz : ∃ t, side t z)
    (xy : x < y) (yz : y < z) : h x y z = h lo y hi := by
  obtain ⟨sx, hx⟩ := hx
  obtain ⟨sy, hy⟩ := hy
  obtain ⟨sz, hz⟩ := hz
  have ly : lo < y := Nat.lt_of_le_of_lt (bounds sx x hx).1 xy
  have yr : y < hi := Nat.lt_of_lt_of_le yz (bounds sz z hz).2
  exact (chain_union_triple packet mono ends bounds hx hy hz xy yz).trans
    (mono sy lo y hi (ends sy).1 hy (ends sy).2 ly yr).symm

#print axioms chain_union_triple
#print axioms chain_union_convex

end W241Bounds.ConvexGeometry
