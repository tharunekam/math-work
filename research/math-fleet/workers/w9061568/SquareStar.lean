import CombPacking

/-! Local square closure at a quadruple vertex. Index the eight primitive
outgoing rays cyclically at each vertex. A regular square corner occupies
two consecutive triangular sectors. Its two inward side rays therefore
differ by two cyclic positions. -/

namespace FourPointLines.SquareStar

open CombPacking

structure Corner (V : Type u) where
  vertex : V
  horizontal : Fin 8
  vertical : Fin 8

def quarter (a b : Fin 8) : Prop := a+2=b ∨ b+2=a

def regular (p : Corner V) : Prop := quarter p.horizontal p.vertical

/-- Matching across an east/west side uses the outgoing vertical ray of
the common primitive edge. Different horizontal rays put the interiors
on opposite sides of that edge. -/
def eastMatch (p q : Corner V) : Prop :=
  p.vertex=q.vertex ∧ p.vertical=q.vertical ∧ p.horizontal≠q.horizontal

/-- Matching across a north/south side uses its outgoing horizontal ray. -/
def northMatch (p q : Corner V) : Prop :=
  p.vertex=q.vertex ∧ p.horizontal=q.horizontal ∧ p.vertical≠q.vertical

private theorem quarter_symm {x y : Fin 8} (h : quarter x y) : quarter y x :=
  h.elim Or.inr Or.inl

private theorem other_ray : ∀ x y z : Fin 8,
    quarter x z → quarter y z → x ≠ y → y = x+4 := by
  unfold quarter
  decide

private theorem flipped_vertical (p q : Corner V) (hp : regular p) (hq : regular q)
    (matchNorth : northMatch p q) : q.vertical = p.vertical+4 := by
  have hh := matchNorth.2.1
  have hq' := quarter_symm hq
  rw [← hh] at hq'
  exact other_ray p.vertical q.vertical p.horizontal (quarter_symm hp) hq' matchNorth.2.2

/-- Three identified seams around the same eight-sector star determine
the fourth. This uses the cyclic order at that vertex only. -/
theorem fourth_seam (a e n ne : Corner V)
    (ra : regular a) (re : regular e) (rn : regular n) (rne : regular ne)
    (ae : eastMatch a e) (an : northMatch a n) (en : northMatch e ne) :
    eastMatch n ne := by
  refine ⟨an.1.symm.trans (ae.1.trans en.1), ?_, ?_⟩
  · exact (flipped_vertical _ _ ra rn an).trans
      ((congrArg (· + 4) ae.2.1).trans (flipped_vertical _ _ re rne en).symm)
  · intro h
    exact ae.2.2 (an.2.1.trans (h.trans en.2.1.symm))

/-- A frame supplies four corners, indexed by whether the corner is at
the east end and whether it is at the north end. At either endpoint,
matching the oriented primitive edge and lying on its opposite sides
is precisely the gluing rule for two framed squares. -/
structure PrimitiveEdgeGluing {F : Type u} {V : Type v}
    (step : Move → F → Option F) (corner : F → Bool → Bool → Corner V) : Prop where
  corner_regular : ∀ f east north, regular (corner f east north)
  east : ∀ f g upper, step .east f = some g ↔
    eastMatch (corner f true upper) (corner g false upper)
  north : ∀ f g right, step .north f = some g ↔
    northMatch (corner f right true) (corner g right false)

/-- The local diamond needed to propagate the east seams of a comb.
North from the east neighbor and east from the north neighbor reach the
identical framed square. Existence and uniqueness use the primitive-edge
gluing rule, with no global path or flatness assumption. -/
theorem local_diamond {F : Type u} {V : Type v} (step : Move → F → Option F)
    (corner : F → Bool → Bool → Corner V) (g : PrimitiveEdgeGluing step corner)
    (f e n ne : F) (he : step .east f = some e)
    (hn : step .north f = some n) (hne : step .north e = some ne) :
    step .east n = some ne :=
  (g.east n ne false).2 (fourth_seam _ _ _ _
    (g.corner_regular f true true) (g.corner_regular e false true)
    (g.corner_regular n true false) (g.corner_regular ne false false)
    ((g.east f e true).1 he) ((g.north f n true).1 hn) ((g.north e ne false).1 hne))

#print axioms fourth_seam
#print axioms local_diamond

end FourPointLines.SquareStar
