"""Combine the two Native H1 proofs, and the symmetric case, at their shared hypotheses."""
from pathlib import Path
import re
q=Path(__file__).resolve().parent
last=max(q.glob('W386H1FTStep*.lean'),key=lambda f:int(re.search(r'Step(\d+)',f.name).group(1))).stem
sym=(q.parent/'opt-upstream/Symmetry.lean').read_text()
reflect=sym[sym.index('def flip'):sym.index('def LexOK')]
src='import W386H1TT\nimport '+last+'\nnamespace W386EndpointSymmetry\nopen W40Coloring\n'+reflect+'''
/-- With these four original signs, any true member of the reflected inner pair already gives the outcome. -/
theorem either_inner (g : Coloring) (hp : Packet g)
    (a : g 6 7 8 = true) (b : g 7 8 9 = true)
    (e : g 2 3 4 = false) (f : g 11 12 13 = false)
    (hit : g 4 6 8 = true ∨ g 7 9 11 = true) : Outcome g := by
  cases left : g 4 6 8 with
  | false =>
    have right : g 7 9 11 = true := by rcases hit with l|r <;> simp_all
    exact W386H1FT.endpoint g hp a b e f left right
  | true =>
    cases right : g 7 9 11 with
    | true => exact W386H1TT.endpoint g hp a b e f left right
    | false => exact outcome (W386H1FT.endpoint (reflect g) (packet hp) b a f e right left)

theorem both_false {g : Coloring} (hp : Packet g)
    (a : g 6 7 8 = true) (b : g 7 8 9 = true)
    (e : g 2 3 4 = false) (f : g 11 12 13 = false) (absent : ¬Outcome g) :
    g 4 6 8 = false ∧ g 7 9 11 = false := by
  constructor
  · cases h : g 4 6 8 with
    | false => rfl
    | true => exact (absent (either_inner g hp a b e f (Or.inl h))).elim
  · cases h : g 7 9 11 with
    | false => rfl
    | true => exact (absent (either_inner g hp a b e f (Or.inr h))).elim

#print axioms either_inner
#print axioms both_false
end W386EndpointSymmetry
'''
(q/'EndpointPair.lean').write_text(src)
