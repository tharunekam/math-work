"""Write the sixteen witnesses for the four interior signs of six convexly ordered points."""
from pathlib import Path
from itertools import product
out=Path(__file__).resolve().parent/'PlanarSix.lean'
s="""import PlanarBits
namespace W386Planar

/-- Interior-free packets have equal first two signs and equal last two signs. -/
def EndsAgree (g : Coloring) (q : Fin 6 → Point) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    g (q a) (q b) (q c) = g (q a) (q b) (q d) ∧
    g (q a) (q c) (q d) = g (q b) (q c) (q d)

private theorem middle {g : Coloring} {q : Fin 6 → Point} (h : EndsAgree g q)
    (a b c : Fin 6) (ab : a < b) (bc : b < c) :
    g (q a) (q b) (q c) = g (q 0) (q b) (q 5) := by
  calc
    _ = g (q 0) (q b) (q c) := by
      by_cases ha : a = 0
      · rw [ha]
      · exact (h 0 a b c (by omega) ab bc).2.symm
    _ = _ := by
      by_cases hc : c = 5
      · rw [hc]
      · exact (h 0 b c 5 (by omega) bc (by omega)).1

/-- Among four interior vertices there are three positive middles, four negative
middles, two of each color, or one positive and three negatives. In all cases
the six vertices contain one of the prescribed chains or pairs of chains. -/
theorem sixForcesOutcome {g : Coloring} (q : Fin 6 → Point)
    (inc : ∀ i j, i < j → q i < q j) (h : EndsAgree g q) : Outcome g := by
  have sign (a b c : Fin 6) (ab : a < b) (bc : b < c) := middle h a b c ab bc
"""
def ordered(i,j):
    return f'inc {i} {j} (by decide)'
def triples(points):
    return [f'(sign {i} {j} {k} (by decide) (by decide)).trans h{j}' for i,j,k in zip(points,points[1:],points[2:])]
def chain(points):
    return [ordered(i,j) for i,j in zip(points,points[1:])]
def row(bits):
    yes=[i for i,t in enumerate(bits,1) if t]
    no=[i for i,t in enumerate(bits,1) if not t]
    if len(yes)>=3:
        pts=[0]+yes[:3]+[5]; args=[f'q {i}' for i in pts]+chain(pts)+triples(pts)
        return 'Or.inl ⟨'+', '.join(args)+'⟩'
    if not yes:
        pts=list(range(6));args=[f'q {i}' for i in pts]+chain(pts)+triples(pts)
        return 'Or.inr (Or.inl ⟨'+', '.join(args)+'⟩)'
    u=[0]+yes+[5];v=[0]+no+[5]
    args=[f'q {i}' for i in [0,5]+yes+no]+chain(u)+chain(v)+triples(u)+triples(v)
    tail='Or.inl' if len(yes)==2 else 'Or.inr'
    return 'Or.inr (Or.inr ('+tail+' ⟨'+', '.join(args)+'⟩))'
def recurse(prefix):
    global s
    level=len(prefix)
    if level==4:
        s+='exact '+row(prefix)+'\n'
        return
    s+=f'cases h{level+1} : g (q 0) (q {level+1}) (q 5)\n'
    for b in (False,True):
        s+='  '*(level+1)+'· '
        recurse(prefix+[b])
s+='  '
recurse([])
s+='\nend W386Planar\n'
out.write_text(s)
