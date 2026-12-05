"""Emit a kernel-only Lean finite verifier from the nine integer features."""
from pathlib import Path
from itertools import combinations
import json

here = Path(__file__).resolve().parent
data = json.loads((here/'q3_certificate.json').read_text())
tests=data['tests']
def gram(t,a,b):
    return sum(w*f[a]*f[b] for tt,w,f in tests if tt==t)

lookup = [8000+gram(t,a,b) for t in (0,1) for a in range(8) for b in range(8)]
assert all(0 <= x < 2**15 for x in lookup)
packed=sum(x<<(15*k) for k,x in enumerate(lookup))
edges=sorted({tuple(sorted((x,x^(1<<i)))) for x in range(8) for i in range(3)})
def id(x,y):
    return edges.index(tuple(sorted((x,y))))
faces=sorted({sum(1<<e for e in (id(x,x^a),id(x,x^b),id(x^a,x^a^b),id(x^b,x^a^b)))
              for x in range(8) for a,b in combinations((1,2,4),2)})
out=['''import Mathlib

/-! A finite certificate for square-free labelled Q3 graphs.
The 12 edge bits follow lexicographic order of their two integer vertex
endpoints. Vertices use binary coordinates. This is the local enumeration;
the sampling argument in dimensions above three is a separate theorem. -/

namespace MathFleet.W58.Q3Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0
''']
for l,(t,w,f) in enumerate(tests):
    out.append(f'def f{l} : ℕ → ℤ\n'+'\n'.join(f'  | {s} => {k}' for s,k in enumerate(f))+'\n  | _ => 0\n')
out.append('def gram (t a b : ℕ) : ℤ :=\n  if t = 0 then\n    ')
for t in (0,1):
    out.append(' + '.join(f'{w} * f{j} a * f{j} b' for j,(tt,w,_) in enumerate(tests) if tt==t))
    out.append('\n  else\n    ' if not t else '\n')
out.append(f'''
/-- The shifted Gram entries fit within individual 15-bit slots. -/
def packedGram (t a b : ℕ) : ℕ :=
  (({packed} : ℕ) >>> (15 * (64*t + 8*a + b))) &&& 32767

theorem table_correct : ∀ (t : Fin 2) (a b : Fin 8),
    (packedGram t.val a.val b.val : ℤ) = 8000 + gram t.val a.val b.val := by
  decide +kernel

theorem diagonal_cap : ∀ (t : Fin 2) (s : Fin 8), gram t.val s.val s.val ≤ 11886 := by
  decide +kernel

def reverseFlag (s : ℕ) : ℕ := (s &&& 4) + 2*(s &&& 1) + ((s >>> 1) &&& 1)

theorem reversal_invariance : ∀ (t : Fin 2) (a b : Fin 8),
    gram t.val (reverseFlag a.val) (reverseFlag b.val) = gram t.val a.val b.val := by
  decide +kernel

def edgeBit (g i : ℕ) : ℕ := (g >>> i) &&& 1

def flag (g parallel low high : ℕ) : ℕ :=
  4 * edgeBit g parallel + 2 * edgeBit g low + edgeBit g high

/-- Sum of the twelve oriented-root scores, scaled by 10000 and shifted
by 8000 per ambient edge to allow exact unsigned lookup. Reversing a root
leaves its Gram contribution unchanged by the preceding theorem. -/
def numerator (g : ℕ) : ℕ :=
  10000 * (''')
out.append(' + '.join(f'edgeBit g {idx}' for idx in range(12))+')\n')
for idx,(x,y) in enumerate(edges):
    states=[]
    for j in (1,2,4):
        if j!=x^y:
            states.append(f'(flag g {id(x^j,y^j)} {id(x,x^j)} {id(y,y^j)})')
    out.append(f'  + packedGram (edgeBit g {idx}) '+' '.join(states)+'\n')
out.append('\ndef noFullFace (g : ℕ) : Bool :=\n  '+' && '.join(f'((g &&& {mask}) != {mask})' for mask in faces)+'\n')
out.append('\ndef check (g : ℕ) : Bool := !noFullFace g || decide (numerator g ≤ 170400)\n\n')
parts=32
length=4096//parts
for q in range(parts):
    out.append(f'private theorem chunk{q} : ∀ i : Fin {length}, check ({q} * {length} + i.val) = true := by\n  decide +kernel\n\n')
out.append(f'theorem everyMask (g : Fin 4096) : check g.val = true := by\n  have cover : ∀ (q : Fin {parts}) (i : Fin {length}), check (q.val * {length} + i.val) = true := by\n    intro q\n    fin_cases q\n')
for q in range(parts):out.append(f'    · exact chunk{q}\n')
out.append(f'''  let q : Fin {parts} := ⟨g.val / {length}, by have := g.isLt; omega⟩
  let i : Fin {length} := ⟨g.val % {length}, Nat.mod_lt _ (by decide)⟩
  have he : q.val * {length} + i.val = g.val := by
    dsimp [q, i]
    omega
  simpa only [he] using cover q i

theorem localNumerator_bound (g : Fin 4096) (hs : noFullFace g.val = true) :
    numerator g.val ≤ 170400 := by
  simpa [check, hs] using everyMask g

end MathFleet.W58.Q3Certificate

#print axioms MathFleet.W58.Q3Certificate.localNumerator_bound
#print axioms MathFleet.W58.Q3Certificate.table_correct
#print axioms MathFleet.W58.Q3Certificate.diagonal_cap
#print axioms MathFleet.W58.Q3Certificate.reversal_invariance
''')
(here/'Q3Certificate.lean').write_text(''.join(out))
