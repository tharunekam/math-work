"""Generate the Q3 cube coordinate bridge tables from endpoint bits."""
from pathlib import Path
from itertools import combinations

here=Path(__file__).resolve().parent
edges=sorted({tuple(sorted((x,x^(1<<i)))) for x in range(8) for i in range(3)})
def edge_id(x,i):return edges.index(tuple(sorted((x,x^(1<<i)))))
def vec(xs):return '!['+', '.join(map(str,xs))+']'
def emit(name,index,result,xs):return f'def {name} : Fin {index} → {result} := {vec(xs)}\n'
head='''import Q3Certificate
import Q3SamplingBridge

open scoped Classical BigOperators

namespace MathFleet.W58.Q3Mask

open MathFleet.W58.Q3Certificate MathFleet.W58.Q3Sampling

def localBits (w : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter (fun k => w.val.testBit k.val)

def stepWord (w : Fin 8) (i : Fin 3) : Fin 8 :=
  ⟨(w.val ^^^ (1 <<< i.val)) % 8, Nat.mod_lt _ (by decide)⟩

theorem nextBits : ∀ (w : Fin 8) (i k : Fin 3),
    decide (k ∈ localBits (stepWord w i)) =
      ((decide (k ∈ localBits w)) != decide (k = i)) := by
  decide +kernel

'''
head+=emit('low',12,'Fin 8',[x for x,_ in edges])
head+=emit('axis',12,'Fin 3',[(x^y).bit_length()-1 for x,y in edges])
head+='def edgeId : Fin 8 → Fin 3 → Fin 12 := '+vec([vec([edge_id(x,j) for j in range(3)]) for x in range(8)])+'\n'
head+='''def slotAxes (e : Fin 12) : Equiv.Perm (Fin 3) :=
  if axis e = 0 then Equiv.refl (Fin 3)
  else if axis e = 1 then Equiv.swap 0 1
  else (Equiv.swap 0 2).trans (Equiv.swap 0 1)

def maskBit (g : ℕ) (w : Fin 8) (i : Fin 3) : ℕ :=
  edgeBit g (edgeId w i).val

def maskState (g : ℕ) (w : Fin 8) (i j : Fin 3) : ℕ :=
  4 * maskBit g (stepWord w j) i + 2 * maskBit g w j + maskBit g (stepWord w i) j

def localValue (g : ℕ) (e : Fin 12) : ℤ :=
  let p := slotAxes e
  let w := low e
  10000 * (maskBit g w (p 0) : ℤ) +
    gram (maskBit g w (p 0)) (maskState g w (p 0) (p 1)) (maskState g w (p 0) (p 2))

def combined (g : ℕ) : ℤ := ∑ e : Fin 12, localValue g e

'''
# Finite local identities in chunks; the 4096 individual Q3 evaluations are independent.
for k in range(32):
    head+=f'private theorem chunk{k} : ∀ i : Fin 128, let g := {k} * 128 + i.val;\n    ((numerator g : ℤ) = 96000 + combined g) := by\n  decide +kernel\n\n'
head+='''theorem layout (g : Fin 4096) : (numerator g.val : ℤ) = 96000 + combined g.val := by
  have cover : ∀ (q : Fin 32) (i : Fin 128), let m := q.val * 128 + i.val;
      ((numerator m : ℤ) = 96000 + combined m) := by
    intro q
    fin_cases q
'''
for k in range(32):head+=f'    · exact chunk{k}\n'
head+='''  let q : Fin 32 := ⟨g.val / 128, by have := g.isLt; omega⟩
  let i : Fin 128 := ⟨g.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : q.val * 128 + i.val = g.val := by dsimp [q, i]; omega
  simpa only [he] using cover q i

theorem localScore_le (g : Fin 4096) (hf : noFullFace g.val = true) : combined g.val ≤ 74400 := by
  have h := localNumerator_bound g hf
  have he := layout g
  omega

end MathFleet.W58.Q3Mask

#print axioms MathFleet.W58.Q3Mask.localScore_le
'''
head=head.replace('namespace MathFleet.W58.Q3Mask\n','namespace MathFleet.W58.Q3Mask\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
(here/'Q3MaskLayout.lean').write_text(head)
