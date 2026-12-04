"""Create lookup hints for actual tetrahedra. Kernel checks every hint."""
import ast, itertools, re
from pathlib import Path
out=Path(__file__).parent
s=(out/'DuoBase.lean').read_text()
patterns=ast.literal_eval('['+s.split('def patterns : Array (List Int) := #[',1)[1].split('\n]\n',1)[0]+']')
ns='namespace W01MO364725.TwoComponent\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
end='\nend W01MO364725.TwoComponent\n'
v=[(i,j) for i in range(4) for j in range(-3,4) if 0<abs(i)+abs(j)<=3 and (i>0 or j>0)]
ed=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
def face(a,b,c):
    xy=tuple(ed[a][k]-ed[b][k]+ed[c][k] for k in range(2))
    return 0 if xy==(0,0) else (v.index(xy)+1 if xy in v else -1-v.index(tuple(-x for x in xy)))
def row(a,b,c,d,e,f):
    return sorted([face(d,e,f),-face(b,c,f),face(a,c,e),-face(a,b,d)])
def tup(n):return itertools.product(range(5),repeat=n)
def save(name,imports,body):
    (out/(name+'.lean')).write_text(''.join('import '+i+'\n' for i in imports)+ns+body+end)
packs=[]
for a,b,c in tup(3):
    packs.append(sum(patterns.index(row(a,b,c,d,e,f)) << (9*k) for k,(d,e,f) in enumerate(tup(3))))
flat=[face(a,b,c) for a,b,c in tup(3)]
s='def faceHints : Array Int := #['+','.join(map(str,flat))+']\n'
s+='def packHints : Array Nat := #[\n'+',\n'.join(map(str,packs))+']\n'
s+="""
def key3 (a b c : Fin 5) := a.val * 25 + b.val * 5 + c.val
def fastFace (a b c : Fin 5) : Int := faceHints[key3 a b c]!
theorem fastFace_correct : ∀ a b c : Fin 5, fastFace a b c = faceCode a b c := by decide +kernel
def fastOrder (a b c d e f : Fin 5) : List Int :=
  List.insertionSort (· ≤ ·) [fastFace d e f,-fastFace b c f,fastFace a c e,-fastFace a b d]
theorem fastOrder_correct (a b c d e f : Fin 5) : fastOrder a b c d e f = ordered a b c d e f := by
  simp [fastOrder, fastFace_correct, ordered, tetra]
def hint (a b c d e f : Fin 5) : Nat :=
  (packHints[key3 a b c]! >>> (9 * key3 d e f)) % 512
def hit (a b c d e f : Fin 5) : Bool :=
  let i := hint a b c d e f
  i < patterns.size && patterns[i]! == fastOrder a b c d e f

#print axioms fastFace_correct
#print axioms fastOrder_correct
"""
save('Hints',['DuoBase'],s)
for a in range(5):
    s=''
    for b,c in tup(2):
        s+=f'theorem cov{a}{b}{c} : ∀ d e f : Fin 5, hit {a} {b} {c} d e f = true := by decide +kernel\n'
    save('Cover'+str(a),['Hints'],s)
s='theorem actual_lookup (a b c d e f : Fin 5) : hit a b c d e f = true := by\n  fin_cases a <;> fin_cases b <;> fin_cases c\n'
s+=''.join(f'  · exact cov{a}{b}{c} d e f\n' for a,b,c in tup(3))
s+="""
theorem actual_mem (a b c d e f : Fin 5) : ordered a b c d e f ∈ patterns.toList := by
  have h := actual_lookup a b c d e f
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fastOrder_correct] at h
  rw [← h.2, getElem!_pos patterns (hint a b c d e f) h.1]
  exact Array.getElem_mem_toList h.1

#print axioms actual_lookup
#print axioms actual_mem
"""
save('Coverage',['Cover'+str(a) for a in range(5)],s)
