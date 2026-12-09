"""Select five-sets using the independently reproduced minors search. Lean
checks every generated contradiction from the integer order and equations."""
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys
base=Path(__file__).resolve().parent.parent
from eight_by_minors import rays_for,quartic_normals
from elimination import rowspace
normals=quartic_normals()
choices=[(J,sum((normals[q] for q in combinations(J,4)),[])) for J in combinations(range(8),5)]
Random(963).shuffle(choices)

def original(h):
    return tuple(h[i]-(h[i+1] if i+1<8 else 0) for i in range(8))
def lex_eq(h):
    def side(s):
        terms=[]
        for i,v in enumerate(h):
            k=s*v
            if k==1:terms.append(f'x {i}')
            if k>1:terms.append(f'{k}*x {i}')
        return '+'.join(terms) or '0'
    return side(1)+' = '+side(-1)
def name(R):
    return states[R][0]
states={}
out=[]
def visit(rows):
    rays=rays_for(rows)
    assert all(any(r[j] for r in rays) for j in range(8))
    if rays in states:return rays
    number=len(states)
    eqs=rowspace(tuple(original(h) for h in rows),8)
    states[rays]=(number,eqs)
    @cache
    def behavior(h):
        vs=[sum(a*b for a,b in zip(h,r)) for r in rays]
        if not any(vs):return 'always'
        return 'sometimes' if min(vs)<0<max(vs) else 'never'
    active=[(sum(behavior(h)=='sometimes' for h in hs),J,hs) for J,hs in choices if all(behavior(h)!='always' for h in hs)]
    statement=f'private theorem state{number} (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)'
    for j,h in enumerate(eqs):statement+=f'\n    (h{j} : {lex_eq(h)})'
    lines=[statement+' : False := by']
    if active:
        _,J,hs=min(active,key=lambda z:z[0])
        indices=' '.join(map(str,J))
        lines.append(f'  have collision := bad {indices} (by decide) (by decide) (by decide) (by decide)')
        lines.append('  unfold FiveCollision at collision')
        # Keep order as the reusable bundled hypothesis plus individual
        # inequalities made available to omega.
        lines.append('  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order')
        lines.append('  rcases collision with '+' | '.join(['rel']*10))
        for h in hs:
            if behavior(h)=='never':
                lines.append('  · omega')
            else:
                child=visit(rows+(h,))
                childid,ce=states[child]
                lines.append(f'  · exact state{childid} x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad'+' (by omega)'*len(ce))
    else:
        assert len(rays)==1
        lines.append('  have hodd0 := order.odd 0')
        lines.append('  have hodd1 := order.odd 1')
        lines.append('  omega')
    out.append((number,'\n'.join(lines)))
    return rays
visit(())
head='''module
public import Odd8Defs

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
'''
tail='''
theorem ordered_not_everyFiveCollides (x : Fin 8 → ℤ) (order : Ordered x) :
    ¬ EveryFiveCollides x := state0 x order

#print axioms ordered_not_everyFiveCollides
end JSP801.OddEight
'''
# Use separate modules to keep cold compiler memory bounded and allow parallel
# independent verification after smaller chunks have checked. Prior state
# lemmas must remain importable and carry their actual arithmetic hypotheses.
dest=Path(sys.argv[1]); dest.mkdir(exist_ok=True,parents=True)
chunks=[out[i:i+20] for i in range(0,len(out),20)]
for j,chunk in enumerate(chunks):
    last=j==len(chunks)-1
    module='Odd8Tree' if last else f'Odd8Tree{j}'
    prior='Odd8Defs' if not j else f'Odd8Tree{j-1}'
    h=head.replace('public import Odd8Defs','public import '+prior)
    body='\n\n'.join(s.replace('private theorem state','theorem state') for i,s in chunk)
    (dest/f'{module}.lean').write_text(h+body+'\n'+(tail if last else 'end JSP801.OddEight\n'))
print(len(states),'states;',len(chunks),'modules')
