"""Variants of H4 for bounded, reproducible solver trials."""
from pathlib import Path
from encode import make_clauses
import itertools

base=[c for _,c in make_clauses()]
ROOT=Path(__file__).resolve().parent
def emit(name,n,clauses):
    (ROOT/name).write_text(f'p cnf {n} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))

# A balanced addition tree for the integer number of red cells in arbitrary prefixes.
extra=[]
top=278
def gate(args,f):
    global top
    top+=1
    out=top
    for bits in itertools.product((False,True),repeat=len(args)):
        extra.append(tuple((-var if b else var) for var,b in zip(args,bits))+(out if f(*bits) else -out,))
    return out
def add(a,b):
    result=[]
    carry=None
    for i in range(max(len(a),len(b))):
        terms=[xs[i] for xs in (a,b) if i<len(xs)] + ([carry] if carry else [])
        if len(terms)==1:
            result.append(terms[0])
            carry=None
        else:
            result.append(gate(terms,lambda *bs: sum(bs)%2==1))
            carry=gate(terms,lambda *bs: sum(bs)>=2)
    if carry: result.append(carry)
    return result
layer=[[i+1] for i in range(278)]
while len(layer)>1:
    layer=[add(layer[i],layer[i+1]) if i+1<len(layer) else layer[i] for i in range(0,len(layer),2)]
bits=layer[0]
for n in range(2**len(bits)):
    if not 16<=n<=140:
        extra.append(tuple(-v if n&(1<<i) else v for i,v in enumerate(bits)))
emit('with-cardinality.cnf',top,base+extra)
print('cardinality variables, extra clauses, top bits',top,len(extra),bits)

for k in (261,262,267,275):
    last=((k+1,),)+tuple((-(j+1),) for j in range(k+1,276))
    emit(f'last-{k}.cnf',278,base+list(last))
