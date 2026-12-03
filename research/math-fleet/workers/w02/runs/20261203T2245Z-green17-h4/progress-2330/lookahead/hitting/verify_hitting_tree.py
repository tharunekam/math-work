"""Independent integer-mask verifier of an original-H4 positive-clause decision tree."""
import json,struct,zlib,sys
from pathlib import Path
from collections import Counter
r=Path(__file__).resolve().parent
dir=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else r/'eight-proof'
base=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else r.parent.parent/'certificate/h4.cnf'
clauses=[tuple(map(int,line.split()[:-1])) for line in base.read_text().splitlines()[1:]]
pos=[];pair=[0]*278;third={};red=blue=0
for c in clauses:
    if min(c)>0:
        pos.append(sum(1<<(l-1) for l in c))
    else:
        cs=[-l-1 for l in c]
        if len(cs)==1:blue |= 1<<cs[0]
        elif len(cs)==2:
            a,b=cs;pair[a]|=1<<b;pair[b]|=1<<a
        else:
            assert len(cs)==3 and max(c)<0
            for i in range(3):
                a,b=cs[(i+1)%3],cs[(i+2)%3]
                third[a,b]=third.get((a,b),0)|(1<<cs[i])
                third[b,a]=third[a,b]
def choose(v,rs,bs):
    assert not bs>>v&1 and not rs>>v&1
    bs |= pair[v]
    q=rs
    while q:
        t=q&-q;q-=t;bs |= third.get((v,t.bit_length()-1),0)
    assert not (rs&bs)
    return rs|1<<v,bs
assumption_file=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else r/'comparison/eight/assumptions.txt'
assumptions=list(map(int,assumption_file.read_text().split()))
for l in assumptions:
    assert l>0
    red,blue=choose(l-1,red,blue)
data=(dir/'hitting-certificate.bin').read_bytes()
words=[v[0] for v in struct.iter_unpack('<H',data)]
i=0
stats=Counter()
def verify(rs,bs,depth):
    global i
    edge=pos[words[i]-1];assert 1<=words[i]<=len(pos);i+=1
    assert not(edge & rs) # otherwise this positive clause is already satisfied
    cand=edge & ~bs
    n=cand.bit_count()
    stats['max_depth']=max(stats['max_depth'],depth)
    stats['conflict' if n==0 else 'forced' if n==1 else 'branch']+=1
    while cand:
        t=cand&-cand;cand-=t
        child_r,child_b=choose(t.bit_length()-1,rs,bs)
        verify(child_r,child_b,depth+1)
        # Later children have all earlier members blue.
        bs |= t
verify(red,blue,0)
assert i==len(words)
out={'derived_original_dimacs_clause':[-l for l in assumptions], 'source_positive_clauses':len(pos),'steps':i,
     'binary_bytes':len(data),'deflate_bytes':len(zlib.compress(data,9)),**stats}
(dir/'hitting-verified.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
