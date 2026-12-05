"""Factor a verified word into the incident-edge coordinates it actually uses.

Every certificate provides only finitely many constraints on the new row.
Identical constraints can be shared, and a less restrictive certificate may
replace a more restrictive one when both identify forbidden patterns.
"""
from pathlib import Path
from collections import Counter
import itertools,json,lzma,struct,sys
from check_witnesses import read_models

p=Path(__file__).resolve().parent
mods=read_models(p/'models.tsv')

def cylinder(w,n):
    m,kind,edges,_=mods[w&65535];site=[(w>>(16+4*i))&15 for i in range(m)]; palette=[(w>>(52+2*c))&3 for c in range(4)]
    mask=bits=0
    for (i,j),c in edges:
        a,b=site[i],site[j]
        if a==n-1 or b==n-1:
            k=min(a,b);mask|=1<<k;bits|=palette[c]<<(2*k)
    assert kind=='F' or mask==(1<<(n-1))-1
    return mask,bits

def cover(n):
    width=4**(n-1);num_parents=sum(m[0]==n-1 and m[1]=='K' for m in mods); stats=Counter(); levels=Counter()
    bitmasks=[sum(3<<(2*i) for i in range(n-1) if s>>i&1) for s in range(1<<(n-1))]
    with (p/f'witnesses-{n}.bin').open('rb') as f, lzma.open(p/f'cubes-{n}.jsonl.xz','wt',preset=3) as serial:
        for index in range(num_parents):
            ws=set(struct.unpack(f'<{width}Q',f.read(8*width)));stats['words']+=len(ws)
            patterns={}
            for w in sorted(ws):patterns.setdefault(cylinder(w,n),w)
            stats['cylinders']+=len(patterns); retained={}
            for (mask,value),word in sorted(patterns.items(),key=lambda z:(z[0][0].bit_count(),z[0][0],z[0][1])):
                sub=(mask-1)&mask if mask else 0
                while sub:
                    if (sub,value&bitmasks[sub]) in retained:break
                    sub=(sub-1)&mask
                else:
                    if (0,0) not in retained:retained[mask,value]=word
            stats['irredundant']+=len(retained)
            # Build a decision DAG. Coordinates tested earlier in a branch are removed
            # from remaining constraints, and a matching empty constraint ends it.
            nodes={}; leaves=set();branches=0;visit_count=0;terminal_count=0
            def tree(cs):
                nonlocal branches,visit_count,terminal_count
                visit_count+=1
                for mask,values,w in cs:
                    if not mask:leaves.add(w);terminal_count+=1;return ('w',w)
                if not cs:raise RuntimeError(('uncovered',n,index))
                scores=[0]*(n-1)
                for mask,values,w in cs:
                    weight=1<<(2*(n-1-mask.bit_count())); b=mask
                    while b:
                        flag=b&-b;scores[flag.bit_length()-1]+=weight;b-=flag
                coord=max(range(n-1),key=lambda i:(scores[i],-i)); flag=1<<coord; shift=2*coord
                out=[[] for _ in range(4)]
                for mask,values,w in cs:
                    if mask&flag:out[(values>>shift)&3].append((mask^flag,values,w))
                    else:
                        for group in out:group.append((mask,values,w))
                children=tuple(tree(group) for group in out)
                if len(set(children))==1:return children[0]
                key=(coord,children)
                if key not in nodes:nodes[key]=len(nodes)
                return ('n',nodes[key])
            root=tree([(m,v,w) for (m,v),w in retained.items()]);stats['decision_nodes']+=len(nodes);stats['leaf_witnesses']+=len(leaves);stats['unfolded_leaves']+=terminal_count
            ordered=sorted(leaves)
            leaf_ids={w:-(i+1) for i,w in enumerate(ordered)}
            def ref(v): return v[1] if v[0]=='n' else leaf_ids[v[1]]
            decision=[None]*len(nodes)
            for (coord,children),i in nodes.items():decision[i]=[coord,*(ref(child) for child in children)]
            serial.write(json.dumps([ref(root),ordered,decision],separators=(',',':'))+'\n')
    print(n,dict(stats),flush=True)

for n in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(5,11)):cover(n)
