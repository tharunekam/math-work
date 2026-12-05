"""Find a new binary incompatibility implied by just the raw pins of one original residual."""
from pathlib import Path
import json

def progression(p,q,r):
    a,b,c=sorted([p,q,r])
    if a<b and b-a==c-b:return a,b-a
    return None

def find(pins):
    red={p for p,v in pins if v}
    blue={p for p,v in pins if not v}
    points=set(range(218))
    triples=[[set() for j in range(218)] for i in range(218)]
    for p in range(218):
        for q in range(218):
            if p==q:continue
            for r in [2*p-q,2*q-p,(p+q)//2]:
                if 0<=r<218 and progression(p,q,r):
                    triples[p][q].add(r)
    basis={}
    for p in range(218):
        for q in range(p+1,218):
            rs=sorted(triples[p][q]&red)
            if rs:basis[p,q]=rs[0]
    def edge(p,q):
        return basis.get(tuple(sorted((p,q))))
    ordinary=dict((p,tuple([r,edge(p,r)])) for p in points-red if p not in blue for r in sorted(red)
                  if edge(p,r) is not None)
    for d in range(1,16):
        for a in range(218-14*d):
            row=[a+j*d for j in range(15)]
            if red.intersection(row):
                continue
            choices=set(row)-blue-set(ordinary)
            if len(choices)<2:continue
            unknown=points-red-blue-set(ordinary)
            for p in sorted(unknown):
                remain={r for r in choices if edge(p,r) is None}
                if not remain or remain==choices:continue
                allowed=set(unknown)
                for r in remain:
                    allowed &= {q for q in allowed if edge(q,r) is not None or q in triples[p][r]}
                for q in sorted(allowed):
                    if q<=p or edge(p,q) is not None or not any(edge(q,r) is None for r in choices):continue
                    proof=[]
                    for x in row:
                        if x in blue:proof.append(['blue',x])
                        elif x in ordinary:proof.append(['fixed-blue',x,*ordinary[x]])
                        elif edge(p,x) is not None:proof.append(['left',x,edge(p,x)])
                        elif edge(q,x) is not None:proof.append(['right',x,edge(q,x)])
                        else:proof.append(['triple',x])
                    return {'p':p,'q':q,'row':[a,d],'offsets':proof,'pins':pins}
    return None

if __name__=='__main__':
    import sys
    p=Path(__file__).resolve().parent
    root=p.parent
    pins=json.load((root/'residual-1146-tree.json').open())['pins']
    witness=find(pins)
    if witness is not None:
        (p/'row-pair-1146.json').write_text(json.dumps(witness,separators=(',',':'))+'\n')
    print(witness,flush=True)
