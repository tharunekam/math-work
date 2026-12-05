"""Encode extreme half-selectors by their saturated mask and one pivot."""
import json
from pathlib import Path
from replay_adaptive import replay

P=Path(__file__).parent
SCALE=15360
def simplex(sid):
    poly=json.loads((P/'polytope.json').read_text())
    tri=json.loads((P/'triangulation.json').read_text())['simplices'][sid]
    return [tuple(x*(SCALE//poly['scale']) for x in poly['vertices'][i]) for i in tri]
def code(w,h):
    assert sum(h)*2==SCALE and len(h)==len(w)==10 and all(0<=a<=b for a,b in zip(h,w))
    mask=sum(1<<i for i,(a,b) in enumerate(zip(h,w)) if b>0 and a==b)
    partial=[i for i,a in enumerate(h) if a>0 and not mask>>i&1]
    assert len(partial)<=1
    pivot=partial[0] if partial else next(i for i in range(10) if not mask>>i&1)
    result=mask+(pivot<<10)
    assert decode(w,result)==list(h)
    return result
def decode(w,word):
    assert type(word) is int and word>=0
    mask,pivot=word%1024,word>>10
    assert pivot<10 and not mask>>pivot&1
    h=[x if mask>>i&1 else 0 for i,x in enumerate(w)]
    h[pivot]=SCALE//2-sum(h)
    assert 0<=h[pivot]<=w[pivot]
    return h
def convert(vs,node,encode):
    if 'children' in node:
        i,j=node['edge'];assert 0<=i<j<10 and len(node['children'])==2
        a,b=vs.copy(),vs.copy()
        m=tuple((x+y)//2 for x,y in zip(vs[i],vs[j]))
        assert all(2*z==x+y for z,x,y in zip(m,vs[i],vs[j]))
        a[j]=m;b[i]=m
        return {'edge':[i,j],'children':[convert(a,node['children'][0],encode),convert(b,node['children'][1],encode)]}
    if 'policies' not in node:return node
    conv=code if encode else decode
    return {'policies':[[p,[conv(w,h) for w,h in zip(vs,hs)]] for p,hs in node['policies']]}
def verify(sid,packet):
    return replay(sid,convert(simplex(sid),packet,False))
if __name__=='__main__':
    import sys
    total=[0]*4
    for name in sys.argv[1:]:
        data=json.loads(Path(name).read_text())
        for i,r in data.items():total=[x+y for x,y in zip(total,verify(int(i),r))]
    print(dict(zip(['certifiedLeaves','unresolvedLeaves','policies','pairBounds'],total)))
