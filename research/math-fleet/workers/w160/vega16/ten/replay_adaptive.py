"""Standard-library replay of ten-vertex interpolated and subdivided cells."""
import json
from pathlib import Path
from itertools import combinations_with_replacement
P=Path(__file__).parent
def replay(sid,tree):
    data=json.loads((P/'polytope.json').read_text())
    tri=json.loads((P/'triangulation.json').read_text())['simplices'][sid]
    edges=next(g['edges'] for g in data['graphs'] if g['key']==data['target'])
    scale=15360
    points=[tuple(z*scale//data['scale'] for z in data['vertices'][i]) for i in tri]
    def visit(vs,node):
        if 'children' in node:
            i,j=node['edge'];assert 0<=i<j<10 and len(node['children'])==2
            x,y=vs[i],vs[j];mid=tuple((v+w)//2 for v,w in zip(x,y))
            assert all(2*m==v+w for m,v,w in zip(mid,x,y))
            a=vs.copy();b=vs.copy();a[j]=mid;b[i]=mid
            l=visit(a,node['children'][0]);r=visit(b,node['children'][1])
            return tuple(x+y for x,y in zip(l,r))
        if 'policies' not in node:return 0,1,0,0
        pol=node['policies'];assert pol
        for beta,hs in pol:
            assert type(beta) is int and beta>0 and len(hs)==10
            for h,v in zip(hs,vs):
                assert len(h)==10 and all(type(t) is int and 0<=t<=cap for t,cap in zip(h,v))
                assert 2*sum(h)==scale
        den=sum(t for t,_ in pol)
        for i,j in combinations_with_replacement(range(10),2):
            energy=sum(beta*sum(hs[i][x]*hs[j][y]+hs[i][y]*hs[j][x] for x,y in edges) for beta,hs in pol)
            assert 25*energy<=scale*scale*den
        return 1,0,len(pol),55
    return visit(points,tree)
if __name__=='__main__':
    import sys
    total=[0,0,0,0]
    for arg in sys.argv[1:]:
        data=json.loads(Path(arg).read_text())
        for sid,tree in data.items():total=[x+y for x,y in zip(total,replay(int(sid),tree))]
    print(dict(zip(('certifiedLeaves','openLeaves','policies','pairBounds'),total)))
