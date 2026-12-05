"""Choose a different shortest blue run in each packed lane using whole-word arithmetic."""
import json
from pathlib import Path
import sys

here=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(here/'upstream'))
from packed import N,pack,propagate,expand15,broadcast
from adaptive import branch_point

def downward(x,w,h):
    k=1
    while k<h:
        x |= x>>(k*w)
        k*=2
    return x

def upward(x,w,h):
    k=1
    mask=(1<<(w*h))-1
    while k<h:
        x |= (x<<(k*w))&mask
        k*=2
    return x

def spread(lanes,w,h):
    return upward(lanes,w,h)

def candidates(w,red,blue):
    board=(1<<(w*N))-1;lanes=(1<<w)-1
    unknown=board&~(red|blue)
    open_rows=0;planes=[0,0,0,0]
    for d in range(1,16):
        counts=[0,0,0,0]
        touched=0
        for t in range(15):
            shift=d*t*w
            touched |= red>>shift
            carry=unknown>>shift
            for j in range(4):
                counts[j],carry=counts[j]^carry,counts[j]&carry
        valid=((1<<((N-14*d)*w))-1)&~touched
        block=(d-1)*N*w
        open_rows |= valid<<block
        for j in range(4):planes[j] |= counts[j]<<block
    h=15*N
    for bits in reversed(planes):
        smaller=open_rows & ~bits
        exists=downward(smaller,w,h)&lanes
        open_rows=smaller | (open_rows&~spread(exists,w,h))
    winner=open_rows & ~upward(open_rows<<w,w,h)
    points=0
    for d in range(1,16):
        anchors=board&(winner>>((d-1)*N*w))
        points |= expand15(anchors,d*w) & unknown
    return points & ~downward(points>>w,w,N)

def verify():
    data=json.loads((here/'residual-1146-tree.json').read_bytes());nodes=data['nodes_postorder'];states=[]
    def walk(i,added):
        n=nodes[i]
        if 'point' not in n:return
        pins=data['pins']+added
        masks=[sum(1<<p for p in {p for p,c in pins if c==v}) for v in [True,False]]
        states.append(masks)
        walk(n['true'],added+[(n['point'],True)]);walk(n['false'],added+[(n['point'],False)])
    walk(data['root'],[]);w=len(states)
    def packed(index):
        return pack([sum(((s[index]>>p)&1)<<l for l,s in enumerate(states)) for p in range(N)],w)
    alive,r,b,_=propagate(w,packed(0),packed(1))
    out=candidates(w,r,b)
    def unpack_row(x,l):
        return sum(((x>>(p*w+l))&1)<<p for p in range(N))
    matches=0
    for l in range(w):
        if not (alive>>l)&1:continue
        expected=branch_point(unpack_row(r,l),unpack_row(b,l),0,[])
        actual=unpack_row(out,l)
        assert actual==1<<expected,(l,expected,actual)
        matches+=1
    return {'original_residual':1146,'simultaneously_examined':w,'scalar_selections_equal':matches,
            'maximum_geometry_rows':15*N,'selector':'first shortest live row in (difference,start) order, highest available point'}
if __name__=='__main__':print(json.dumps(verify(),indent=2))
