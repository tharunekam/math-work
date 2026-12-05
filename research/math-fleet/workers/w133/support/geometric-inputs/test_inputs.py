"""Exhaustively compare the decoder with independent literal identities in the CNF."""
from pathlib import Path
import hashlib,sys
from geometric_inputs import atoms,physical,rule_key
from geometric_inputs import ordinal,recover
def literal_decode(k, inv):
    t=k%32
    v=[(k>>(5+4*j))&15 for j in range(6)]
    def c(a,b,d,s): return 2*inv[256*v[a]+16*v[b]+v[d]]+s
    def u(tag,a,b,s): return 2*inv[4096+256*tag+16*v[a]+v[b]]+s
    if t<8:
        s=t%2; j=t//2
        return [c(3,2,0 if j==3 else 1,s),c(3,2 if j<2 else 1,0,1-s),
                c(3 if j==0 else 2,1,0,s)]
    if t==8: return [c(4,3,2,0),c(3,2,1,0),c(2,1,0,0)]
    if t==9: return [c(5,4,3,1),c(4,3,2,1),c(3,2,1,1),c(2,1,0,1)]
    if t==10: return [u(3,1,0,0),u(2,1,0,0)]
    if t==11: return [u(1,1,0,0),u(4,1,0,0)]
    if t==12: return [c(2,1,0,0),u(1,2,0,1)]
    if t==13: return [c(3,2,1,0),c(2,1,0,0),u(3,3,0,1)]
    if t==14: return [c(3,2,1,1),c(2,1,0,1),u(2,3,0,1)]
    if t==15: return [c(4,3,2,1),c(3,2,1,1),c(2,1,0,1),u(4,4,0,1)]
    return [c(2,1,0,t-16)]

def test(path):
    objects=atoms()
    dense={physical(x):i for i,x in enumerate(objects)}
    count=0
    for line in path.read_text().splitlines():
        if not line or line[0] in 'pc':continue
        vs=list(map(int,line.split()))[:-1]
        xs=[(objects[abs(v)-1],int(v>0)) for v in vs]
        key=rule_key(xs)
        expected=[2*(abs(v)-1)+int(v>0) for v in vs]
        assert recover(ordinal(key))==key
        assert literal_decode(key,dense)==expected
        count+=1
    print(path,count,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:test(Path(p))
