import base64
import hashlib
import zlib
import itertools
import json
import sys

def add(a,b):
    out=0
    for i in range(7):
        out+=((a%3+b%3)%3)*3**i
        a//=3
        b//=3
    return out

def minus(a,b): return add(a,add(b,b))
def axis(a,b): return min(minus(a,b),minus(b,a))

def build(c):
    def point(i,p):
        h=0
        for x in c["rows"][i]: h=3*h+x
        return 3*h+(c["phases"][i]+p)%3
    out={1:0}
    for i,j,k in c["specification"]:
        pts=[point(i,0),point(j,0),point(k,1)]
        tot=add(pts[0],add(*pts[1:]))
        for a,b in itertools.combinations(pts,2):
            d=axis(a,b)
            assert d not in out
            out[d]=tot
    assert len(out)==109
    return out

def install(D,k):
    d,t=divmod(k,2187)
    for x in [d,axis(0,add(d,t)),axis(0,minus(d,t))]:
        assert x not in D or D[x]==t
        D[x]=t

def close(seed,D):
    S=set(seed)
    while len(S)<28:
        nextS=set(S)
        for a,b in itertools.combinations(sorted(S,reverse=True),2):
            t=D.get(axis(a,b))
            if t is not None:
                nextS.add(minus(t,add(a,b)))
        if S==nextS: break
        S=nextS
    return S

def verify(p,mask):
    rows=[]
    for q in p["cases"]:
        D=build(p["original_coordinate_catalogue"])
        for k in q["assumptions"]: install(D,k)
        steps=[]
        for s in q["steps"]:
            X,Y=[close(seed,D) for seed in s["source_seeds"]]
            assert 4<=len(X)<28 and 4<=len(Y)<28
            tri=s["shared"]
            assert len(set(tri))==3 and set(tri)<=X&Y
            Z=close(X|Y,D)
            assert len(Z)>=28
            t=add(tri[0],add(*tri[1:]))
            d=min(axis(a,b) for a,b in itertools.combinations(tri,2))
            assert s["forced"]==2187*d+t
            install(D,s["forced"])
            steps.append([len(X),len(Y),len(X&Y),len(Z),[d,t]])
        final=q["terminal"]
        if final["kind"]=="earlier_signed_absence":
            k=final["signed"]
            d,t=divmod(k,2187)
            assert D[d]==t and mask[k//8] & (1<<(k%8))
            rows.append({"assumptions":[divmod(k,2187) for k in q["assumptions"]],"physical_planes":steps,"terminal":"earlier_signed_absence","forced":[d,t]})
            continue
        A=close(final["seed"],D)
        if final["kind"]=="closed":
            assert 3<len(A)==final["exact_size"]<27
            for a,b in itertools.combinations(A,2):
                assert axis(a,b) in D and minus(D[axis(a,b)],add(a,b)) in A
        else: assert final["kind"]=="over" and len(A)>=28
        rows.append({"assumptions":[divmod(k,2187) for k in q["assumptions"]],"physical_planes":steps,"terminal_size":len(A),"terminal":final["kind"]})
    return rows

if __name__=="__main__":
    with open(sys.argv[1]) as f: packet=json.load(f)
    with open(sys.argv[2]) as f: base=json.load(f)
    mask=zlib.decompress(base64.b64decode(base["baseline_mask_zlib_base64"]))
    assert hashlib.sha256(mask).hexdigest()==packet["exceptional_bound_sha256"]
    print(json.dumps(verify(packet,mask),separators=(",",":")))
