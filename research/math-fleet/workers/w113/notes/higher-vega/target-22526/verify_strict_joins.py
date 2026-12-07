"""Check strict sparse halves with positive weight on a nonextremal ray of any join."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
HOST_EDGES = {
    (0,2), (0,3), (1,3), (1,4), (2,4),
    (0,5), (0,8), (1,5), (1,8), (2,6), (2,9), (3,6), (3,9), (4,7), (4,10),
    (5,6), (6,7), (7,8), (8,9), (9,10), (5,10),
    (5,11), (7,11), (9,11), (11,12), (6,12), (8,12), (10,12),
}
MAPS = {
    22510: [0,0,10,2,5,5,8,9,11,4,7],
    22382: [0,0,10,2,5,8,9,11,4,7],
    22522: [0,10,2,2,5,9,8,9,11,4,7],
}
PUBLISHED_THEOREM_BLOB = "64e92b6e300ca963f58f6c3ecfdf475ed98369f5"

def read(name):
    return json.loads((HERE / name).read_text())

def adjacent(a,b):
    if a>b:
        return adjacent(b,a)
    if a==b:
        return False
    if b<8:
        return 3<=b-a<=5
    if a<8:
        return b<14 and (b-8)%3==a//3
    if b<14:
        return b-a in (1,5)
    if a<14:
        return (a-8)%2==b-14
    return True

def decode(v,code):
    mask,pivot=divmod(code,len(v)+1)
    assert 0<=mask<1<<len(v) and not(mask>>pivot&1)
    y=[2*x*(mask>>j&1) for j,x in enumerate(v)]
    if pivot<len(v):
        y[pivot]=sum(v)-sum(y)
    assert sum(y)==sum(v) and all(0<=x<=2*b for x,b in zip(y,v,strict=True))
    return y

def controls(W, terms, N):
    n=len(W)
    Q=[[0]*(i+1) for i in range(n)]
    mass=[sum(v) for v in W]
    assert terms
    for item in terms:
        mult=int(item["weight"])
        assert mult>0
        Y=[decode(w,c) for w,c in zip(W,item["endpoint"],strict=True)]
        D=[[sum(y[k] for k in row) for row in N] for y in Y]
        for i in range(n):
            for j in range(i+1):
                prod=sum(a*b for a,b in zip(Y[i],D[j],strict=True))
                Q[i][j]+=mult*(4*mass[i]*mass[j]-25*prod)
    assert all(value>=0 for row in Q for value in row)
    return Q

def table(codes):
    return [{"weight":"1","endpoint":codes}]

def occupied_mask(W,sites):
    return sum(1<<s for j,s in enumerate(sites) if any(w[j] for w in W))

def five_product(mask):
    sites=[i for i in range(16) if mask>>i&1]
    neighborhoods={v:frozenset(u for u in sites if adjacent(u,v)) for v in sites}
    groups={N:frozenset(v for v in sites if neighborhoods[v]==N) for N in neighborhoods.values()}
    if len(groups)!=5:
        return False
    for N,C in groups.items():
        touching=[D for D in groups.values() if N&D]
        if C&N or len(touching)!=2 or any(not D<=N for D in touching):
            return False
    return True

def authenticate_maps(theorem):
    raw=theorem.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==PUBLISHED_THEOREM_BLOB
    for mask,pictures in MAPS.items():
        occupied=[i for i in range(16) if mask>>i&1]
        phi=dict(zip(occupied,pictures,strict=True))
        assert set(pictures)=={0,2,4,5,7,8,9,10,11}
        assert all(tuple(sorted([phi[a],phi[b]])) in HOST_EDGES
                   for a in occupied for b in occupied if a<b and adjacent(a,b))

def run(p, extra):
    W=p["extremeRays"]
    sharps=p["sharp"]
    C=[W[i] for i in sharps]
    sites=p["sites"]
    N=[[j for j,v in enumerate(sites) if adjacent(u,v)] for u in sites]
    extra={r["i"]:r for r in extra}
    tally={"flag":p["flag"],"nonextremalJoins":0,"diagonalStrict":0,"stratified":0,
           "strictMixedPatterns":0,"physicalHomomorphismPatterns":0,"moreHulls":0,"moreFullDimensional":0}
    for i,(w,base) in enumerate(zip(W,p["policies"],strict=True)):
        if i in sharps:
            continue
        tally["nonextremalJoins"]+=1
        donor=extra.pop(i,None)
        if donor is None or "terms" in donor:
            terms=(base.get("terms") or table(base["codes"])) if donor is None else donor["terms"]
            assert controls(C+[w],terms,N)[-1][-1]>0
            tally["diagonalStrict"]+=1
            continue
        tally["stratified"]+=1
        accepted=set()
        for row in donor["strata"]:
            ids=[j for j in range(len(C)) if row["mask"]>>j&1]+[len(C)]
            Q=controls([C[j] if j<len(C) else w for j in ids],row["terms"],N)
            for m in range(1<<len(C)):
                if m&~row["mask"]:
                    continue
                active=[k for k,j in enumerate(ids) if j==len(C) or m>>j&1]
                if any(Q[j][l]>0 for j in active for l in active if l<=j):
                    accepted.add(m)
        for m in range(1<<len(C)):
            if m in accepted:
                tally["strictMixedPatterns"]+=1
                continue
            occupancy=occupied_mask([C[j] for j in range(len(C)) if m>>j&1]+[w],sites)
            assert any(occupancy & ~mask == 0 for mask in MAPS)
            assert not five_product(occupancy)
            tally["physicalHomomorphismPatterns"]+=1
    assert not extra
    # The corresponding exact ranks and all weak mixed controls are independently
    # certified by verify-sharp-hull-joins.mjs on these same immutable hulls.
    ranks=next(row["hulls"]["sizes"] for row in read("sharp-hull-join-receipt.json")
               if row["single"]["flag"]==p["flag"])
    hulls=[h for g in p["hullGroups"] for h in g["hulls"]]
    for hull,(size,d) in zip(hulls,ranks,strict=True):
        assert len(hull)==size
        if all(i in sharps or controls([W[i]],table([code]),N)[0][0]>0 for i,code in hull):
            tally["moreHulls"]+=1
            tally["moreFullDimensional"]+=(d==11)
    return tally

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--classification",type=Path,default=HERE.parents[2]/"release/all-weightings/Vega13-equality.md")
    args=ap.parse_args()
    authenticate_maps(args.classification)
    rows=[run(read("sharp-joins-"+str(q["flag"])+".json"),q["rows"]) for q in read("sharp-join-strict-selectors.json")]
    print(json.dumps(rows,indent=2))
