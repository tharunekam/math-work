"""Rebuild the rational vertex set, replay every extreme half, and classify all equality cases."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
GRAPH=json.loads((ROOT.parent/"graph-audit.json").read_text())
EDGES=GRAPH["edges"]
CERT=json.loads((ROOT/"receipt.json").read_text())
CUT=json.loads((ROOT/"cut-order.json").read_text())

def rows(text):
    return [list(map(int,line.split())) for line in text.splitlines()]

def run(binary, head, records):
    src=head+"\n"+"".join(" ".join(map(str,row))+"\n" for row in records)
    return subprocess.run([binary],input=src,text=True,check=True,capture_output=True)

def check_facets():
    adj=[0]*16
    for i,j in EDGES:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    independent = {m for m in range(1 << 16) if all(not (m >> i & 1) or not (adj[i] & m) for i in range(16))}
    maximal = {m for m in independent if all(m >> i & 1 or (m|(1<<i)) not in independent for i in range(16))}
    assert maximal == set(GRAPH["maximal_independent_masks"])
    ident=[[int(i==j) for j in range(16)] for i in range(16)]
    expected=ident+[[2-5*(m >> j & 1) for j in range(16)] for m in maximal]
    expected += [[1 if j<8 else -1 for j in range(16)],
                 [(0x6a00 >> j & 1)-(0x9500 >> j & 1) for j in range(16)]]
    assert sorted(expected)==sorted(CUT["rows"]) and len(expected)==48
    # An exact strictly interior capacity proves full dimension at every clipping stage.
    w=[373,2085,469,1829,341,2021,1989,165,501,1845,197,549,453,261,261,181]
    assert all(sum(x*y for x,y in zip(w,h))>0 for h in expected)
    return adj

def balanced_pentagon(w,adj):
    support=sum(1<<i for i,x in enumerate(w) if x)
    classes={}
    for i,x in enumerate(w):
        if x:
            key=adj[i]&support
            classes[key]=classes.get(key,0) | (1<<i)
    if len(classes)!=5:
        return False
    total=sum(w)
    for nb,mask in classes.items():
        if 5*sum(x for i,x in enumerate(w) if mask >> i & 1)!=total:
            return False
        if sum(bool(nb&v) for v in classes.values())!=2:
            return False
        if any((nb & v) not in (0,v) for v in classes.values()):
            return False
    return True

def main():
    adj=check_facets()
    points=[]; expected=[]
    for chunk in CERT["chunks"]:
        raw=(ROOT/chunk["file"]).read_bytes()
        assert sha256(raw).hexdigest()==chunk["sha256"] and len(points)==chunk["start"]
        lines=raw.decode().splitlines()
        assert len(lines)==chunk["count"]
        for line in lines:
            p,v=line.split(" | ")
            points.append(list(map(int,p.split())))
            expected.append(list(map(int,v.split())))
    assert points==sorted(points) and len(set(map(tuple,points)))==len(points)==CERT["vertex_count"]
    with tempfile.TemporaryDirectory() as tmp:
        b=Path(tmp)
        for name in ("clip","minima"):
            subprocess.run(["c++","-std=c++20","-O3","-Wall","-Wextra","-pedantic",
                            str(ROOT/(name+".cpp")),"-o",str(b/name)],check=True)
        p=run(b/"clip","16 48",CUT["rows"])
        assert rows(p.stdout)==points and rows(p.stderr)==CUT["steps"]
        p=run(b/"minima",f"16 {len(EDGES)} {len(points)}",EDGES+points)
        assert rows(p.stdout)==expected
    equality=Counter()
    interiorS=[]; interiorP=[]
    supports=Counter()
    for w,(single,sm,sj,pair,pm,pj) in zip(points,expected):
        size=sum(x>0 for x in w); supports[size]+=1
        t=sum(w); s=Fraction(single,t*t); p=Fraction(pair,t*t)
        assert s<=Fraction(1,25) and p<=Fraction(2,25)
        at=s==Fraction(1,25)
        assert at==(p==Fraction(2,25))==balanced_pentagon(w,adj)
        if at: equality[size]+=1
        else: interiorS.append(s); interiorP.append(p)
        for paired,target,m,j in ((False,single,sm,sj),(True,pair,pm,pj)):
            assert not (m >> j & 1)
            weights=[2*x*(m >> k & 1) for k,x in enumerate(w)]
            weights[j]=t-sum(weights)
            assert sum(weights)==t and all(0<=x<=2*y for x,y in zip(weights,w))
            cost=2*sum(weights[i]*weights[k] for i,k in EDGES)
            if paired:
                cost+=2*sum((2*w[i]-weights[i])*(2*w[k]-weights[k]) for i,k in EDGES)
            assert cost==4*target
    assert sum(equality.values())==CERT["both_thresholds_attained"]==102
    assert {str(k):v for k,v in sorted(equality.items())}==CERT["boundary_support_sizes"]
    assert {str(k):v for k,v in sorted(supports.items())}==CERT["vertices_by_support"]
    assert (max(interiorS),interiorS.count(max(interiorS)))==(Fraction(7,225),180)
    assert (max(interiorP),interiorP.count(max(interiorP)))==(Fraction(61,900),48)
    print(json.dumps({"vertices":len(points),"balanced_pentagons":sum(equality.values()),
                      "maximum_other_single":"7/225","maximum_other_pair":"61/900",
                      "clipping_steps":len(CUT["steps"]),"result":"all integer checks passed"},indent=2))

if __name__=="__main__":
    main()
