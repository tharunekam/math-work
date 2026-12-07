"""Audit the literal decision packets using only Python's integer arithmetic."""
from collections import Counter
from pathlib import Path
import json
import re
import sys

ROOT = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
ROW = re.compile(r"def row(\d+) : Table :=\s*⟨(\d+),(\d+),(\[[^\]]*\]),(\[[^\]]*\]),(\[[^\]]*\]),\s*(\[[^\]]*\])⟩")
def numbers(s):
    return [int(t,0) for t in s[1:-1].split(",") if t]
def digit(word,index):
    return (word >> (4*index)) & 15

totals=Counter()
coverage=Counter()
accepted=set()
files=sorted(ROOT.glob("NineQuartetPage*.lean"))
assert len(files)==94
for source in files:
    rows=ROW.findall(source.read_text(encoding="utf-8"))
    assert len(rows)==5
    for identity,ks,ns,pairs,base,stars,cert in rows:
        identity,k,n=int(identity),int(ks),int(ns)
        assert identity not in accepted and k in (5,6)
        accepted.add(identity)
        pairs,base,stars,cert=map(numbers,(pairs,base,stars,cert))
        assert len(pairs)==9+n and len(stars)==n
        matrix=[[digit(row,j) for j in range(9+n)] for row in pairs]
        assert all(matrix[i][j]==matrix[j][i] for i in range(9+n) for j in range(i))
        internal=Counter(matrix[i][j] for j in range(9) for i in range(j))
        assert set(internal)==set(range(k))
        assert all(internal[z]==(base[z] if z<len(base) else 0) for z in range(16))
        raw=[Counter(matrix[j][9+i] for j in range(9)) for i in range(n)]
        assert all(digit(stars[i],z)==raw[i][z] for i in range(n) for z in range(16))
        pos=0
        for l in range(n):
            for h in range(l):
                for j in range(h):
                    for i in range(j):
                        rr=(i,j,h,l)
                        assert pos==i+j*(j-1)//2+h*(h-1)*(h-2)//6+l*(l-1)*(l-2)*(l-3)//24
                        p=(cert[pos//32] >> (13*(pos%32))) & 8191
                        a,b,c=(digit(p,z) for z in range(3))
                        mutual=Counter(matrix[9+rr[r]][9+rr[t]] for r in range(4) for t in range(r))
                        def weight(v):
                            return internal[v]+sum(raw[t][v] for t in rr)+mutual[v]
                        if p & 4096:
                            assert a>=k and b>=k and a!=b and weight(a)>0 and weight(b)>0
                            assert k>=6 or (c>=k and c not in (a,b) and weight(c)>0)
                            totals["eight_or_more"]+=1
                        else:
                            assert len({a,b,c})==3 and all(1<=weight(z)<=13 for z in (a,b,c))
                            totals["three_rare"]+=1
                        pos+=1
        coverage[pos]+=1
        totals["quartets"]+=pos
        totals["chart_pairs"]+=(9+n)*(8+n)//2
assert totals==dict(eight_or_more=200681,three_rare=42811,quartets=243492,chart_pairs=89363)
print(json.dumps({"status":"PASS","sources":len(files),"models":len(accepted),**totals},indent=2))
