"""Verify restricted binary survivor budgets for the terminal stripe triples."""
import json
import sys
from collections import Counter
from pathlib import Path
fields = [3, 7, 23, 47, 769, 1103, 2207, 3167]
scale = 2**60
tail = json.loads(Path(sys.argv[1]).read_text())
base = [b+d for b,d in zip([148570814888488195, 148801162574507267],tail["uniform_extra_over_old_eight_field_tail"])]
fib = []
for p in fields:
    f=[0,1]
    for _ in range(2,193): f.append((f[-1]+f[-2])%p)
    fib.append(f)
def allpoints(parity):
    data=[]
    for h in range(6):
        for g in range(6):
            if ((h%3==0 and g%3==0) or int(h%3!=0 and g%3!=0)!=parity): continue
            for bi in range(2):
                for bj in range(2):
                    label=len(data)
                    data.append([tuple((f[2*h+12*i]+f[2*g+12*j]**2)%p for p,f in zip(fields,fib)) for i in range(bi,16,2) for j in range(bj,16,2)])
    assert len(data)==64 and all(len(v)==64 for v in data)
    return data
def solve(k,sig,mask):
    data=allpoints(k); low=(sig%3,sig//3%7,sig//21)
    live=[r for i,block in enumerate(data) if not(mask>>i&1) for r in block if all(r[j]!=low[j] for j in range(3))]
    target=1112-(4096*base[k]+scale-1)//scale+1
    # target is the least integer n with (n-1112)*S+4096*base[k]>0.
    assert (target-1112)*scale+4096*base[k]>0 and (target-1-1112)*scale+4096*base[k]<=0
    nodes=[0]*6;lower=4096
    def visit(rows,column):
        nonlocal lower
        nodes[column-3]+=1
        counts=[Counter(x[i] for x in rows) for i in range(column,8)]
        peaks=[max(c.values(),default=0) for c in counts]
        score=len(rows)-sum(peaks)
        if score>=target or column==8:
            lower=min(lower,score)
            return score>=target
        tail=sum(peaks[1:])
        for v,n in counts[0].most_common():
            if len(rows)-n-tail>=target:
                lower=min(lower,len(rows)-n-tail);break
            if not visit([x for x in rows if x[column]!=v],column+1):return False
        return True
    positive=visit(live,3)
    return {"k":k,"signature":sig,"binary_mask":str(mask),"live":len(live),"target":target,"positive":positive,"proved_floor":lower,"nodes":nodes}
rows=[]
for filename in sys.argv[2:]:
    ls=[line.split() for line in Path(filename).read_text().splitlines() if line.startswith('pending55')]
    keys=sorted(set((int(r[1]),int(r[5]),int(r[9])) for r in ls))
    rows.append({"file":filename,"terminal":len(ls),"keys":keys})
datasets=sorted(set(k for r in rows for k in r["keys"]))
out=[solve(*key) for key in datasets]
assert all(x["positive"] for x in out)
print(json.dumps({"inputs":rows,"checks":out},sort_keys=True))
