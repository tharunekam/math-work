"""Build and verify an exhaustive list of all unit cubic Gold twists through degree 126."""
import json, sys
from pathlib import Path
from math import gcd
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from range import Field, residual

def cases(n):
    N=(1<<n)-1
    for s in range(2,n//2,2):
        if gcd(s,n)!=2:
            continue
        for t in (1,2):
            if gcd(N,(1<<s)+1+(N//3)*t)==1:
                yield n,s,t

def fields():
    return range(14,127,4)

if __name__=='__main__':
    if sys.argv[1]=='inputs':
        for n in fields():
            F=Field(n)
            for _,s,t in cases(n):
                print(n,s,t,F.mod,pow((1<<s)+1,-1,F.N),F.w,flush=True)
    elif sys.argv[1]=='verify':
        rows=[json.loads(line) for line in Path(sys.argv[2]).read_text().splitlines()]
        expected={k for n in fields() for k in cases(n)}
        seen={(r["n"],r["s"],r["t"]):r for r in rows}
        assert len(rows)==len(seen) and set(seen)==expected
        for n in fields():
            F=Field(n)
            for k in cases(n): F.verify(seen[k])
        assert all(not residual(130,s) for s in range(2,29,2))
        print(f"All {len(rows)} unit cases verified, across {len(fields())} degrees 14 through 126.")
        print("All subsequent degrees certified by the cubic bound when the short Gold index is at most 28.")
