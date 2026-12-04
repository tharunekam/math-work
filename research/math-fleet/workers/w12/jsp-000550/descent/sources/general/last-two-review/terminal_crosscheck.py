"""Independent AM-GM/determinant-strip enumeration, keeping every positive scale."""
from pathlib import Path
from collections import Counter
import json,sys
s=Path(__file__).resolve().parents[2]/'search2'
sys.path.insert(0,str(s))
from complete_directions_v3 import centered_data,root_bracket,directions,scale_roots
ans=[]
for a,b in [(1,3),(3,4)]:
    cap=10**13
    S=10**60;L=root_bracket(a,b,5,S);data=centered_data(5);count=Counter();sol=[]
    for p,q in directions(5,L,S,cap,count):
        count['directions']+=1
        for d in scale_roots(5,a,b,p,q,L,S,data,count,disjoint=False):
            x,y=d*q,d*p
            assert 3<=x<y
            assert a*y*(y*y-1)*(y*y-4)==b*x*(x*x-1)*(x*x-4)
            sol.append([x,y])
    assert sol==([[17,18]] if a==3 else [])
    ans.append(dict(a=a,b=b,positive_solutions=sol,counts=dict(count)))
print(json.dumps(ans,indent=2))
