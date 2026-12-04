"""Exactly rank all 23×29×31 residue choices for the observed mod-1938 base.

Every priority uses the full shift-weight data for the indicated interval. All
candidate cells have the same full modulus, making their normalized comparisons
equivalent to comparing retained weight. Previously exhausted two-prime parents
can be excluded explicitly.
"""
import json,math,sys
from verify_candidate import sums
lo,hi=50_000_000_000_001,1_200_000_000_000_000
base=1938;r0=1921
xs=[]
for x in sums(hi):
    if math.gcd(r0-x,base)!=1:continue
    a,b=max(3,lo-x),hi-x
    w=round(64*(b-a+1)/(hi-lo+1)*math.log((hi+lo)/2)/math.log((a+b)/2))
    xs.append((x%23,x%29,x%31,w))
rows=[]
for r29 in range(29):
 for r31 in range(31):
    b=r0+base*((r29-r0)*pow(base,-1,29)%29)
    b+=base*29*((r31-b)*pow(base*29,-1,31)%31)
    live=[(u,w) for u,v,y,w in xs if v!=r29 and y!=r31]
    total=len(live);W=sum(w for u,w in live)
    bins=[0]*23;mass=[0]*23
    for u,w in live:bins[u]+=1;mass[u]+=w
    for r23 in range(23):
        r=b+1742262*((r23-b)*pow(1742262,-1,23)%23)
        assert (r%23,r%29,r%31)==(r23,r29,r31)
        rows.append({'r':r,'r23':r23,'r29':r29,'r31':r31,'shifts':total-bins[r23],'weight64':W-mass[r23]})
rows.sort(key=lambda j:(j['weight64'],j['shifts'],j['r']))
blocked={(1,8),(2,8),(1,3)}
leaders=[]
for rank,row in enumerate(rows,1):
 if (row['r29'],row['r31']) not in blocked:
    leaders.append(dict(rank=rank,**row))
 if len(leaders)==48:break
print(json.dumps({'lo':lo,'hi':hi,'modulus':40072026,'base':1938,'base_residue':1921,'families_ranked':len(rows),'excluded_two_prime_residues':sorted(blocked),'leaders':leaders},indent=2))
