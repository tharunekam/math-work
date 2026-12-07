"""Exact certificates using the stronger integral endpoint and two choices of missing-face cost."""
import json
from itertools import permutations
import block
import certify

def run(coefficient):
    def score(v):
        t,a,b,c,d=v
        cost=a*(t-b)**2+b*(t-c)**2+c*(t-d)**2+d*(t-a)**2
        return 3*cost+coefficient*a*b*d-t**3+max(t-a-b-c-d,0)**3
    block.score=score
    rows=[]
    for p in permutations(range(4)):
        leaves=certify.verify(block.cone(p),0,'')
        rows.append({'order':p,'leaves':leaves})
    return {'coefficient':coefficient,'simplexes':len(rows),'leaves':sum(len(r['leaves']) for r in rows),'max_depth':max(y[1] for r in rows for y in r['leaves']),'certificates':rows}
if __name__=='__main__':print(json.dumps([run(6),run(2)],indent=2))
