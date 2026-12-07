"""Enumerate 7-character models of the regular 32-mark orbit over F3 in ambient dimension seven."""
from itertools import combinations
import json
from pathlib import Path
import sys

def bitset(xs):return sum(1<<x for x in xs)
def parity(v):return v.bit_count()%2
def translations(xs):return min(bitset(c^g for c in xs) for g in xs)
def cell_groups(lines):
    result=[]
    for a,b,_ in lines:
        result.append([bitset(c for c in range(32) if parity(a&c)+2*parity(b&c)==d) for d in range(4)])
    return result
def geometry(chars,lines):
    pts=[tuple(1 if not parity(g&c) else 2 for c in chars) for g in range(32)]
    def norm(p):
        sign=next(x for x in p if x);return tuple(x*sign%3 for x in p)
    labels=set(map(norm,pts));assert len(labels)==32
    hosts=[]
    for a,b,c in lines:
        seen=set()
        for t in range(32):
            block={t,t^a,t^b,t^c}
            if t in seen:continue
            seen.update(block)
            vs=[pts[x] for x in sorted(block)[:3]]
            axes={norm(tuple((i*x+j*y+k*z)%3 for x,y,z in zip(*vs))) for i in range(3) for j in range(3) for k in range(3) if i or j or k}
            if len(axes)!=13 or axes&labels!={norm(pts[x]) for x in block}:return False
            if any((axes&q)-labels for q in hosts):return False
            hosts.append(axes)
    assert len(hosts)==72
    return True
def main():
    j=json.loads(Path(sys.argv[1]).read_bytes());specs=[c['binary_lines'] for c in j['GL_classes']]
    cosets=list(map(cell_groups,specs))
    counts=[[0,0] for _ in specs];models=[[] for _ in specs];fullrank=0;total=0
    for tail in combinations(range(1,32),6):
        chars=(0,*tail);bits=1+bitset(tail)
        if translations(chars)!=bits:continue
        total+=1
        if any(not any(parity(c&g) for c in tail) for g in range(1,32)):continue
        fullrank+=1
        for i,part in enumerate(cosets):
            if all(sum(bool(v&bits) for v in row)==3 for row in part):
                counts[i][0]+=1
                if geometry(chars,specs[i]):
                    counts[i][1]+=1;models[i].append(list(chars))
    print(json.dumps({'character_sets_mod_shift':total,'projectively_injective':fullrank,
        'counts_rank_three_quadrangles_then_disjoint_ordinaries':counts,'surviving_coordinates':models}))
if __name__=='__main__':main()
