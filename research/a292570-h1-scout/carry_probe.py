"""Small deterministic probe of fixed decimal carry templates, with a hard node cap."""
from itertools import combinations
from random import Random
import json
from pathlib import Path

FULL = (1 << 10) - 1
DIGITS = set("0123456789")
NODE_LIMIT = 400_000
nodes = 0

def decimal_digits(n):
    return list(map(int, reversed(str(n))))

def template(n, carry_mask):
    global nodes
    a = decimal_digits(n)
    output_caps = [1]*10
    over = carry_mask >> 9
    if over:
        repeated = 45-9*carry_mask.bit_count()
        if repeated not in (0,9): return
        output_caps[1] -= 1
        output_caps[repeated] += 1
    choices = []
    for i,x in enumerate(a):
        ci = ((carry_mask >> (i-1)) & 1) if i else 0
        co = (carry_mask >> i) & 1
        choices.append([(b,(x+b+ci)%10) for b in range(10)
                        if (x+b+ci)//10 == co and output_caps[(x+b+ci)%10]
                        and (i!=9 or b!=0) and (i!=9 or over or (x+b+ci)%10!=0)])
    if any(not c for c in choices): return
    b=[None]*10
    def solve(indices, used):
        global nodes
        if nodes >= NODE_LIMIT: raise RuntimeError('probe node limit')
        nodes += 1
        if not indices: return True
        options = [(len(c),i,c) for i in indices
                   for c in [[(y,z) for y,z in choices[i] if not ((used>>y)&1) and output_caps[z]]]]
        _, i, valid = min(options)
        rest = indices-{i}
        for y,z in valid:
            output_caps[z]-=1
            b[i]=y
            if solve(rest, used|(1<<y)): return True
            output_caps[z]+=1
        return False
    if solve(set(range(10)),0):
        m=sum(x*10**i for i,x in enumerate(b))
        assert 10**9<=m<10**10 and set(str(m))==DIGITS and DIGITS<=set(str(m+n))
        return m

simple_masks=[31<<i for i in range(6)] + [15<<6]
all_masks=simple_masks+[m for m in range(1024) if m not in simple_masks and
           (m.bit_count()==5 or (m>>9==1 and m.bit_count()==4))]
if __name__ == "__main__":
    rand=Random(292570)
    samples=[1023456789,9876543210,8976543210,9012345678,1234567890,9876504321]
    while len(samples)<160:
        d=rand.sample('0123456789',10)
        if d[0]!='0':samples.append(int(''.join(d)))
    summary={'tests':len(samples),'simple_solved':0,'all_masks_solved':0,'sample':[],'simple_failures':[]}
    for n in samples:
        for mask in all_masks:
            m=template(n,mask)
            if m:
                simple=mask in simple_masks
                summary['simple_solved']+=int(simple)
                summary['all_masks_solved']+=1
                if not simple: summary['simple_failures'].append(n)
                if n in samples[:6]:summary['sample'].append({'n':n,'m':m,'sum':n+m,'carry':mask,'one_run':simple})
                break
    summary['dfs_nodes']=nodes
    print(json.dumps(summary,indent=1))
