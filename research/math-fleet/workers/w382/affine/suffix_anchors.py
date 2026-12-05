"""Share a rational suffix bound among all left masks containing its required points."""
from collections import Counter
import json
from pathlib import Path

WIDTH = 45
CAPS = {4:3, 12:8, 18:11, 24:14}

def footprint(tree, suffix_limit):
    """Every leaf gives one integer inequality in the selected left coordinates."""
    conditions = []
    def visit(node, yes, no):
        if node[0] == "s":
            _, j, on, off = node
            assert WIDTH <= j < 2*WIDTH
            bit = 1 << (j-WIDTH)
            assert not (yes|no) & bit
            visit(on,yes|bit,no)
            visit(off,yes,no|bit)
            return
        kind, den, rows = node
        assert kind=="l" and isinstance(den,int) and den>=0
        coeff=[0]*(2*WIDTH)
        cost=0
        for start,step,size,cap,weight in rows:
            assert CAPS[size]==cap and weight>0 and step>0 and start>=0 and start+(size-1)*step<2*WIDTH
            cost+=weight*cap
            for i in range(start,start+step*size,step):
                coeff[i]+=weight
        slack=sum(max(0,den-v) for i,v in enumerate(coeff[WIDTH:]) if not(no>>i&1))
        bonus=sum(max(0,v-den) for i,v in enumerate(coeff[WIDTH:]) if yes>>i&1)
        required=1+cost+slack-bonus-(suffix_limit+1)*den
        conditions.append((coeff[:WIDTH],required))
    visit(tree,0,0)
    return conditions

def shrink(mask, conditions, order):
    selected=[i for i in range(WIDTH) if mask>>i&1]
    margins=[sum(row[i] for i in selected)-threshold for row,threshold in conditions]
    assert min(margins)>=0
    for i in order:
        if not mask>>i&1:continue
        if all(row[i]<=margin for (row,_),margin in zip(conditions,margins)):
            mask^=1<<i
            for j,(row,_) in enumerate(conditions):margins[j]-=row[i]
    return mask

def valid(anchor, conditions):
    return all(sum(row[i] for i in range(WIDTH) if anchor>>i&1)>=req for row,req in conditions)

def candidates(mask, tree, goal):
    conditions=footprint(tree,goal)
    costs=[sum(row[i] for row,_ in conditions) for i in range(WIDTH)]
    orders=[range(WIDTH),reversed(range(WIDTH)),sorted(range(WIDTH),key=lambda i:costs[i]),
            sorted(range(WIDTH),key=lambda i:(costs[i],-i))]
    results={shrink(mask,conditions,order) for order in orders}
    assert all(valid(a,conditions) and a&mask==a for a in results)
    return sorted(results)

def audit(input_file, population, suffix, masks_file):
    import numpy as np
    words=np.fromfile(masks_file,dtype='<u8')
    assert len(words)>0 and np.all(words[:-1]<words[1:])
    assert all(int(m).bit_count()==population for m in words)
    records=[];seen=np.zeros(len(words),dtype=bool)
    for line in input_file.read_text().splitlines():
        item=json.loads(line)
        mask,tree=item["mask"],item["tree"]
        assert mask.bit_count()==population
        anchors=candidates(mask,tree,suffix)
        coverage={a:(words & np.uint64(a))==a for a in anchors}
        for a in anchors:
            fresh=np.count_nonzero(coverage[a] & ~seen)
            if fresh:
                records.append({"anchor":a,"source":mask,"suffix_bound":suffix,
                                "contains":int(np.count_nonzero(coverage[a])),"new":int(fresh)})
                seen|=coverage[a]
    return dict(left_population=population,right_cap=suffix,catalogue=len(words),covered=int(seen.sum()),
                anchor_population=sorted(Counter(r["anchor"].bit_count() for r in records).items()),
                records=records)

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("samples",type=Path);p.add_argument("words",type=Path)
    p.add_argument("--size",type=int,default=22);p.add_argument("--suffix",type=int,default=18)
    args=p.parse_args()
    print(json.dumps(audit(args.samples,args.size,args.suffix,args.words),indent=2))
