"""Find inclusion of optimal old subintervals for every pair of tabulated cutoffs."""
import json,sys
from collections import Counter
from pathlib import Path
from ancestry import read_table
def compute(path):
    blocks=list(read_table(path))
    ids=[{row:i for i,row in enumerate(rows)}for ps,H,rows in blocks]
    depths=[]
    best=None;summary=[]; coverh=Counter();pairs=0;edges=0
    for n,(ps,H,phases) in enumerate(blocks):
        pair_count=[0]*n; child_count=[0]*n; ds=[]
        near=Counter()
        for i,v in enumerate(phases):
            last=-1;survivors=[True]*(H+2)
            history=[(ps[-1],i+1,0,H+1)]
            for k,(p,a) in enumerate(zip(ps[:-1],v[:-1])):
                for j in range(a,H+2,p):survivors[j]=False
                if k==0:continue
                oldps,old,oldphases=blocks[k-1]
                assert oldps[-1]==p
                end=0;count=0
                for z in range(1,H+2):
                    if not survivors[z]:continue
                    assert z-end<=old+1
                    if z-end==old+1:
                        j=ids[k-1][tuple((a-end)%b for a,b in zip(v,oldps))]
                        oldchain=depths[k-1][j]
                        if len(oldchain)+1>len(history):
                            history=[(c,h,l+end,r+end)for c,h,l,r in oldchain]+[(ps[-1],i+1,0,H+1)]
                        count+=1
                    end=z
                if count:
                    last=p;pair_count[k-1]+=count;child_count[k-1]+=1
            near[last]+=1; ds.append(history)
            if best is None or len(history)>len(best):best=history
        depths.append(ds)
        coverh.update(map(len,ds));edges+=sum(pair_count);pairs+=sum(c>0 for c in pair_count)
        summary.append(dict(prime=ps[-1],gap_width=H+1,maximizers=len(phases),
            closest_lower_cutoff_with_contained_optimum=dict(sorted(near.items())),
            longest_chain_length=max(map(len,ds)),edge_counts_by_cutoff=pair_count,
            child_counts_by_cutoff=child_count))
    return dict(table='https://arxiv.org/src/1611.03310v2/anc/remainders.txt',cutoffs=len(blocks),
        cutoff_pairs=len(blocks)*(len(blocks)-1)//2,cutoff_pairs_with_containment=pairs,
        counted_normalized_embedded_gaps=edges,chain_length_histogram=dict(coverh),
        longest_chain=best,per_cutoff=summary)
if __name__=='__main__':print(json.dumps(compute(Path(sys.argv[1])),separators=(',',':')))
