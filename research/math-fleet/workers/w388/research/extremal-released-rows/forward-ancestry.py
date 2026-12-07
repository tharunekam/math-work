"""Independently reinsert both exterior-residue choices into every normalized peak."""
from pathlib import Path
from collections import Counter
import json,sys
from ancestry import read_table
def adjacent(primes,row,z,sign,selected,q):
    while any((z-a)%p==0 for a,p in zip(row,primes)) or z%q==selected:
        z+=sign
    return z
def verify(path,backward):
    blocks=list(read_table(path)); out=[]
    for (ps,H,old),(primes,H1,new),reference in zip(blocks,blocks[1:],backward):
        q=primes[-1]
        ids={v:i+1 for i,v in enumerate(new)}
        counts=Counter(); edges=[]; local_witness=None; high=0
        for i,row in enumerate(old,1):
            parent_high=0
            for selected in set([0,(H+1)%q]):
                a=adjacent(ps,row,0,-1,selected,q)
                b=adjacent(ps,row,H+1,1,selected,q)
                width=b-a
                assert H+1 < width <= H1+1
                parent_high=max(parent_high,width)
                if width>high:
                    high=width;local_witness=dict(old_row=i,selected_residue=selected,left=a,right=b)
                if width==H1+1:
                    phase=tuple((v-a)%p for v,p in zip((*row,selected),primes))
                    edges.append((i,ids[phase],-a))
            counts[parent_high]+=1
        assert sorted(edges)==sorted(map(tuple,reference['ancestry_edges'])),(q,edges,reference)
        out.append(dict(prime=q,previous_prime=ps[-1],old_gap=H+1,new_gap=H1+1,
            best_possible_gap_containing_an_old_maximum=high,shortfall=H1+1-high,
            parent_best_hist=dict(sorted(counts.items())),witness=local_witness))
    return out
if __name__=='__main__':
    data=verify(Path(sys.argv[1]),json.loads(Path(sys.argv[2]).read_bytes())['transitions'])
    print(json.dumps(data,indent=2))
