"""Prune the binary-tree attachment orbits before adding any leaf-leaf edge."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
from leaf_attachments import patterns, degree_tuple, transpose
from excess_partition import PERMS, ROWS, rows

def siblings_distance(i,j):
    return 0 if i==j else 2*(i^j).bit_length()

def far_enough(p, mask):
    """Cycles using two leaf attachments and a path of extra vertices.

    An extra on this side can be reached by several leaves. Short cycle
    obstructions already arise before the opposite tree has any attachments.
    """
    adj=[[] for _ in range(8)]
    for i,row in enumerate(rows(mask)):
        for j in range(4):
            if row>>j&1:
                adj[i].append(4+j);adj[4+j].append(i)
    dist=[]
    for root in range(4):
        d=[100]*8;d[root]=0;q=[root]
        for v in q:
            for w in adj[v]:
                if d[w]==100:d[w]=d[v]+1;q.append(w)
        dist.append(d)
    loc=[(j,i) for j,mask0 in enumerate(p) for i in range(4) if mask0>>i&1]
    for i,(a,u) in enumerate(loc):
        for b,v in loc[i+1:]:
            if a==b and u==v:raise ValueError('Repeated edge')
            if siblings_distance(a,b)+dist[u][v]+2<10:return False
    return True

@lru_cache(None)
def survivors(mask):
    return tuple(p for p in patterns(degree_tuple(mask)) if far_enough(p,mask))

def tree_canon(leaves):
    if len(leaves)==1:return tuple(leaves)
    left=tree_canon(leaves[:len(leaves)//2]);right=tree_canon(leaves[len(leaves)//2:])
    return min(left,right)+max(left,right)

def autos(mask):
    rs=rows(mask);return [(rp,cp) for rp in PERMS for cp in PERMS
                          if all(rs[rp[i]]==ROWS[cp][rs[i]] for i in range(4))]

def project_pattern(p, perm):
    return tree_canon(tuple(ROWS[perm][x] for x in p))

def representatives(mask):
    A=survivors(mask);B=survivors(transpose(mask));group=autos(mask)
    a_maps={rp:{a:project_pattern(a,rp) for a in A} for rp in set(r for r,_ in group)}
    b_maps={cp:{b:project_pattern(b,cp) for b in B} for cp in set(c for _,c in group)}
    for a in A:
        if any(mp[a]<a for mp in a_maps.values()):continue
        keep=[c for r,c in group if a_maps[r][a]==a]
        for b in B:
            if all(b_maps[c][b]>=b for c in keep):yield a,b

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser();cli.add_argument('--mask',type=int,required=True);cli.add_argument('--out',type=Path)
    o=cli.parse_args()
    if o.out:
        with o.out.open('w') as f:
            for a,b in representatives(o.mask):
                f.write(str(o.mask)+' '+''.join(format(x,'x') for x in a)+' '+''.join(format(x,'x') for x in b)+'\n')
    else:print(o.mask,len(survivors(o.mask)),len(survivors(transpose(o.mask))),sum(1 for _ in representatives(o.mask)))
