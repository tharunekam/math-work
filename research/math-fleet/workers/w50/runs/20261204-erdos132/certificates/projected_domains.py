"""Compose canonical obstruction cylinders on the common 4096-profile domain.

Each returned region has a catalogue group, ordered old sites and an inverse
palette. Its integer bitmap is reconstructed from canonical cell values.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, groupby
import lzma
from pathlib import Path

from emit_projection_adapters import read_rows
from emit_projection_cells import read_groups


class Domains:
    def __init__(self, folder):
        self.models = [r.split()[3] for r in (folder/'models.tsv').read_text().splitlines()]
        self.groups = read_groups(folder/'canonical-projection-cells.tsv.xz')
        self.group_ids = {key:i for i,(key,_) in enumerate(self.groups)}
        self.columns = [[sum(1<<v for v in range(4096) if (v>>(2*i))&3==c)
                         for c in range(4)] for i in range(6)]
        self.adapters = {}
        for k,p,b,x,c,cb,cx,cc,o,pal in read_rows(folder/'canonical-projection-adapters.tsv.xz'):
            g = self.group_ids[(k,p,cb,cx,cc)]
            forward=[(pal>>(2*i))&3 for i in range(4)]
            inverse=sum(forward.index(c)<<(2*c) for c in range(4))
            self.adapters[k,p,b,x,c]=g,o,inverse
        self.table = defaultdict(lambda: [0,defaultdict(int)])
        with lzma.open(folder/'reduced-sp.tsv.xz','rt') as lines:
            for line in lines:
                t,*nums=line.split()
                r,x,*tail=map(int,nums)
                if t=='S':self.table[r][0] |= 1<<x
                elif t=='P':
                    y,c=tail;self.table[r][1][x,c] |= 1<<y
                else:raise ValueError(t)
        self.sites=[tuple(i for i in range(6) if s>>i&1) for s in range(64)]
        self.edges = {p:i for i,p in enumerate(combinations(range(6),2))}

    @lru_cache(maxsize=4096)
    def base(self, root, subset):
        digits=self.models[root]
        return sum(int(digits[self.edges[a,b]])<<(2*j)
                   for j,(a,b) in enumerate(combinations(self.sites[subset],2)))

    def signature(self,root,subset,x,c):
        sites=self.sites[subset]
        pair=x is not None
        raw=sum(((x>>(2*v))&3)<<(2*j) for j,v in enumerate(sites)) if pair else 0
        g,order,palette=self.adapters[len(sites),pair,self.base(root,subset),raw,c]
        placement=sum(sites[(order>>(3*i))&7]<<(3*i) for i in range(len(sites)))
        return g,placement,palette

    @lru_cache(maxsize=None)
    def bits(self,g,placement,palette):
        (k,*_),values=self.groups[g]
        out=0
        for y,_ in values:
            region=(1<<4096)-1
            for i in range(k):
                v=placement>>(3*i)&7
                colour=palette>>(2*(y>>(2*i)&3))&3
                region &= self.columns[v][colour]
            out |= region
        return out

    def rows(self,root,source):
        singles,adjacency=self.table[root]
        actual=0
        for tag,_,*rest in source:
            values=list(map(int,rest))
            if tag=='S':
                x,c=None,0
                domain,positive=(1<<4096)-1,singles
            elif tag=='P':
                x,c,*values=values
                if not singles>>x&1:raise ValueError('first profile outside domain')
                domain,positive=singles,adjacency[x,c]
            else:raise ValueError(tag)
            refs=tuple(self.signature(root,s,x,c) for s in values)
            mask=0
            for ref in refs:mask |= self.bits(*ref)
            if domain & (mask|positive)!=domain:raise ValueError(('uncovered',root,x,c))
            if domain & mask & positive:raise ValueError(('positive in geometric cylinder',root,x,c))
            actual+=1
            yield x,c,domain,positive,refs
        if actual!=1+4*singles.bit_count():raise ValueError(('missing first-profile rows',root,actual))

    def run(self,cert,visit,first,last):
        with lzma.open(cert,'rt') as lines:
            for root,group in groupby((l.split() for l in lines),key=lambda t:int(t[1])):
                if root<first:continue
                if root>last:break
                visit(root,self.rows(root,group))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cert',type=Path)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int,default=5524)
    args=p.parse_args()
    data=Domains(Path(__file__).resolve().parent)
    total=[0,0,0,0]
    def visit(root,rows):
        total[0]+=1
        for x,c,d,pos,refs in rows:
            total[1]+=1;total[2]+=d.bit_count();total[3]+=len(refs)
    data.run(args.cert,visit,args.first,args.last)
    print('roots, rows, independently covered assignments, references:',*total)
    print('distinct canonical-group/site/palette tuples:',data.bits.cache_info().currsize)

if __name__=='__main__':main()
