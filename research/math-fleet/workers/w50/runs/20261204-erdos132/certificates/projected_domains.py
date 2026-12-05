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
    def __init__(self, folder, minimize=True):
        self.minimize=minimize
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
        self.table_path=folder/'reduced-sp.tsv.xz'
        self.table={}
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

    @lru_cache(maxsize=8192)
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

    @staticmethod
    def compact(candidates, target):
        chosen=[]
        while target:
            score,_,ref,mask=max(((mask&target).bit_count(),-n,ref,mask)
                                 for n,(ref,mask) in enumerate(candidates))
            if not score:raise ValueError('gap in canonical cylinders')
            chosen.append(ref);target &= ~mask
        return tuple(chosen)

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
                domain,positive=singles,adjacency.get((x,c),0)
            else:raise ValueError(tag)
            refs=tuple(self.signature(root,s,x,c) for s in values)
            mask=0
            candidates=[(ref,self.bits(*ref)) for ref in dict.fromkeys(refs)]
            for _,local in candidates:mask |= local
            if domain & (mask|positive)!=domain:raise ValueError(('uncovered',root,x,c))
            if domain & mask & positive:raise ValueError(('positive in geometric cylinder',root,x,c))
            chosen=self.compact(candidates,domain & ~positive) if self.minimize else refs
            actual+=1
            yield x,c,domain,positive,chosen
        if actual!=1+4*singles.bit_count():raise ValueError(('missing first-profile rows',root,actual))

    def tables(self):
        with lzma.open(self.table_path,'rt') as source:
            rows=(l.split() for l in source)
            previous=-1
            for root,data in groupby(rows,key=lambda t:int(t[1])):
                if root<=previous:raise ValueError('positive source not sorted by root')
                previous=root
                live,edges=0,defaultdict(int)
                for t,_,x,*tail in data:
                    if t=='S':live |= 1<<int(x)
                    elif t=='P':
                        y,c=map(int,tail);edges[int(x),c]|=1<<y
                    else:raise ValueError(t)
                yield root,(live,edges)

    def run(self,cert,visit,first,last):
        tables=iter(self.tables());record=next(tables,None)
        with lzma.open(cert,'rt') as lines:
            previous=-1
            for root,group in groupby((l.split() for l in lines),key=lambda t:int(t[1])):
                if root<=previous:raise ValueError('projection source not sorted by root')
                previous=root
                if root<first:continue
                if root>last:break
                while record is not None and record[0]<root:record=next(tables,None)
                self.table={root:(record[1] if record is not None and record[0]==root else (0,defaultdict(int)))}
                visit(root,self.rows(root,group))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cert',type=Path)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int,default=5524)
    p.add_argument('--preserve-references',action='store_true',help='replay the unshortened subset witness table')
    args=p.parse_args()
    data=Domains(Path(__file__).resolve().parent,not args.preserve_references)
    total=[0,0,0,0];used=set()
    def visit(root,rows):
        total[0]+=1
        for x,c,d,pos,refs in rows:
            total[1]+=1;total[2]+=d.bit_count();total[3]+=len(refs)
            used.update((g<<26)|(order<<8)|pal for g,order,pal in refs)
        if total[0]%500==0:print('verified roots',total[0],flush=True)
    data.run(args.cert,visit,args.first,args.last)
    print('roots, rows, independently covered assignments, references:',*total)
    print('distinct canonical-group/site/palette tuples:',len(used))

if __name__=='__main__':main()
