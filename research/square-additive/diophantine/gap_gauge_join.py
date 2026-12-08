"""Join all charts at two common labels using exact squareclass tests, then enumerate common-neighbour triples."""
import argparse,gzip,itertools,json,math,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import subprocess
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from marked_census import read_census
from transpose_search import Registry,rational_square

PRIMES=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
@lru_cache(None)
def signature(d):
    x=d.numerator*d.denominator
    symbols=[]
    for p in PRIMES:
        a=x;v=0
        while a%p==0:a//=p;v^=1
        symbols.append((v,pow(a%p,(p-1)//2,p)==1))
    return tuple(symbols)

class Gauges:
    def __init__(self):
        self.by_signature=defaultdict(list);self.gaps=[];self.cache={}
        self.rows=[];self.cols=[];self.inputs=[]
    def locate(self,d):
        if d in self.cache:return self.cache[d]
        key=signature(d)
        for j in self.by_signature[key]:
            scale=self.gaps[j]/d
            if rational_square(scale):break
        else:
            j=len(self.gaps);self.gaps.append(d);self.by_signature[key].append(j);scale=F(1)
            self.rows.append(set());self.cols.append(set());self.inputs.append(0)
        self.cache[d]=j,scale;return j,scale
    def insert(self,rs,cs):
        for a,b in itertools.combinations(sorted(rs),2):
            d=b-a;j,s=self.locate(d)
            self.rows[j].update(s*(r-a) for r in rs if r!=a and r!=b)
            for c in cs:
                if rational_square(a+c) and rational_square(b+c):
                    self.cols[j].add(s*(c+a))
            self.inputs[j]+=1

def exact_members(rows,cols):
    # For reduced rationals u/v and w/z, their sum is a rational square
    # if and only if (uv)z²+(wz)v² is a nonnegative integer square.
    coeff=[(c.numerator*c.denominator,c.denominator*c.denominator) for c in cols]
    out=[]
    for t in rows:
        u=t.numerator*t.denominator;v=t.denominator*t.denominator
        bits=0
        for i,(a,b) in enumerate(coeff):
            d=u*b+a*v
            if d>=0 and (d&15) in (0,1,4,9) and math.isqrt(d)**2==d:bits|=1<<i
        out.append(bits)
    return out

def members(n):
    while n:
        bit=n&-n
        yield bit.bit_length()-1
        n-=bit

def common_triples(edges):
    possible=[i for i,g in enumerate(edges) if g.bit_count()>=5]
    later=[set() for _ in edges];common={}
    for i,j in itertools.combinations(possible,2):
        both=edges[i]&edges[j]
        if both.bit_count()>=5:
            later[i].add(j);common[i,j]=both
    triples=0;solutions=[]
    for (i,j),both in common.items():
        for k in later[i]&later[j]:
            triples+=1;hits=both&edges[k]
            if hits.bit_count()<5:continue
            solutions.append((i,j,k,hits))
    return [sum(x.bit_count() for x in edges),len(possible),len(common),triples],solutions

def five(rows,cols,d,edges=None):
    if edges is None:edges=exact_members(rows,cols)
    stats,found=common_triples(edges);ws=[]
    for i,j,k,bits in found:
        w=certificate([F(0),d,rows[i],rows[j],rows[k]],[cols[l] for l in itertools.islice(members(bits),5)])
        ws.append(w);print('FIVE',json.dumps(w),flush=True)
    return stats,ws

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--census',type=Path,required=True);p.add_argument('--previous',type=Path,nargs='+',required=True)
    p.add_argument('--junctions',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--sizes',action='store_true')
    opt=p.parse_args();start=time.monotonic();grids,census=read_census(opt.census);reg=Registry()
    for g in grids:assert reg.add(g['roots'],g['known'],{},1)==g['id']
    for f in opt.previous:
        for j,record in enumerate(json.loads(f.read_bytes())):add(reg,record,dict(file=f.name,index=j))
    G=Gauges();near=set()
    for f in opt.junctions:
        for row in json.loads(f.read_bytes())['distinct_junctions']:near.add((row['grid'],F(row['extra'])))
    for g in reg.grids:
        rows=g['known'];cols=[F(x*x) for x in g['roots']]
        G.insert(rows,cols);G.insert(cols,rows)
    for i,t in sorted(near):
        g=grids[i];rows=[*g['known'],t];cols=[F(x*x) for x in g['roots']]
        G.insert(rows,cols);G.insert(cols,rows)
    pairs=sum(len(r)*len(c) for r,c in zip(G.rows,G.cols));order=sorted(range(len(G.gaps)),key=lambda j:len(G.rows[j])*len(G.cols[j]),reverse=True)
    stats=[[str(G.gaps[j]),len(G.rows[j]),len(G.cols[j]),G.inputs[j]] for j in order]
    print('gauges',len(order),'distinct input gaps',len(G.cache),'source-pair observations',sum(G.inputs),'pairs',pairs,'largest',stats[:5],flush=True)
    if opt.sizes:return
    solutions=[];records=[];counts=[0]*4
    for j in order:
        rows=sorted(G.rows[j]);cols=sorted(G.cols[j]);d=G.gaps[j]
        assert 0 not in rows and d not in rows and all(rational_square(c) and rational_square(c+d) for c in cols)
        metrics,ww=five(rows,cols,d)
        for k,v in enumerate(metrics):counts[k]+=v
        records.append([j,len(rows),len(cols),*metrics]);solutions.extend(ww)
        if ww:Path(str(opt.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
    st=dict(census=census,extra_sources=[(f.name,sha256(f.read_bytes()).hexdigest()) for f in [*opt.previous,*opt.junctions]],marked=len(reg.grids),junctions=len(near),
            distinct_input_gaps=len(G.cache),squareclasses=len(order),anchor_pairs=sum(G.inputs),tested_cells=pairs,
            distinct_edges=counts[0],degree_at_least_five=counts[1],row_pair_common_five=counts[2],row_triangles=counts[3],records=records,witnesses=solutions,seconds=time.monotonic()-start)
    opt.out.write_text(json.dumps(st,separators=(',',':'))+'\n')
    print('counts',counts,'five',len(solutions),'seconds',st['seconds'],flush=True)
if __name__=='__main__':main()
