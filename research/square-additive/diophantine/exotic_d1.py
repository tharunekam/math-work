"""Generate and verify square-additive grids from common squareclasses in rational D(1) graphs."""
import argparse
import hashlib
import json
import math
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from transpose_search import rational_square

# Dujella, Kazalicki and Petricevic, D(n)-quintuples with square elements, sections 1, 4, 5.
EXAMPLES={'small': [F(x*x,480480) for x in [225,2548,286,1408,819]],
          'curve1':[F('29529940110878678717653/420081952495961042800800'),F('3041992513146972959/115488479640779256'),
                    F('351416293757343837/2249352029178441082'),F('1776863948138083954777600/514004191012768208630559'),
                    F('927643283361539913482847/141804790226710724159200')],
          'curve2':list(map(F,['482493852225/293535838544','1058592509345792/1212259417081713',
                              '1207470487056449/74793264945984','18858398366873/437001310622800','695331110026639/116388239242275'])),
          'quartet':[F(x)**2 for x in ['18/77','55/96','56/15','340/77']]}


def h(x):
    return max(abs(x.numerator).bit_length(),x.denominator.bit_length())


def root(z):
    return F(math.isqrt(z.numerator),math.isqrt(z.denominator))


def edge(a,b):
    den=a.denominator*b.denominator
    value=(den+a.numerator*b.numerator)*den
    return value>=0 and math.isqrt(value)**2==value


def extensions(xs):
    if len(xs)==2:
        a,b=xs;middle=a+b;gap=2*root(1+a*b)
    elif len(xs)==3:
        a,b,c=xs
        middle=a+b+c+2*a*b*c
        gap=2*math.prod(root(1+u*v) for u,v in combinations(xs,2))
    else:
        a,b,c,d=xs;g=a*b*c*d
        if g==1:
            denom=4*d*(1+a*b)*(1+a*c)*(1+b*c)
            if denom:
                yield ((a+b-c-d)**2-4*(1+a*b)*(1+c*d))/denom
            return
        den=(g-1)**2
        middle=(sum(xs)*(g+1)+2*sum(math.prod(t) for t in combinations(xs,3)))/den
        gap=2*math.prod(root(1+a*b) for a,b in combinations(xs,2))/den
    yield middle+gap
    if gap:yield middle-gap


def make_graph(nums):
    ns=sorted(nums);adj={u:set() for u in ns}
    for i,u in enumerate(ns):
        for j in range(i,len(ns)):
            v=ns[j]
            if edge(u,v):adj[u].add(v);adj[v].add(u)
    return adj


def check_grids(nums,adj,C):
    cc={v for v in nums if v/C>0 and rational_square(v/C)}
    common4=defaultdict(set);common5=defaultdict(set)
    for v,near in adj.items():
        xs=sorted(near&cc)
        for a in combinations(xs,4):common4[a].add(v)
        for a in combinations(xs,5):common5[a].add(v)
    shapes=[]; certificates=[]
    def result(aa,bb,tag):
        rr=[C/a if a else F(0) for a in aa];zz=[C*b for b in bb]
        assert len(set(rr))==len(rr) and len(set(zz))==len(zz)
        assert all(rational_square(r+z) for r in rr for z in zz)
        if len(rr)==len(zz)==5:
            fs=certificate(rr,zz);certificates.append(dict(tag=tag,rows=list(map(str,aa)),columns=list(map(str,bb)),proof=fs))
            print('FIVE',json.dumps(fs),flush=True)
        else:
            if len(rr)==4:rr,zz=zz,rr
            assert len(rr)==5 and len(zz)==4
            shapes.append(normalize(rr,zz,dict(source='Exact regular rational Diophantine extension graph',
                  kind=tag,squareclass=str(C),a=list(map(str,aa)),b=list(map(str,bb)))))
    for aa,bb in common5.items():
        s=sorted(bb)
        if len(s)>=4:result(aa,[0,*s[:4]],'five common-class rows')
        elif len(s)==3:result(aa,[0,*s],'five common-class rows')
    for aa,bb in common4.items():
        s=sorted(bb);same=sorted(bb&cc)
        if len(same)>=4:result([0,*aa],[0,*same[:4]],'four by four in one squareclass')
        elif len(same)==3:result([0,*aa],[0,*same],'four by three in one squareclass')
        if len(s)>=4:
            for four in combinations(s,4):result(aa,[0,*four],'four common-class rows with arbitrary extensions')
    stats=dict(values=len(nums),same_class=len(cc),undirected_edges=(sum(len(v) for v in adj.values())+sum(u in v for u,v in adj.items()))//2,
             maximum_common_extensions_of_four=max(map(len,common4.values()),default=0),
             maximum_common_extensions_of_five=max(map(len,common5.values()),default=0),
             generated_rectangles=len(shapes))
    return shapes,certificates,stats


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--example',choices=EXAMPLES,required=True)
    p.add_argument('--height-bits',type=int,required=True)
    p.add_argument('--rounds',type=int,required=True)
    p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();s=EXAMPLES[o.example];C=s[0]
    assert all(rational_square(v/C) for v in s) and all(edge(a,b) for a,b in combinations(s,2))
    vals={z for x in s for z in [x,-x,1/x,-1/x]}
    used=set(); rounds=[]; shapes=[];certs=[]
    for i in range(o.rounds+1):
        adj=make_graph(vals)
        shapes,certs,stats=check_grids(vals,adj,C);rounds.append(stats)
        print(o.example,i,stats,'witnesses',len(certs),flush=True)
        if i==o.rounds or certs:break
        cc={v for v in vals if rational_square(v/C)}
        new=set();active=0
        for a,b in combinations(sorted(cc),2):
            if b not in adj[a]:continue
            common=sorted((adj[a]&adj[b])-{a,b})
            family=[(a,b),*((a,b,x) for x in common)]
            for c,d in combinations(common,2):
                if d in adj[c]:family.append((a,b,c,d))
            for members in family:
                k=tuple(sorted(members))
                if k in used:continue
                used.add(k);active+=1
                for extension in extensions(k):
                    if not extension or h(extension)>o.height_bits:continue
                    assert all(edge(extension,v) for v in k)
                    new.update([extension,-extension,1/extension,-1/extension])
        stats['cliques_extended']=active;stats['new_values']=len(new-vals);vals|=new
        if not stats['new_values']:break
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(shapes,indent=2)+'\n')
    z=dict(example=o.example,original=list(map(str,s)),height_bits=o.height_bits,rounds=rounds,values_sha256=
           hashlib.sha256(('\n'.join(map(str,sorted(vals)))+'\n').encode()).hexdigest(),witnesses=certs)
    Path(str(o.out)+'.json').write_text(json.dumps(z,indent=2)+'\n')

if __name__=='__main__':main()
