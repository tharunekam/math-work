"""Exhaust all directed, acyclic, at-most-eight HH corrections without a span cutoff."""
from fractions import Fraction
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import hashlib,json,sys
low1=('L',1);low2=('L',2);low4=('L',4)
LONG=[(low4,6),(low2,10),(9,low1),(14,low4)]
def graph_valid(edges):
    g={};arrivals=set()
    for a,b in edges:
        if a==b or a in g or b in arrivals:return False
        g[a]=b;arrivals.add(b)
    visited=set()
    for a in set(g)-arrivals:
        while a in g:
            if a in visited:return False
            visited.add(a);a=g[a]
    return len(visited)==len(g)
def get_charges():
    r=defaultdict(Fraction)
    for x,y in LONG:
        if isinstance(x,int):u=x;l=y[1];eps=1
        else:u=y;l=x[1];eps=-1
        r[u-l]-=Fraction(eps,l);r[u+l]+=Fraction(eps,l)
    # Working in signed half-spans k, the HH residues are 1/(2k).
    return {p:-2*v for p,v in sorted(r.items()) if v}
def possibilities(p,res,count,lo,es,stat):
    if not count:
        if not res:yield es
        return
    if not res:
        # Three additional signed unit fractions could cancel at unbounded spans.
        # No such branch survives the mandatory singleton arcs in this problem.
        assert count<3,(p,res,count,lo,es)
        return
    if count==1:
        k=1/res
        if k.denominator!=1 or abs(k)<lo:return
        a=p-int(k);b=p+int(k)
        if graph_valid(es+[(a,b)]):yield es+[(a,b)]
        return
    # Sort successive distinct unsigned spans. Absolute triangle inequality bounds
    # the next one even when the signs of the remaining terms differ.
    max_next=int(Fraction(count,1)/abs(res))
    for unsigned in range(lo,max_next+1):
        for k in (unsigned,-unsigned):
            edge=(p-k,p+k)
            if graph_valid(es+[edge]):
                stat['signed_partial_choices']+=1
                yield from possibilities(p,res-Fraction(1,k),count-1,unsigned+1,es+[edge],stat)
def splits(total,parts):
    if parts==1:
        if total>0:yield (total,)
    else:
        for k in range(1,total-parts+2):
            for suffix in splits(total-k,parts-1):yield (k,*suffix)
def run(data_file):
    charges=get_charges();poles=list(charges);out=defaultdict(set);stat=Counter()
    assert charges=={2:Fraction(-1,2),8:1,10:-1,12:1,18:Fraction(-1,2)}
    for total in range(5,9):
        for counts in splits(total,len(poles)):
            stat['positive_compositions']+=1;g=list(LONG);todo=[]
            for p,n in zip(poles,counts):
                if n>1:todo.append((p,n));continue
                k=1/charges[p];assert k.denominator==1
                k=int(k);g.append((p-k,p+k))
            if not graph_valid(g):continue
            def select(j,es):
                if j==len(todo):
                    out[total].add(tuple(sorted((a,b) for a,b in es if isinstance(a,int) and isinstance(b,int))))
                else:
                    p,n=todo[j]
                    for xs in possibilities(p,charges[p],n,1,es,stat):select(j+1,xs)
            select(0,g)
    assert [len(out[i]) for i in range(5,9)]==[0,0,1,6]
    data=Path(data_file).read_bytes();records=json.loads(data)
    actual={tuple(sorted(map(tuple,d['hh']))) for d in records}
    assert out[8]==actual and len(records)==6
    # Covers all uncharged bins too: with one nonempty uncharged bin at least three
    # additional arcs would be required, leaving at most five in the charged bins,
    # which the exhaustive calculation just rejected.
    cases=[]
    for i,d in enumerate(records):
        hh=d['hh'];assert len(hh)==8
        n_values=(131,170,277)
        for n in n_values:
            shift=40
            es=LONG+list(map(tuple,hh))
            def vertex(v):return n-shift-v if isinstance(v,int) else v[1]
            assert sum(Fraction(1,vertex(a)**2-vertex(b)**2) for a,b in es)==0
        cases.append({'id':i,'sum_midpoint':d['midpoint'],'signed_half_spans':d['replacement_halfspans'],'first_partial':d['first_partial']})
    return {'status':'all six records matched','scope':'four specified oriented long bridges and no further low arcs; arbitrary finite high offsets, directional capacity and acyclicity; not a complete upper cap','zero_to_four':'five charged poles require five distinct edges','exact_counts_5_6_7_8':[len(out[i]) for i in range(5,9)],'unbounded_span_exception_branches':0,'proof_exhaustive_counts':dict(stat),'seven_edge_core':out[7].pop(),'cases':cases,'input_sha256':hashlib.sha256(data).hexdigest()}
if __name__=='__main__':print(json.dumps(run(sys.argv[1]),sort_keys=True))
