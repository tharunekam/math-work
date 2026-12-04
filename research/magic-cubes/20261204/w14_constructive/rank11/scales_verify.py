"""Exact unbounded external columns from a rational central-root ratio."""
from collections import defaultdict,Counter
from itertools import combinations
from fractions import Fraction as F
import json,sys
from verify import pt,here,rc,verify
sys.set_int_max_str_digits(0)
def reconstruct(v,b,k):
    z=v+k**3*(b-v)
    r=rc(z/v);s=rc((1-z)/(1-v))
    return None if r is None or s is None else (1/k,r/k,s/k)
def run(file):
    cols=defaultdict(set);mat=Counter()
    for l in (here/file).read_text().splitlines():
        c,num,den,*ns=map(int,l.split());P,H=tuple(ns[:12]),tuple(ns[12:]);k=F(num,den);v,b=pt(P),pt(H)
        baseline=reconstruct(v,b,F(1));assert baseline is not None
        col=reconstruct(v,b,k);mat['local']+=1
        if col is None:continue
        mat['exact']+=1;print('exact two columns',c,k,P,H,flush=True)
        if min(col+baseline)<=0 or len(set(col+baseline))!=6:continue
        mat['positive distinct pair']+=1
        cols[(P,H)].update((baseline,col))
        print('positive six roots',col,baseline,flush=True)
    for V in cols.values():
        for seq in combinations(V,3):
            roots=list(map(list,zip(*seq)))
            if len(set(sum(roots,[])))!=9:continue
            raw={'kind':'additive_roots','roots':[[str(i) for i in row] for row in roots]}
            print('FULL VERIFIED WITNESS',verify(raw),flush=True);(here/'verified_witness.json').write_text(json.dumps(raw)+'\n')
    print('counts',dict(mat))
if __name__=='__main__':run(sys.argv[1])
