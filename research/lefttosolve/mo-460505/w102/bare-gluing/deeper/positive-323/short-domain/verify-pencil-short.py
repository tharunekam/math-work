"""Check the two pencil equalities that rule out short direction 443 using nonshort direction 123."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
def read_module(name,file):
    spec=spec_from_file_location(name,here/file);m=module_from_spec(spec);spec.loader.exec_module(m);return m
g=read_module('fragments','verify-nonvector-fragments.py')
m=read_module('merged','prove-merged-unary.py')
load=g.load;check=g.check;add=g.add;sub=g.sub

def main():
    corpus=load(here/'direct-census.json');roots=load(here/'bare-unconditional-merged-planes.json')
    rows=g.checked_rows(corpus,roots,load(here/'nonvector-fragments.json'))
    tab=g.relations.geometry(corpus['sample_record'])
    earlier=next(r for r in load(here/'merged-unary-obstructions.json')['records'] if r['direction']==123)
    v=m.verify_one(earlier,tab,set(),set(),roots['facts']);check(v['independently_verified_points']>=28,'missing D(123) obstruction')
    c=load(here/'pencil-short-443.json');F=set(rows[c['fragment_id']][1]);x,y=c['pair'];z=c['forced_midpoint']
    check({x,y}<=F and min(sub(x,y),sub(y,x))==c['direction_assumed_short']==443
          and add(x,add(y,z))==0,'bad short assumption')
    H=F|{z}
    for step in c['pencil_equivalences']:
        a,b,c0=step['line'];u=step['from'];v=step['to'];o=step['offset']
        T={a,b,c0};Y={add(y,o) for y in rows[step['other_fragment']][1]}
        check(len(T)==3 and T<=F and tab[sub(a,b)]==add(a,add(b,c0)),'not a common Steiner line')
        check(T|{u,v}<=Y and u in H and u not in T and v not in T,'required common noncollinear points absent')
        H.add(v)
    endpoint=c['excluded_endpoint'];p,q=c['endpoint_obstruction']['pair']
    check(endpoint in H and p in F and q in F and add(p,add(q,endpoint))==0 and min(sub(p,q),sub(q,p))==123,
          'missing final nonshort affine triple')
    check(g.rank_lower_bound(sorted(F)),'Q might be a vector plane')
    print('Verified D(443) cannot be zero: forced midpoint 401 causes 87 then 237 to enter a nonvector plane with 0 and 123, contradicting the verified nonshort direction 123.')
if __name__=='__main__':main()
