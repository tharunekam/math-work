"""Replay certificate states as normal Lean constructor terms for each seed."""
import json
from pathlib import Path
import argparse

def mask(points):
    return sum(1 << x for x in set(points))

def phases(p):
    return [mask((a+j*p)%75 for j in range(111//p)) for a in range(75)]

def source(s):
    k,p=s['k'],s['prime']
    name=f'Seed{k}P{p}'
    B=phases(p)[0]; r=k-1-B.bit_count()
    primes=[q for q in range(p,60) if q>1 and all(q%d for d in range(2,int(q**.5)+1))]
    opts={}
    need=k
    for q in primes:
        os=list(dict.fromkeys(m&~B for m in phases(q) if (m&~B).bit_count()<=r))
        if 0 in os:need-=1
        elif os:opts[q]=os
    if sorted(opts)!=sorted(s['order']):raise ValueError('seed mismatch')
    rows=[opts[q] for q in s['order']]
    dest=['prelude','import BitmaskRules','',f'namespace CyclicHall.RowDAG.Cert.{name}',
          'set_option maxRecDepth 30000','set_option maxHeartbeats 0','',
          f'def suffix{len(rows)} : List (List Nat) := []']
    for i in reversed(range(len(rows))):
        dest.append(f'def suffix{i} : List (List Nat) := {rows[i]} :: suffix{i+1}')
    def term(ref):
        return '(.count (by decide))' if ref==-1 else f'node{ref}'
    for idx,(i,n,points,refs) in enumerate(s['nodes']):
        X=mask(points); os=rows[i]
        if any(t & X==t for t in os):
            expr='.free '+term(refs[0])
        else:
            us=sorted({X|t for t in os if (X|t).bit_count()<=r})
            lookup=dict(zip(us,refs))
            skip= refs[-1] if n<len(rows)-i else -1
            subs=[term(lookup[X|t]) if (X|t) in lookup else '(.budget (by decide))' for t in os]
            take='nilAll'
            for child in reversed(subs):
                take=f'(consAll {child} {take})'
            expr=f'.branch {term(skip)} {take}'
        dest.append(f'private theorem node{idx} : Judg {r} suffix{i} {n} {X} := {expr}')
    dest+=['',f'theorem root_rejection : Judg {r} suffix0 {need} 0 := {term(s["root"])}',
           '#print axioms root_rejection',f'end CyclicHall.RowDAG.Cert.{name}']
    return name,'\n'.join(dest)+'\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('certificate',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    cert=json.loads(args.certificate.read_text());args.out.mkdir(exist_ok=True)
    for seed in cert['seeds']:
        name,s=source(seed)
        (args.out/(name+'.lean')).write_text(s)
