#!/usr/bin/env python3
"""Resume a generic residue search or verify a completed proof-tree packet."""
from __future__ import annotations
import argparse
import json
import sys
from dataclasses import asdict
from math import gcd,prod
from pathlib import Path
from cover_certificate import exact_int
from periodic_cover import Form,Predicate,scaled_predicate
from symbolic_cover import check_tree,BudgetExceeded

FORMAT='exponential-prime-cover-v1'


def canonical_int_map(value,field):
    if not isinstance(value,dict): raise ValueError(f'{field} must be an object')
    out={}
    for k,v in value.items():
        if type(k) is int: n=k
        elif isinstance(k,str) and k.isascii() and k.isdigit() and str(int(k))==k: n=int(k)
        else: raise ValueError(f'invalid integer key in {field}')
        if n in out: raise ValueError(f'duplicate integer key in {field}')
        out[n]=v
    return out


def parse_config(config):
    expected={'format','form','moduli','residual_divisors','square_divisors','composite_exceptions','allowed_residues'}
    if not isinstance(config,dict) or set(config)!=expected or config['format']!=FORMAT:
        raise ValueError('invalid configuration format/fields')
    form=Form(**config['form'])
    ms=tuple(exact_int(m,'modulus') for m in config['moduli'])
    ds=tuple(exact_int(d,'residual divisor') for d in config['residual_divisors'])
    sq=tuple(exact_int(d,'square divisor') for d in config['square_divisors'])
    if any(m<2 for m in ms) or len(set(ms))!=len(ms) or any(gcd(m,k)!=1 for i,m in enumerate(ms) for k in ms[i+1:]):
        raise ValueError('moduli must be pairwise coprime, distinct, and >=2')
    if len(set(ds))!=len(ds) or not set(ds)<=set(ms) or len(set(sq))!=len(sq) or any(d<2 for d in sq):
        raise ValueError('invalid divisor sets')
    facts=canonical_int_map(config['composite_exceptions'],'composite_exceptions')
    allowed=canonical_int_map(config['allowed_residues'],'allowed_residues')
    if not set(facts)<=set(ds) or not set(allowed)<=set(ms): raise ValueError('unexpected map key')
    for d,f in facts.items():
        exact_int(f,'proper factor')
        if not 1<f<d or d%f: raise ValueError('invalid proper factor')
    for m,rs in allowed.items():
        if not isinstance(rs,list) or len(set(rs))!=len(rs) or any(type(r) is not int or not 0<=r<m for r in rs):
            raise ValueError('invalid allowed residues')
    # Search sorts divisors, so the verifier uses exactly the same deterministic
    # ordering of rules independent of the ordering in input JSON.
    return form,ms,tuple(sorted(ds)),tuple(sorted(sq)),facts,allowed


def verify_packet(packet,*,max_nodes=100_000,max_modulus=100_000):
    """Validate the result using no call to the CSP or candidate producer."""
    if not isinstance(packet,dict) or set(packet)!={'config','result'}: raise ValueError('invalid packet fields')
    form,ms,ds,sq,facts,allowed=parse_config(packet['config'])
    result=packet['result']
    if not isinstance(result,dict) or result.get('status')!='solved': raise ValueError('packet has no complete certificate')
    residue=exact_int(result['residue'],'residue');modulus=exact_int(result['modulus'],'modulus')
    if modulus!=prod(ms) or not 0<=residue<modulus: raise ValueError('wrong progression modulus/residue')
    rs=canonical_int_map(result['residues'],'residues')
    if set(rs)!=set(ms): raise ValueError('wrong residue map')
    for m,r in rs.items():
        if exact_int(r,'residue')!=residue%m: raise ValueError('inconsistent CRT residue')
        if m in allowed and r not in allowed[m]: raise ValueError('residue restriction violated')
    if canonical_int_map(result['composite_exceptions'],'composite_exceptions')!=facts:
        raise ValueError('composite exception evidence differs from config')
    trees=result['trees']
    if not isinstance(trees,dict) or set(trees)!={'primary','exceptions'}: raise ValueError('invalid tree fields')
    et=canonical_int_map(trees['exceptions'],'exceptions')
    if set(et)!=set(ds)-set(facts): raise ValueError('missing or extra prime-equality proof')
    square_rules=[Predicate(d*d,0) for d in sq]
    primary=check_tree(form,square_rules+[scaled_predicate(form.scale,residue,d) for d in ds],trees['primary'],
                       max_nodes=max_nodes,max_modulus=max_modulus)
    counts={'primary':primary['checked_nodes'],'exceptions':{}}
    for d,tree in et.items():
        ps=square_rules+[scaled_predicate(form.scale,residue-d,m,False) for m in ms]
        counts['exceptions'][d]=check_tree(form,ps,tree,max_nodes=max_nodes,max_modulus=max_modulus)['checked_nodes']
    return {'accepted':True,'residue':residue,'modulus':modulus,'checked_nodes':counts,
            'statement':'No representation by a prime and a scaled squarefree two-power sum for any nonnegative integer in this progression.'}


def no_duplicates(pairs):
    out={}
    for k,v in pairs:
        if k in out: raise ValueError('duplicate JSON key')
        out[k]=v
    return out


def read_json(path):
    with open(path,encoding='utf-8') as f: return json.load(f,object_pairs_hook=no_duplicates)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='command',required=True)
    s=sub.add_parser('search');s.add_argument('config');s.add_argument('--output',required=True);s.add_argument('--resume')
    s.add_argument('--max-rounds',type=int,default=500);s.add_argument('--max-solver-nodes',type=int,default=100_000)
    s.add_argument('--max-cover-nodes',type=int,default=100_000);s.add_argument('--max-total-cover-nodes',type=int,default=1_000_000)
    s.add_argument('--max-modulus',type=int,default=100_000)
    v=sub.add_parser('verify');v.add_argument('packet');v.add_argument('--max-cover-nodes',type=int,default=100_000);v.add_argument('--max-modulus',type=int,default=100_000)
    a=p.parse_args()
    try:
        if a.command=='verify':
            r=verify_packet(read_json(a.packet),max_nodes=a.max_cover_nodes,max_modulus=a.max_modulus)
            print(json.dumps(r,sort_keys=True));return 0
        config=read_json(a.config);f,ms,ds,sq,facts,allowed=parse_config(config);ck=None
        if a.resume:
            old=read_json(a.resume)
            if old['config']!=config: raise ValueError('resume configuration changed')
            ck=old['result'].get('checkpoint',[])
        # Import producer only for search, not when verifying an existing packet.
        from lazy_search import synthesize
        r=synthesize(f,ms,residual_divisors=ds,square_divisors=sq,composite_exceptions=facts,allowed_residues=allowed,
          checkpoint=ck,max_rounds=a.max_rounds,max_solver_nodes=a.max_solver_nodes,max_cover_nodes=a.max_cover_nodes,
          max_total_cover_nodes=a.max_total_cover_nodes,max_modulus=a.max_modulus)
        packet={'config':config,'result':r}
        if r['status']=='solved': verify_packet(packet,max_nodes=a.max_cover_nodes,max_modulus=a.max_modulus)
        path=Path(a.output);tmp=path.with_name(path.name+'.tmp');tmp.write_text(json.dumps(packet,indent=2,sort_keys=True)+'\n',encoding='utf-8');tmp.replace(path)
        print(json.dumps({k:v for k,v in r.items() if k not in ('trees','checkpoint')},sort_keys=True))
        return {'solved':0,'infeasible_in_family':1,'budget_exhausted':75}[r['status']]
    except BudgetExceeded as e:
        print(json.dumps({'accepted':False,'status':'budget_exhausted','reason':str(e)}),file=sys.stderr);return 75
    except (ValueError,KeyError,TypeError,OSError,OverflowError) as e:
        print(json.dumps({'accepted':False,'error':str(e)}),file=sys.stderr);return 2

if __name__=='__main__': sys.exit(main())
