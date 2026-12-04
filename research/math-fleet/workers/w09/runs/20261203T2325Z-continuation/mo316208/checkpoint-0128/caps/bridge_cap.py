"""Exact cover and verification of a high cap with seven long bridges.

Positive integers in the solver graph represent inward high offsets. Low
vertices have solver IDs above the frozen window and absolute values 2..14.
The witness JSON distinguishes both types explicitly.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import json
import random
import subprocess
import tempfile
import math
import sys
import time

from boundary import PACKET, cap
from validate import caps_by_source

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'template'))
from tiles import tile_library

FORWARD = (4, 5, 6, 7)
REVERSE = (1, 2, 3)


def full_slots(C):
    b = cap(C)
    return {(u,0) for u in b['required_out']} | {(0,0)} | {(u,1) for u in b['required_in']}


def bridge_edges(u, k, forward):
    # Negative numbers stand for the low vertex of positive absolute value.
    es = [(u,-2*k),(u+3*k,u+k),(u-3*k,u-k)]
    return es if forward else [(b,a) for a,b in es]


def slots_of(edges):
    return [(a,0) for a,b in edges if a>=0] + [(b,1) for a,b in edges if b>=0]


def frozen(C, limit):
    table = caps_by_source(C)
    edges = []
    for u in range(limit+1):
        a,b = table[u%8]
        v = u+a-b
        if (u-C+a)//8 >= 0 and 0<=v<=limit:
            edges.append((u,v))
    return edges


def make_rows(C, parity, motifs):
    need = full_slots(C)
    roof = max(x for x,_ in need)
    columns = {slot:i+1 for i,slot in enumerate(sorted(need))}
    colors = {k:len(need)+k for k in range(1,8)}
    src_col,sink_col,frozen_col = range(len(need)+8,len(need)+11)
    freeze_limit=roof+48
    low_base=freeze_limit+2
    hub=low_base+16
    required_rows=[]
    def add(es,extra=()):
        slots=slots_of(es)
        if len(set(slots))<len(slots) or any(slot not in need for slot in slots): return
        ids=[columns[p] for p in slots]+list(extra)
        def encode(x):return x if x>=0 else low_base-x
        required_rows.append((ids,[(encode(a),encode(b)) for a,b in es]))
    for shape in motifs:
        r=max(map(abs,shape))
        for h in range(r,roof-r+1):
            for s in (1,-1):
                add([(h+s*d,h-s*d) for d in shape])
    for k in (*FORWARD,*REVERSE):
        isforward=k in FORWARD
        for u in range(3*k,roof-3*k+1):
            if u%2==int(isforward):
                add(bridge_edges(u,k,isforward),[colors[k]])
    for x,kind in need:
        if x%2!=parity:continue
        col=src_col if kind else sink_col
        arc=(hub,x) if kind else (x,hub)
        required_rows.append(([col,columns[x,kind]],[arc]))
    immut=frozen(C,freeze_limit)
    required_rows.append(([frozen_col],immut))
    return required_rows,hub,low_base,set(immut),frozen_col


def exact_verify(C,edges,source,sink,variable=False):
    assert C%2==0 and source!=sink
    assert ((source%2,sink%2)==(0,1) if variable else source%2==sink%2)
    required=full_slots(C)-{(source,1),(sink,0)}
    covered=slots_of(edges)
    assert set(covered)==required and len(covered)==len(required)
    found=[(a,b) for a,b in edges if min(a,b)<0]
    fw=sorted(-b for a,b in found if b<0);rv=sorted(-a for a,b in found if a<0)
    if variable:
        assert (len(fw),len(rv))==(3,2) and len(set(fw+rv))==5
        assert all(x>0 and x%2==0 for x in fw+rv)
    else:
        assert fw==[8,10,12,14] and rv==[2,4,6]
    es=set(edges);residues=defaultdict(Fraction)
    for a,b in found:
        f=b<0
        u,low=(a,-b) if f else (b,-a)
        assert u%2==int(f)
        assert set(bridge_edges(u,low//2,f))<=es
    for a,b in edges:
        if a>=0 and b>=0:
            assert a!=b
            residues[Fraction(a+b,2)]+=Fraction(1,2*(b-a))
        else:
            f=b<0;u,l=(a,-b) if f else (b,-a)
            residues[u+l]+=Fraction(1 if f else -1,2*l)
            residues[u-l]-=Fraction(1 if f else -1,2*l)
    assert not any(residues.values())
    return True


def strand_map(C,edges,source,sink):
    """Audit six full bulk inputs, three low inputs, and the global source."""
    succ=dict(edges)
    table=caps_by_source(C)
    threshold=C+120
    def next_u(u):
        if u in succ:return succ[u]
        a,b=table[u%8];assert (u-C+a)//8>=0
        return u+a-b
    inputs={f'up3.{j}':C-(3+8*(-30+j)) for j in range(6)}
    low_sources={-a for a,b in edges if a<0}; low_sinks={-b for a,b in edges if b<0}
    common_low=low_sources&low_sinks
    inputs.update({f'low{a}':-a for a in low_sources-common_low})
    if source is not None:inputs['source']=source
    covered=set();seen_all=set();corr={}
    for key,u in inputs.items():
        seen=set()
        while True:
            if u==sink:dest='sink';break
            if u<0 and -u in low_sinks-common_low:dest=f'low{-u}';break
            if u>=0:
                y=C-u;r=y%8
                if u>threshold and r in (0,1):
                    dest=f'down{r}.{((y-r)//8)%(3 if r==0 else 2)}'
                    break
            assert u not in seen, 'cycle reachable from input'
            seen.add(u)
            if u in succ: covered.add(u)
            u=next_u(u)
        assert seen_all.isdisjoint(seen)
        seen_all.update(seen)
        corr[key]=dest
    assert len(set(corr.values()))==len(inputs)
    assert covered==set(succ), 'finite internal cycle'
    return corr


def run(C,parity,motifs,seconds,seed):
    started=time.monotonic()
    rows,hub,low_base,immut,nc=make_rows(C,parity,motifs)
    random.Random(seed).shuffle(rows)
    lines=[f'{hub+1} {nc} {seconds} {len(rows)}']
    for cs,es in rows:
        lines.append(' '.join(map(str,[len(cs),len(es),*cs,*[v for e in es for v in e]])))
    raw=subprocess.run([str(HERE/'cap-dlx')],input='\n'.join(lines)+'\n',
        text=True,capture_output=True,check=True).stdout.splitlines()
    status,nodes=raw[0].split()
    rec=dict(C=C,endpoint_parity=parity,seed=seed,neutral_shapes=len(motifs),
        rows=len(rows),status=status,nodes=int(nodes),seconds=round(time.monotonic()-started,3))
    if status=='SAT':
        all_es=[tuple(map(int,ln.split())) for ln in raw[1:]]
        source=next(b for a,b in all_es if a==hub)
        sink=next(a for a,b in all_es if b==hub)
        def decode(x):return x if x<low_base else low_base-x
        edges=[(decode(a),decode(b)) for a,b in all_es if hub not in (a,b) and (a,b) not in immut]
        exact_verify(C,edges,source,sink)
        ports=strand_map(C,edges,source,sink)
        data={**rec,'source':source,'sink':sink,'edges':edges,'ports':ports,
            'edge_encoding':'nonnegative inward high offset u represents n-u; negative -a represents fixed low value a',
            'exact_poles_zero':True,'cycles_in_frozen_tail':False}
        path=HERE/f'bridge-candidate-{C}-{parity}-{seed}.json'
        path.write_text(json.dumps(data,indent=2)+'\n')
        rec['witness']=str(path)
    return rec


def run_sat(C,parity,seconds,seed,variable_k=0):
    """All admissible same-parity neutral arcs, regardless of motif arity."""
    from search import Formula,moduli,simplify,encode_residue,CADICAL
    start=time.monotonic()
    f=Formula();items={};by_slot=defaultdict(list);need=full_slots(C)
    roof=max(x for x,k in need)
    for center in range(1,roof):
        options={}
        for d in range(1,min(center,roof-center)+1):
            choices={0}
            for sign in [1,-1]:
                a,b=center+sign*d,center-sign*d
                if (a,0) in need and (b,1) in need:choices.add(sign)
            if len(choices)>1:options[d]=choices
        if not options:continue
        M=math.lcm(*options);co={d:M//d for d in options};mods=moduli(co,M)
        simplify(options,mods,co);vars={}
        for d,signs in options.items():
            for sign in signs-{0}:
                a,b=center+sign*d,center-sign*d
                v=f.fresh();vars[d,sign]=v;items[v]=('edges',[(a,b)])
                by_slot[a,0].append(v);by_slot[b,1].append(v)
            if len(signs)==3:f.clauses.append([-vars[d,1],-vars[d,-1]])
        for mod in mods:encode_residue(f,options,vars,co,mod)
    ks=range(1,variable_k+1) if variable_k else (*FORWARD,*REVERSE)
    for k in ks:
        choices=[]
        for fw in ((False,True) if variable_k else (k in FORWARD,)):
            for u in range(3*k,roof-3*k+1):
                if u%2!=int(fw):continue
                es=bridge_edges(u,k,fw);ss=slots_of(es)
                if any(sl not in need for sl in ss):continue
                v=f.fresh();choices.append(v);items[v]=('edges',es)
                for sl in ss:by_slot[sl].append(v)
        if variable_k:choices.append(f.fresh())
        f.exactly_one(choices)
    for d in (0,1):
        choices=[]
        for u,kind in sorted(need):
            if kind!=d or u%2!=((1-d) if variable_k else parity):continue
            v=f.fresh();choices.append(v);items[v]=('source' if kind else 'sink',u)
            by_slot[u,d].append(v)
        f.exactly_one(choices)
    for sl in sorted(need):f.exactly_one(by_slot[sl])
    raw_models=0; status='UNKNOWN'
    with tempfile.TemporaryDirectory() as t:
        path=Path(t)/'bridge.cnf'
        while True:
            rem=seconds-(time.monotonic()-start)
            if rem<=0:break
            f.save(path)
            try:
                run=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(path)],
                    capture_output=True,text=True,timeout=rem)
            except subprocess.TimeoutExpired:break
            if run.returncode==20:status='UNSAT';break
            if run.returncode!=10:raise RuntimeError(run.stderr)
            selected={int(i) for line in run.stdout.splitlines() if line.startswith('v ')
                for i in line[2:].split() if int(i)>0}
            active=[(v,*x) for v,x in items.items() if v in selected];raw_models+=1
            source=next(x for v,k,x in active if k=='source');sink=next(x for v,k,x in active if k=='sink')
            edges=[e for v,k,es in active if k=='edges' for e in es]
            arcvar={e:v for v,k,es in active if k=='edges' for e in es}
            if source==sink:
                f.clauses.append([-v for v,k,x in active if k in ('source','sink')]);continue
            exact_verify(C,edges,source,sink,bool(variable_k))
            # Prefix and cap together must have no closed finite component.
            fixed=frozen(C,roof+48);nxt=dict(fixed+edges);unseen=set(nxt);cycs=[]
            while unseen:
                x=next(iter(unseen));walk=[];seen={}
                while x in unseen:
                    unseen.remove(x);seen[x]=len(walk);walk.append(x);x=nxt[x]
                if x in seen:cycs.append(walk[seen[x]:])
            if cycs:
                for cycle in cycs:
                    f.clauses.append(list({-arcvar[x,nxt[x]] for x in cycle if (x,nxt[x]) in arcvar}))
                continue
            ports=strand_map(C,edges,source,sink)
            rec=dict(C=C,endpoint_parity=parity,engine='full-residue-sat',max_variable_k=variable_k,seed=seed,status='SAT',
                source=source,sink=sink,edges=edges,ports=ports,exact_poles_zero=True,cycles_in_frozen_tail=False)
            witness=HERE/f'bridge-sat-candidate-{C}-{parity}-{seed}-k{variable_k}.json'
            witness.write_text(json.dumps(rec,indent=2)+'\n');status='SAT';break
    rec=dict(C=C,endpoint_parity=parity,engine='full-residue-sat',max_variable_k=variable_k,seed=seed,
        status=status,vars=f.n,clauses=len(f.clauses),raw_models=raw_models,seconds=round(time.monotonic()-start,3))
    if status=='SAT':rec['witness']=str(witness)
    return rec

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--variable-k',type=int,default=0);p.add_argument('--engine',choices=['dlx','sat'],default='dlx');p.add_argument('sizes',nargs='+',type=int);p.add_argument('--seconds',type=int,default=4)
    p.add_argument('--parities',type=int,nargs='+',default=[0,1])
    p.add_argument('--radius',type=int,default=18);p.add_argument('--arity',type=int,default=4)
    p.add_argument('--seed',type=int,default=1);p.add_argument('--log',required=True)
    a=p.parse_args();motifs=tile_library(a.radius,a.arity)
    for C in a.sizes:
        for parity in ([0] if a.variable_k else a.parities):
            row=run_sat(C,parity,a.seconds,a.seed,a.variable_k) if a.engine=='sat' else run(C,parity,motifs,a.seconds,a.seed)
            msg=json.dumps(row);print(msg,flush=True)
            with open(a.log,'a') as out:print(msg,file=out)
            if row['status']=='SAT':sys.exit(0)
