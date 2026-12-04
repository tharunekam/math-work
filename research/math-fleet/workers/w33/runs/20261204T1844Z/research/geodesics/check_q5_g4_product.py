"""Exact m=4/Q8 test of the Q5 positive-direction witness product.

No Q20 graph is materialized. Full directions use exact weighted-flow
certificates with independent replay. Every star is tested both by an
exact link enumeration and by rebuilding its potentially better choices
and directly testing coordinate faces.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import time
from direction_flow_search import metrics, edge_set, set_edge, direction_optimum, star_optimum
from verify_direction_witnesses import graph_check
from verify_direction_flow_certificate import verify

ROOT=Path(__file__).resolve().parent


def core_G4():
    stars=[]
    for y in range(16):
        p=((y>>0)^(y>>1))&1
        q=((y>>2)^(y>>3))&1
        base=(1<<q)|(1<<(2+p))
        h=(y&1)^((y>>2)&1)^(p&q)
        matching=(1^q) if h==0 else 2+(1^p)
        stars.append(base|(1<<matching))
    assert all(s.bit_count()==3 for s in stars)
    for y,s in enumerate(stars):
        for a in range(4):
            assert ((s>>a)&1)==((stars[y^(1<<a)]>>a)&1)
    for a,b in combinations(range(4),2):
        for y in range(16):
            if y&((1<<a)|(1<<b)):continue
            assert ((stars[y]>>a)&1)+((stars[y]>>b)&1)+((stars[y^(1<<a)]>>b)&1)+((stars[y^(1<<b)]>>a)&1)==3
    return stars


def construct(base_edges):
    G=core_G4()
    tau=[(2*x,2*x+1)in base_edges for x in range(16)]
    assert sum(tau)==11
    stars=[0]*256
    for y in range(16):
        p=y.bit_count()&1
        for x in range(16):
            v=x|(y<<4)
            for b in range(4):
                e=tuple(sorted((2*x+p,2*(x^(1<<b))+p)))
                if e in base_edges:stars[v]|=1<<b
            for a in range(4):
                kept=bool((G[y]>>a)&1)
                if kept==tau[x]:stars[v]|=1<<(4+a)
    for v,s in enumerate(stars):
        for i in range(8):assert ((s>>i)&1)==((stars[v^(1<<i)]>>i)&1)
    return stars,tau,G


def census(stars):
    hist=Counter();parts={t:Counter()for t in ['base','mixed','core']}
    for a,b in combinations(range(8),2):
        part='base'if b<4 else('core'if a>=4 else'mixed')
        for v in range(256):
            if v&((1<<a)|(1<<b)):continue
            bits=((stars[v]>>a)&1,(stars[v]>>b)&1,(stars[v^(1<<a)]>>b)&1,(stars[v^(1<<b)]>>a)&1)
            assert sum(bits)<4
            key='opposite_two'if bits in [(1,0,0,1),(0,1,1,0)]else str(sum(bits))
            hist[key]+=1;parts[part][key]+=1
    D=hist['0']-hist['opposite_two']
    assert D==metrics(stars)['D']
    return dict(hist),{k:dict(v)for k,v in parts.items()}


def direct_star_check(stars):
    E=metrics(stars)['degree_energy'];m=metrics(stars)['edges'];ds=[s.bit_count()for s in stars]
    improvements=[];choices=0;legal=0
    for v in range(256):
        old=stars[v];oldk=old.bit_count();best=(m,-E);bestmask=old
        for mask in range(256):
            choices+=1
            # Only faces through v change; inspect their four actual edges.
            invalid=False
            for a,b in combinations(range(8),2):
                if ((mask>>a)&1 and(mask>>b)&1 and(stars[v^(1<<a)]>>b)&1 and(stars[v^(1<<b)]>>a)&1):
                    invalid=True;break
            if invalid:continue
            legal+=1;nk=mask.bit_count();nE=E-oldk**2+nk**2
            for a in range(8):
                change=((mask>>a)&1)-((old>>a)&1)
                d=ds[v^(1<<a)];nE+=(d+change)**2-d*d
            score=(m+nk-oldk,-nE)
            if score>best:best=score;bestmask=mask
        fast,current=star_optimum(stars,v)
        assert (fast[:2]>current)==(best>(m,-E))
        if best>(m,-E):
            changed=list(stars)
            for a in range(8):set_edge(changed,v,a,bool((bestmask>>a)&1))
            after=metrics(changed)
            assert (after['edges'],-after['degree_energy'])==best
            if not improvements:graph_check(8,sorted(edge_set(changed)))
            improvements.append({'vertex':v,'base_x':v&15,'core_y':v>>4,
                                 'old_directions':[a for a in range(8)if(old>>a)&1],
                                 'new_directions':[a for a in range(8)if(bestmask>>a)&1],
                                 'after':after})
    return choices,legal,improvements


if __name__=='__main__':
    start=time.monotonic();source=ROOT/'joint-flow-milp-q5-positive-Q0.json'
    base={tuple(e)for e in json.loads(source.read_text())['edges']}
    stars,tau,G=construct(base);edges=sorted(edge_set(stars));_,_,direct=graph_check(8,edges)
    original=metrics(stars);assert all(direct[k]==original[k]for k in direct)
    hist,parts=census(stars)
    assert original['D']==-8 and original['edges']==648
    # Root's density formula is 1/2+(11+3sqrt(m))/(16(m+4)); for m=4,
    # this gives (64+17)/128=81/128 and 81/128*1024=648 edges.
    directions=[]
    for i in range(8):
        opt=direction_optimum(stars,i,include_flow=True);verify(8,edges,opt)
        changed=list(stars);chosen=set(opt['chosen_sites'])
        for v in range(256):
            if not(v>>i)&1:set_edge(changed,v,i,v in chosen)
        after=metrics(changed);graph_check(8,sorted(edge_set(changed)))
        directions.append({'direction':i,'optimum':opt,'after':after,
                           'changes_graph':changed!=stars,
                           'strict_lex_improvement':(after['edges'],-after['degree_energy'])>(original['edges'],-original['degree_energy'])})
    choices,legal,improvements=direct_star_check(stars)
    data={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
          'scope':'Exact m=4 product and all local star/direction optimizations. No Q20 graph or global optimality assertion.',
          'source':source.name,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
          'encoding':'product vertex x+16*y, base Q5 vertex 2*x+parity(y), base dimensions0..3, core dimensions4..7',
          'tau_positive_sites':[x for x in range(16)if tau[x]],'core_G4_stars':G,
          'summary':original,'edges':edges,'faces':hist,'face_types':parts,
          'directions':directions,'star_choices_checked':choices,'legal_star_choices':legal,
          'improving_stars':improvements,'seconds':time.monotonic()-start,
          'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/'q5-g4-product-exact-receipt.json').write_text(json.dumps(data,indent=2)+'\n')
    print('summary',original,'faces',hist,'parts',parts)
    print('directions',[(r['direction'],r['optimum']['current_cardinality'],r['optimum']['maximum_cardinality'],r['after'])for r in directions])
    print('improving stars',len(improvements),'first',improvements[:1], 'checked',choices,'legal',legal)
