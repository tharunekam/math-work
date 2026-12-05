"""Replay signed packing obstructions and extract sufficient sparse defect conjunctions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys


def read(path):return json.loads(path.read_bytes())
def packed(value):return json.dumps(value,sort_keys=True,separators=(',',':')).encode()


def main(a):
    sys.path.insert(0,str(a.geometry.resolve()))
    import verify_wide
    m=runpy.run_path(str(a.algebra));pg,neg=m['pg'],m['NEG'];need=m['require']
    verify_wide.add=m['add'];verify_wide.sub=m['sub'];verify_wide.neg=lambda x:neg[x]
    base,orbits=m['bare'](a.canonical)
    original=read(a.source);rows=original['rows'];unique={}
    terminal=Counter();by_root=Counter()
    for i,r in enumerate(rows):
        D=dict(base);hspaces=[];shorts={1}
        for host in r['hosts']:
            G,t=orbits[host['orbit']];h=pg(t);a0=host['a'];v=host['v']
            H=m['directions'](m['span'](h,v,a0));N=set(G)
            for d,s,sign in [(h,a0,host['sign_a']),(a0,v,host['sign_v'])]:
                s=neg[s] if sign else s;A,_=m['assign'](D,[0,d,m['sub'](s,d)]);N.update(A)
            S=H-N
            need(len(S)==4 and all(len(K&H)<=1 and K&H<=S&T for K,T in hspaces),'Invalid cross-orbit geometry')
            for d in S:m['assign'](D,[0,d,neg[d]])
            hspaces.append((H,S));shorts|=S
        proof={'rounds':r['certificate']['rounds'],'terminal':r['certificate']['terminal']}
        need(verify_wide.replay(D,proof)==proof['terminal']['type'],'Failed actual geometric replay')
        def replay_subset(facts):
            table=dict(base)
            for d,s in facts:table[d]=table[neg[d]]=s
            try:verify_wide.replay(table,proof);return True
            except (ValueError,KeyError):return False
        facts=sorted((k,v)for k,v in D.items() if k==pg(k) and k not in base)
        for fact in list(facts):
            without=[p for p in facts if p!=fact]
            if replay_subset(without):facts=without
        need(replay_subset(facts) and all(not replay_subset([p for p in facts if p!=f])for f in facts),
             'Greedy footprint not inclusion-minimal under the independent replay')
        key=tuple(facts);unique.setdefault(key,[]).append(i)
        terminal[proof['terminal']['type']]+=1;by_root[str(r['seed'])]+=1
    result={'sample':323,'source_sha256':sha256(a.source.read_bytes()).hexdigest(),'exact_signed_cases_replayed':len(rows),
            'geometric_terminals':dict(terminal),'rejected_per_seed':dict(by_root),'distinct_sufficient_conjunctions':len(unique),
            'clauses_by_arity':dict(Counter(map(len,unique))),'clauses':[{'required_extra_projective_defects':list(facts),'case_indexes':e}
            for facts,e in sorted(unique.items(),key=lambda it:(len(it[0]),it[0]))],'ambient_completion_proved':False}
    a.output.write_bytes(packed(result)+b'\n')
    print('Replayed',len(rows),'signed extensions. Distinct clauses',len(unique),result['clauses_by_arity'])
    print('Unary exclusions',[q['required_extra_projective_defects'] for q in result['clauses'] if len(q['required_extra_projective_defects'])==1])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','geometry','source','output'):p.add_argument('--'+n,type=Path,required=True)
    main(p.parse_args())
