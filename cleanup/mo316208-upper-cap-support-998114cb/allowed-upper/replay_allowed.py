"""Replay a real four-port-label Q7 cap across all 48 archived bases for its physical wiring."""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
BASE=Path(__file__).resolve().parent
MAP_SHA='905e92e56799c4f74e45531053dcb9712ee544dcde6f9938e5a982da20985c3e'
WITNESS_SHA='8c035e7069149e7a7adaed13c6b3b8afb2c842dcac42b9286dbaef853c9d8cdb'
CHECKER_SHA='b081449a751ff2a6241328e0c90b40fc1c8402f10a24e121d7b4202b89536e19'
MENU_SHA={'normal-port-menu.json':'0cdd427febc3cd3e94e6aa0b039ccf426e1fe0030ecefae4783be966d3d816b7',
          'normal-target-spins.json':'94553f6ea5c763a0d165ac46c5f2aa96b9c0017e4b29a3994acea8d3f4ec3c95'}
def require(test,message):
    if not test:raise ValueError(message)
def pinned(path,wanted):
    data=path.read_bytes()
    require(sha256(data).hexdigest()==wanted,'digest mismatch for '+path.name)
    return data
checker_path=BASE.parent/'cap_replay_review.py'
pinned(checker_path,CHECKER_SHA)
spec=importlib.util.spec_from_file_location('mo316208_fixed_checker',checker_path)
checker=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

def extract_upper(C,edges,sink):
    # Disjoint low input/output vertices intentionally cut the shared physical low4.
    # All other coordinates here are inward offsets u for H_u=n-u.
    starts=[('out',2),('out',4),C+192,C+184,C+190,C+182]
    ends=[sink,('in',1),('in',4),C+191,C+183,C+175]
    cap={(a if a>=0 else ('out',-a)):(b if b>=0 else ('in',-b)) for a,b in edges}
    bulk={C+8*j-a:C+8*j-b for j in range(81) for a,b in checker.Q}
    # The roots contain a finite cut through the seven monotone-winding Q strands.
    require(not set(bulk).intersection(cap),'outgoing collision with frozen sector')
    nxt=bulk|cap
    require(len(set(nxt.values()))==len(nxt),'multiple predecessors in expanded upper graph')
    used=set();routing=[]
    for v in starts:
        while v not in ends:
            require(v not in used and v in nxt,'open, repeated, or cyclic upper path')
            used.add(v);v=nxt[v]
        routing.append(ends.index(v))
    require(sorted(routing)==list(range(6)),'upper exits are not a bijection')
    require(set(cap)<=used,'upper arc outside the six anchored paths')
    return routing

def selected_records(U):
    maps=json.loads(pinned(BASE/'allowed_maps.json',MAP_SHA))
    data=json.loads(pinned(BASE/'witness_choices.json',WITNESS_SHA))
    require([d['U'] for d in data['maps']]==maps,'map and choice arrays disagree')
    require(U in maps,'physical upper map lacks archived lower witnesses for every phase and spin')
    ids=data['maps'][maps.index(U)]['choice_ids']
    require(len(ids)==48,'phase/spin witness count')
    menus={}
    for name,digest in MENU_SHA.items():
        menu=json.loads(pinned(BASE/'inputs'/name,digest))
        require(menu['missing_in']==[1,4] and menu['missing_out']==[2,4],'lower orientation')
        menus[name]={row['t']:row['records'] for row in menu['results']}
    rows=[]
    for n,j in enumerate(ids):
        t=22+n//6;m=2+n%6;w=data['forest_records'][str(t)][j]
        require(w['t']==t and w['lower']==menus[w['origin']][t][w['index']],'lower certificate differs from archive')
        l=w['lower']['wiring'];require(sorted(l)==list(range(6)),'lower ports are not a permutation')
        # Conjugate rotations in the upper entry and exit strand coordinates. Check
        # the six-cycle directly without reading any map labels from the candidate.
        v=[]
        for i in range(6):
            if i<2:j=i
            elif i<4:j=2+(i-2-m)%2
            else:j=4+(i-4-m)%2
            k=U[j];v.append(k if k<3 else 3+(k-3+m)%3)
        x=0;seen=set()
        while x not in seen:seen.add(x);x=v[l[x]]
        require(x==0 and len(seen)==6,'upper and selected lower ports do not join into one cycle')
        rows.append({'t':t,'m':m,'lower':w['lower'],'lower_origin':w['origin'],'lower_index':w['index']})
    return rows

def replay_allowed(C,sink,edges):
    require(type(C) is int and C>=26 and type(sink) is int,'invalid C or sink')
    C,edges,sink=checker.degree_check({'C':C,'edges':edges,'sink':sink})
    U=extract_upper(C,edges,sink)
    rows=selected_records(U)
    paths=[]
    for r in rows:
        p=checker.finite_orbit(C,edges,sink,r)
        p['permutation']=p.pop('path')
        p['lower_origin']=r['lower_origin'];p['lower_index']=r['lower_index']
        paths.append(p)
    require({p['n'] for p in paths}==set(range(C+38,C+86)),'48-length base interval')
    return {'verification':'exact upper poles, physical wiring, and 48 full zero-cost permutations verified',
            'C':C,'sink_offset':sink,'U':U,'permutations':paths,'maps_sha256':MAP_SHA,
            'witness_choices_sha256':WITNESS_SHA,'original_checker_sha256':CHECKER_SHA}
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('candidate',type=Path)
    candidate=json.loads(parser.parse_args().candidate.read_bytes())
    print(json.dumps(replay_allowed(candidate['C'],candidate['sink'],candidate['edges'])))
