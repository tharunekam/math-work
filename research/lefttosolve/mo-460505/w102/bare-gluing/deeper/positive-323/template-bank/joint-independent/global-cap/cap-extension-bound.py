"""Certify an upper bound on any 112-cap extending a specified signed native packing."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import runpy


def read(p):
    return json.loads(p.read_bytes())


def scan(a):
    geo=runpy.run_path(str(a.algebra));check=geo['require'];pg,add,sub=geo['pg'],geo['add'],geo['sub']
    base,old=geo['bare'](a.canonical)
    banned=set(read(a.shortdomain/'direct-census.json')['excluded_short_directions'])|{1446}|set(read(a.shortdomain/'translated-census.json')['additional_forbidden_shorts'])
    banned.update(r['direction'] for r in read(a.shortdomain/'merged-unary-obstructions.json')['records'])
    pencil=read(a.shortdomain/'pencil-short-443.json');check(pencil['direction_assumed_short']==443,'Invalid pencil input');banned.add(443)
    check(len(banned)==130,'Changed unary domain')
    all_directions=geo['directions'](range(2187))
    def data(rows):
        S={1};N=set(banned)
        N.update(d for block,s in old for d in block|{pg(s)})
        seen=[];incidence=Counter()
        for row in rows:
            i=row['orbit'];v=row['v'];a0=row['a'];G,s=old[i];h=pg(s)
            whole=geo['directions'](geo['span'](h,v,a0))
            A=geo['directions'](geo['span'](h,a0))-{a0};B=geo['directions'](geo['span'](a0,v))-{v}
            nine=G|A|B;short=whole-nine
            check(len(whole)==13 and len(nine)==9 and len(short)==4 and all(len(whole&H)<=1 for H in seen),'Improper vector plane')
            check(not S&nine and not (N-{pg(s)})&short,'Conflict between required short and nonshort cells')
            N.update(nine);S.update(short);incidence.update(short);seen.append(whole)
        secants={p for x,y in combinations(S,2) for p in (pg(add(x,y)),pg(sub(x,y)))}
        check(not secants&S,'Prescribed short directions violate cap condition')
        free=all_directions-(N|S|secants)
        return S,N,free,incidence
    def bound(rows):
        S,N,free,incidence=data(rows)
        neighbours={v:{} for v in free}
        for v in free:
            for x in S:
                for z in (pg(add(v,x)),pg(sub(v,x))):
                    if z in free:
                        neighbours[v][z]=x
        # Every accepted clique gives an independently verifiable at-most-one
        # block. Several greedy orders improve the bound without weakening it.
        best=None;rng=random.Random(323)
        for turn in range(9):
            left=set(free);groups=[]
            while left:
                v=max(left,key=lambda z:len(set(neighbours[z])&left)+rng.random()*4)
                block=[v];left.remove(v);others=left&neighbours[v].keys()
                while others:
                    v=max(others,key=lambda z:len(set(neighbours[z])&others)+rng.random()*4)
                    block.append(v);left.remove(v);others&=neighbours[v].keys()
                groups.append(sorted(block))
            if best is None or len(groups)<len(best):best=groups
        check(set().union(*map(set,best))==free and sum(map(len,best))==len(free),'Incomplete direction partition')
        for g in best:
            for x,y in combinations(g,2):
                check(bool({pg(add(x,y)),pg(sub(x,y))}&S),'Pair has no prescribed third collinear short')
        # Existing incidences can only be increased. At the final state
        # every d(s) is 1 mod 3 and all 112 short degrees sum to 436.
        required_weights={x:max(0,(incidence[x]+1)//3) for x in S}
        return {'original_unsigned_placements':[[r['orbit'],(r['signed_id']-1)//4] for r in rows],
                'short_directions':sorted(S),'unavailable_nonshort_count':len(N),'eligible_additions':len(free),
                'secant_conflict_clique_partition':best,'maximum_final_cap_size':len(S)+len(best),
                'minimum_occupied_weights':sum(required_weights.values()),'required_full_cap_size':112,
                'extension_excluded':len(S)+len(best)<112}
    candidate=read(a.packings)['best']['selected']
    if a.verify:
        claims=read(a.verify)['critical_subpacking']
        chosen=set(map(tuple,claims['original_unsigned_placements']))
        entries=[x for x in candidate if (x['orbit'],(x['signed_id']-1)//4) in chosen]
        check(len(entries)==len(chosen),'Cannot locate subpacking')
        S,N,free,inc=data(entries)
        groups=claims['secant_conflict_clique_partition']
        check(set(claims['short_directions'])==S and set().union(*map(set,groups))==free and sum(map(len,groups))==len(free),
              'Claimed cap extension domain differs')
        check(all(({pg(add(x,y)),pg(sub(x,y))}&S) for g in groups for x,y in combinations(g,2)),'Invalid clique certificate')
        check(len(S)+len(groups)==claims['maximum_final_cap_size']<112,'Incomplete cap obstruction')
        print('Verified obstruction:',len(entries),'hosts,',len(S),'shorts and',len(groups),'at-most-one groups')
        return
    complete=bound(candidate)
    critical=complete
    # Remove trailing signed hosts while the proof continues to exclude.
    for n in range(len(candidate)-1,0,-1):
        if not critical['extension_excluded']:break
        nxt=bound(candidate[:n])
        if not nxt['extension_excluded']:break
        critical=nxt
    doc={'sample':323,'full_packing_hosts':candidate,'full_packing':complete,'critical_subpacking':critical,
         'geometric_assumption':'Every completed translation geometry has cap of exactly 112 short projective directions',
         'ambient_completion_proved':False}
    a.output.write_text(json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n')
    print('Full cap upper bound',complete['maximum_final_cap_size'],'from',len(candidate),'hosts; shorter certificate',
          len(critical['original_unsigned_placements']),critical['maximum_final_cap_size'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','shortdomain','packings'):p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--output',type=Path);p.add_argument('--verify',type=Path)
    scan(p.parse_args())
