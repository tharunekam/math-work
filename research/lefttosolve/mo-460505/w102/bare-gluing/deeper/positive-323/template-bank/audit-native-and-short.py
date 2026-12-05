"""Independently reconstruct every excluded native host and record an explicit 28-point singleton proof."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys
import tempfile


def canon(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def need(ok, why):
    if not ok:
        raise ValueError(why)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for tag in ('canonical','geometry','bank','universe','single-output','trace-output'):
        ap.add_argument('--' + tag, type=Path, required=True)
    args = ap.parse_args()
    sys.path.insert(0, str(args.geometry.resolve()))
    from verify_wide import source_table, replay
    from advance import direct_table
    base = source_table(args.canonical, 323)
    drv = runpy.run_path(str(args.canonical / 'screen-one-bose-orbit.py'))
    model = drv['make_base'](323)
    rules = json.loads(args.bank.read_bytes())
    visible = json.loads(args.universe.read_bytes())
    selected = {tuple(map(tuple, clause['required_extra_projective_defects'])): clause['proof_sha256']
                for clause in rules['forbidden_conjunctions']}
    lookup = [tuple(map(tuple, clause)) for clause in visible['clause_lookup']]
    # Independent digitwise F3^7 operations; no class enumerator or search routine is called.
    coords = [tuple((v // (3**i)) % 3 for i in range(7)) for v in range(2187)]
    @lru_cache(maxsize=250000)
    def plus(x, y):
        return sum((a+b)%3 * 3**i for i,(a,b) in enumerate(zip(coords[x],coords[y])))
    def minus(x, y):
        return plus(x, plus(y,y))
    def nonlinear(seed, D):
        t = plus(plus(seed[0],seed[1]),seed[2])
        for x,y in combinations(seed,2):
            delta = minus(x,y)
            if delta in D and D[delta] != t:
                return [x,y,delta,D[delta],t]
        raise ValueError('Could not certify noncollinearity')
    def hull(seed, D):
        pts = list(dict.fromkeys(seed))
        support = []
        for i,x in enumerate(pts):
            if len(pts) >= 28:
                break
            for y in pts[:i]:
                delta = minus(x,y)
                if delta not in D:
                    continue
                z = minus(D[delta],plus(x,y))
                if z not in pts:
                    pts.append(z)
                    support.append([x,y,delta,D[delta],z])
                    if len(pts)>=28:
                        break
        return pts,support

    ids = selected[((1446,0),)]
    cp = rules['proof_bank'][ids[0]]['certificate']
    need(len(cp['rounds']) == len(cp['rounds'][0]) == 1 and cp['terminal']['type'] == 'direct-oversize', 'Unexpected singleton proof')
    packed = {key: value for key,value in cp.items() if key != 'metrics'}
    need(all({key:value for key,value in rules['proof_bank'][k]['certificate'].items() if key!='metrics'} == packed for k in ids),
         'Singleton proof traces do not agree')
    d=1446
    D={**base, d:0, plus(d,d):0}
    w=cp['rounds'][0][0]
    geometry={}
    for tag in ('first','second'):
        seed=w[tag]
        points,joins=hull(seed,D)
        geometry[tag]={'seed':seed,'noncollinearity':nonlinear(seed,D),'points':points,'joins':joins}
    shared=w['shared']
    need(len(set(shared))==3 and set(shared)<=set(geometry['first']['points'])&set(geometry['second']['points']), 'Incorrect common points')
    root=sorted(set(geometry['first']['points'])|set(geometry['second']['points']))
    joint,joins=hull(root,D)
    geometry['conditional_joint']={'seed_union':root,'points':joint,'joins':joins}
    geometry['gluing']=[]
    for step in w.get('glue',[]):
        pts,extra=hull(step['seed'],D)
        overlap=step['shared']
        need(set(overlap)<=set(joint)&set(pts),'Claimed common triple missing')
        joint,conditional=hull(sorted(set(joint)|set(pts)),D)
        geometry['gluing'].append({'fragment_seed':step['seed'],'fragment_noncollinearity':nonlinear(step['seed'],D),
                                  'fragment_points':pts,'fragment_joins':extra,'shared':overlap,'shared_noncollinearity':nonlinear(overlap,D),
                                  'conditional_points':joint,'conditional_joins':conditional})
    need(len(joint)>=28,'Failure to force distinct planes')
    t=plus(plus(shared[0],shared[1]),shared[2])
    added={minus(x,y):t for x in shared for y in shared if x!=y}
    need(all(k not in D or D[k]==v for k,v in added.items()) and any(k not in D for k in added), 'Invalid inferred line')
    D.update(added)
    seed=cp['terminal']['first'];points,joins=hull(seed,D)
    need(len(points)==28 and len(set(points))==28,'No terminal contradiction')
    trace={'sample':323,'extra_assumption_projective_difference':[1446,0],'bare_signed_directions':len(base),
           'initial_two_plane_test':geometry,'common_three_must_be_a_line':shared,'inferred_sum':t,
           'required_new_signed_differences':sorted(added),'terminal_seed':seed,'terminal_noncollinearity':nonlinear(seed,D),
           'terminal_points':points,'terminal_joins':joins,'short_on_1446_impossible':True,'ambient_completion_proved':False}
    args.trace_output.write_bytes(canon(trace)+b'\n')

    counts=Counter()
    checked=[]
    with tempfile.TemporaryDirectory() as td:
        bf=Path(td)/'base.json';bf.write_bytes(canon(model))
        tools,inputs=drv['options_after'](bf,[])
        orders={orb:sorted(rows,key=lambda row:(row[3],row[4])) for orb,rows in inputs.items()}
        for orbit,case,indices in visible['single_host_exclusions']:
            _,_,_,v,a=orders[orbit][(case-1)//4]
            sa,sv=divmod((case-1)%4,2)
            h={'orbit':orbit,'signs':[sa,sv],'vertex_a':list(tools['PG'][a]),'vertex_v':list(tools['PG'][v])}
            table=direct_table(base,model['long_orbit_seeds'][orbit],h)
            for ci in indices:
                facts=lookup[ci]
                need(all(table.get(k)==table.get(plus(k,k))==val for k,val in facts),'Native placement lacks a claimed sparse hypothesis')
                key=selected[facts][0]
                proof=rules['proof_bank'][key]['certificate']
                kind=replay(table,proof)
                counts[kind]+=1
                checked.append([orbit,case,ci,kind])
    need(len(set((x[0],x[1])for x in checked))==len(visible['single_host_exclusions']),'Duplicate native case')
    summary={'sample':323,'universe_receipt_sha256':sha256(args.universe.read_bytes()).hexdigest(),
             'full_physical_single_host_replays':len(checked),'checked':checked,'categories':dict(counts),'ambient_completion_proved':False}
    args.single_output.write_bytes(canon(summary)+b'\n')
    print('Singleton geometric trace proves',len(points),'terminal points; all',len(checked),'native host exclusions physically verified.')


if __name__=='__main__':
    main()
