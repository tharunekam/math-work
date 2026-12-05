"""Detect mandatory overly large triangle hulls before assigning any remaining joins."""
import contextlib
from itertools import combinations
from pathlib import Path
import json,io,random,runpy
root=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()): env=runpy.run_path(str(root/'verify-bose-hosts.py'),init_globals={'host_filename':'bose-hosts-26.json'})
add,neg,sub,pt=(env[x] for x in ('add','neg','sub','pt'))
zero=env['zero']
start=env['initial']
rows=json.loads((root/'bose-hosts-26.json').read_text())['host_vertices']
host_planes,allseeds=env['planes'],env['seeds']
V=[tuple(map(int,__import__('numpy').unravel_index(i,(3,)*7))) for i in range(2187)]
def id(v):return sum(int(x)*3**j for j,x in enumerate(v[::-1]))
def opmap(selected,initial=True):
    D={}
    def put(seed):
        s=env['defect'](seed)
        for x in seed:
            for y in seed:
                if x!=y: D[sub(x,y)]=s
    if initial:
        for seed in start:put(seed)
        D[env['vert']]=D[neg(env['vert'])]=zero
    for j in selected:
        for seed in (start[rows[j]['initial_long_orbit']],*allseeds[len(start)+2*j:len(start)+2*j+2]):put(seed)
        for a in host_planes[j]&env['shorts']:D[a]=D[neg(a)]=zero
    return D
def hull(D,a,b,return_trace=False):
    q=[zero,a,b]; seen=set(q);prog=[]
    for i,x in enumerate(q):
        for y in q[:i]:
            r=sub(x,y)
            if r not in D:continue
            z=add(neg(add(x,y)),D[r])
            if z in seen:continue
            q.append(z);seen.add(z)
            prog.append([id(x),id(y),id(z)])
            if len(seen)>27:return prog if return_trace else True
    return [] if return_trace else False
if __name__=='__main__':
    rng=random.Random(460505);full=list(range(len(rows)));D=opmap(full)
    for iteration in range(20000):
        a,b=rng.sample(V[1:],2)
        if not hull(D,a,b):continue
        chosen=list(full)
        for j in rng.sample(chosen,len(chosen)):
            alternative=[k for k in chosen if k!=j]
            if hull(opmap(alternative),a,b):chosen=alternative
        submap=opmap(chosen)
        without_initial=hull(opmap(chosen,initial=False),a,b)
        if without_initial:submap=opmap(chosen,initial=False)
        cert=hull(submap,a,b,True); assert len(cert)==25
        print(json.dumps({'partial_source_hosts':len(rows),'seed':[0,id(a),id(b)],'retained_host_indices':chosen,'requires_bose_orbits':not without_initial,'assigned_projective_directions':len(submap)//2,'first_25_forced_joins':cert,'forced_hull_size_lower_bound':28},indent=2));break
    else:print(json.dumps({'overlarge_hull_found':False,'trials':20000}))
