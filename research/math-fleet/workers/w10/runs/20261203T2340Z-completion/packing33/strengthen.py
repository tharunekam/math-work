"""Derive hole clauses by exact-cover branching and emit a baseline LRAT prefix."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from time import monotonic
import importlib.util, json, random, sys
from explore import N, boardmask, footprint, incident, trial

out=Path(__file__).resolve().parent
generator=out/'prior_model.py'
spec=importlib.util.spec_from_file_location('prior_model',generator)
prior=importlib.util.module_from_spec(spec); spec.loader.exec_module(prior)
tiles,hv,n,base=prior.exact_cover([prior.rectangle(0,N,0,N)],[14])
assert len(tiles)==len(footprint)==3844
def write_formula(path,clauses):
    with path.open('w') as f:
        f.write(f'p cnf {n} {len(clauses)}\n')
        for row in clauses: f.write(' '.join(map(str,row))+' 0\n')
def digest(path): return sha256(path.read_bytes()).hexdigest()
cnf=out/'baseline.cnf'; write_formula(cnf,base)
assert digest(cnf)==json.loads((out/'independent-baseline.json').read_text())['cnf_sha256']
cover={}; conflicts={}
for i,row in enumerate(base,1):
    if min(row)>0:
        pt=row[-1]-3845
        assert row[:-1]==[t+1 for t in incident[pt]]
        cover[pt]=i
    elif len(row)==2 and max(row)<0 and min(row)>=-3844: conflicts[tuple(sorted([-v-1 for v in row]))]=i
assert len(cover)==1089
def bits(m):
    while m:
        b=m&-m; m-=b
        yield b.bit_length()-1
def minimize(mask, rng, limit=1500):
    candidates=list(bits(mask)); rng.shuffle(candidates)
    for v in candidates:
        other=mask&~(1<<v)
        if trial(other,limit)[0] is False: mask=other
    return mask

m=9
coords=[r*N+c for r,c in product(range(m),repeat=2)]
region=sum(1<<p for p in coords)
masks=[]; seen=set(); statuses=Counter()
rng=random.Random(41079)
exceptions=[()] + [(i,) for i in coords]+list(combinations(coords,2))
rng.shuffle(exceptions)
for E in exceptions:
    holes=sum(1<<v for v in E)
    if any(mask&holes==0 for mask in masks):
        statuses['excluded_by_cut']+=1;continue
    z=region&~holes
    b,nodes=trial(z,5000)
    if b is False:
        z=minimize(z,rng)
        masks.append(z); seen.add(z)
        statuses['new_cut']+=1
    elif b is True: statuses['physical_local_extension']+=1
    else: statuses['effort_limit']+=1
print('corner rules',len(masks),dict(statuses),flush=True)
for E in [()] + [(i,) for i in coords]:
    holes=sum(1<<v for v in E)
    assert any(mask&holes==0 for mask in masks)
def reflect(v,mode):
    a,b=divmod(v,N); k,l=mode
    return (N-1-a if k else a)*N + (N-1-b if l else b)
def build_rup(target, prefix, start, cut):
    index=start
    root_clause=[3845+p for p in bits(target)]
    def rec(remaining,placed,occupied):
        nonlocal index
        assert remaining
        chosen=None
        for pt in bits(remaining):
            candidates=[t for t in incident[pt] if not occupied&footprint[t]]
            if chosen is None or len(candidates)<len(chosen[1]): chosen=pt,candidates
            if len(candidates)<=1: break
        pt,allowed=chosen
        hints=[]
        for t in incident[pt]:
            if t in allowed:
                hints.append(rec(remaining&~footprint[t],placed+[t],occupied|footprint[t]))
            else:
                blocker=next(s for s in placed if footprint[t]&footprint[s])
                hints.append(conflicts[tuple(sorted([t,blocker]))])
        hints.append(cover[pt]); index+=1
        row=root_clause+[-(s+1) for s in placed]
        prefix.write(f'{index} '+' '.join(map(str,row))+' 0 '+' '.join(map(str,hints))+' 0\n')
        return index
    final=rec(target,[],0)
    cut.append(root_clause)
    return final
prefix=out/'geometry-prefix.lrat'
cut=[]; anchors={}; latest=len(base)
with prefix.open('w') as p:
    for mode in product([0,1],repeat=2):
        for mask in masks:
            m2=sum(1<<reflect(v,mode) for v in bits(mask))
            latest=build_rup(m2,p,latest,cut)
            anchors[len(base)+len(cut)]=latest
active=out/'strengthened.cnf';write_formula(active,base+cut)
(out/'cut-id-map.json').write_text(json.dumps(anchors)+'\n')
(out/'local-hole-cuts.json').write_text(json.dumps([[list(divmod(v,N)) for v in bits(mask)] for mask in masks])+'\n')
meta={'board':33,'hole_cap':14,'input_variables':n,'baseline_clauses':len(base),'baseline_sha256':digest(cnf),'additional_derived_clauses':len(cut),'lrathint_steps':latest-len(base),'prefix_sha256':digest(prefix),'strengthened_cnf_sha256':digest(active),'generator_script_sha256':digest(generator),'search_sha256':digest(out/'explore.py'),'strengthening_sha256':digest(out/'strengthen.py'),'cut_id_map_sha256':digest(out/'cut-id-map.json'),'corner_size':m,'corner_exception_search':dict(statuses)}
(out/'formula.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta),flush=True)
