"""Enumerate every possible vector plane through direction 1297 independently (Python/NumPy).

Run with byte masks for the previous signed-cell census and canonical incidence
groups, followed by vector-1297-census.json. No JavaScript modules are imported.
"""
from argparse import ArgumentParser
from base64 import b64decode
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from zlib import decompress
import numpy as np

HERE = Path(__file__).resolve().parent
N, D = 2187, 1297

def file_json(filename):
    return json.loads((HERE / filename).read_bytes())

def add(x, y):
    return (x + y) % 3 + 3 * add(x//3, y//3) if x or y else 0

# Share only the specimen and certified premises with the JS verifier.
def field_tables():
    digit = np.array([[add(i,j) for j in range(81)] for i in range(81)], dtype=np.int16)
    values = np.arange(N, dtype=np.int16)
    plus = np.empty((N,N),dtype=np.int16)
    for x in range(N):
        plus[x] = digit[x%81,values%81] + 81*digit[x//81,values//81]
    opposite = plus[values,values]
    return plus, opposite, np.minimum(values,opposite)

def templates():
    inv = lambda x: add(x,x)
    axis = lambda x: min(x,inv(x))
    dirs = sorted({axis(x) for x in range(1,27)})
    planes = {frozenset([x,y,axis(add(x,y)),axis(add(x,inv(y)))]) for x,y in combinations(dirs,2)}
    pieces = [(line - {hole},hole) for line in planes for hole in line]
    assert len(planes)==13 and len(pieces)==52
    result=[]
    seen = Counter()
    def visit(start, used, chosen):
        # A vector 2-plane that is a union of complete orbits and short axes
        # is a proper closed nine-point subsystem inside a 27-point plane.
        if all(any(bool(triple & p) and not triple <= p for triple,_ in chosen) for p in planes):
            seen[len(chosen)] += 1
            for signs in product(range(2), repeat=len(chosen)):
                rule={d:0 for d in dirs}
                for sign,(triple,hole) in zip(signs,chosen):
                    for d in triple: rule[d]=inv(hole) if sign else hole
                result.append([rule[d] for d in dirs])
        for k in range(start,len(pieces)):
            triple,hole=pieces[k]
            if not (triple & used):
                visit(k+1,used|triple,chosen+[pieces[k]])
    visit(0,frozenset(),[])
    assert seen=={3:468} and len(result)==len(set(map(tuple,result)))==3744
    return np.array(dirs), np.array(result,dtype=np.int16)

def quotient_planes():
    # Enumerate 2 x 6 RREF matrices. Free entries lie strictly right of their pivot.
    for i,j in combinations(range(6),2):
        slots=[(r,k) for r,p in enumerate([i,j]) for k in range(p+1,6) if k not in (i,j)]
        for values in product(range(3),repeat=len(slots)):
            a,b=3**i,3**j
            for (r,k),digit in zip(slots,values):
                if r==0:a+=digit*3**k
                else:b+=digit*3**k
            yield 3*a,3*b

def main():
    p=ArgumentParser(description=__doc__)
    for name in ('signed_mask','group_labels','census'):p.add_argument(name,type=Path)
    p.add_argument('--rare-models',type=Path,help='Compare the exact physical tables of the seven one/two-model sums.')
    args=p.parse_args()
    raw=args.signed_mask.read_bytes()
    assert sha256(raw).hexdigest()=='41d834005d66466e7da9747b7486c3fb0ba11c79da158b101aa3155c423ce25c'
    assert sha256(args.group_labels.read_bytes()).hexdigest()=='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc'
    groups=np.memmap(args.group_labels,dtype='<u4',mode='r',shape=(3481,N))
    cells=np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder='little')[:N*N].reshape(N,N)
    blob=decompress(b64decode(file_json('nonvector-fragments.json')['data']))
    assert sha256(blob).hexdigest()=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad'
    fragments=json.loads(blob)
    catalogue=file_json('direct-census.json')['sample_record']
    nonshort=set(file_json('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
    A,opp,rep=field_tables()
    def ax(x,y):return int(rep[A[x,opp[y]]])
    def support(u,v):
        return tuple(sorted((int(rep[u]),int(rep[v]),int(rep[A[u,v]]),int(rep[A[u,opp[v]]]))))
    initial={1:0}
    native=[]
    def point(i,phase):
        return 3*sum(k*3**j for j,k in enumerate(reversed(catalogue['rows'][i])))+(catalogue['phases'][i]+phase)%3
    for i,j,k in catalogue['specification']:
        h=[point(i,0),point(j,0),point(k,1)]
        t=int(A[h[0],A[h[1],h[2]]])
        dirs={ax(x,y) for x,y in combinations(h,2)}
        native.append(set(dirs)|{int(rep[t])})
        for d in dirs: assert initial.setdefault(d,t)==t
        nonshort.update(native[-1])
    assert len(initial)==109 and len(native)==36
    nonshort.update(np.flatnonzero(cells[:,0]))
    eligible=set()
    for t in range(1,N):
        arms={D,int(rep[A[D,t]]),ax(D,t)}
        if len(arms)==3 and 0 not in arms and initial.get(int(rep[t]))!=0 and all(initial.get(a,t)==t and not cells[a,t] for a in arms):
            eligible.add(t)
    assert len(eligible)==972 and D in nonshort
    by_axis=defaultdict(list)
    mandatory=defaultdict(set)
    affine=defaultdict(set)
    for f,(_,pts,_) in enumerate(fragments):
        for x,y in combinations(pts,2):
            by_axis[ax(x,y)].append([f,x,y,int(A[x,y])])
        for x,y,z in combinations(pts,3):
            u,v,w=ax(x,y),ax(y,z),ax(x,z)
            t=int(A[x,A[y,z]])
            if u==v:affine[u].add(t)
            else: mandatory[support(u,v)].update((a,t) for a in (u,v,w))
    pairs={d:np.array(records,dtype=np.int32).T for d,records in by_axis.items()}
    dirs, tables=templates()
    local_lines=sorted({support(x,y) for x,y in combinations(dirs,2)})
    expected=json.loads(args.census.read_bytes())
    assert sorted(eligible)==expected['initial_options']
    before=np.zeros(N,dtype=np.int64);after=before.copy()
    per_space={}
    rare={t for t,count in enumerate(expected['after_count_by_sum']) if 0<count<=2}
    small_models=[]
    powers=np.arange(27)
    for u,v in quotient_planes():
        # A deliberately different basis from the two lexicographically least points.
        h=[D,int(A[u,v]),int(A[u,opp[v]])]
        points=np.zeros(27,dtype=np.int16)
        for i,b in enumerate(h):
            term=np.choose((powers//(3**i))%3,[0,b,opp[b]])
            points=A[points,term]
        assert len(set(points))==27
        axes=rep[points[dirs]];inside=set(axes.tolist())
        if any(s&inside and not s<=inside for s in native):continue
        slot={int(x):i for i,x in enumerate(axes)}
        requested=[set() for _ in axes]
        for a,j in slot.items():
            if a in initial:requested[j].add(initial[a])
            requested[j].update(affine.get(a,()))
        for q in local_lines:
            for a,t in mandatory.get(support(points[q[0]],points[q[1]]),()):
                requested[slot[a]].add(t)
        permits=~cells[axes[:,None],points].astype(bool)
        for j,a in enumerate(axes):
            if a in nonshort:permits[j,0]=False
            if requested[j]:
                if len(requested[j])>1: permits[j]=False
                else: permits[j]&=points==next(iter(requested[j]))
        permits[0]&=np.isin(points,list(eligible))
        if not np.all(permits.any(axis=1)):continue
        selected=tables[np.all(permits[np.arange(13),tables],axis=1)]
        if len(selected)==0:continue
        before += np.bincount(points[selected[:,0]],minlength=N)
        nb=len(selected)
        co=[]
        for j,a in enumerate(axes):
            if a not in pairs:continue
            f,x,y,s=pairs[a]
            # In the coset containing known x,y, each of the 25 other labels z
            # corresponds to exactly one possible local value t=x+y+z.
            z=A[opp[s,None],points]
            legal=(z!=x[:,None]) & (z!=y[:,None])
            cc=np.arange(27,dtype=np.uint32)[None,:]+27*j
            keys=groups[f[:,None],z]*np.uint32(512)+cc
            co.append(keys[legal])
        keys=np.unique(np.concatenate(co))
        linked=keys[1:]//512==keys[:-1]//512
        edges=np.unique(np.stack((keys[1:][linked]%512,keys[:-1][linked]%512),axis=1),axis=0)
        for l,r in edges:
            selected=selected[(selected[:,l//27]==l%27)==(selected[:,r//27]==r%27)]
            if not len(selected):break
        totals=points[selected[:,0]]
        after+=np.bincount(totals,minlength=N)
        for row in selected[np.isin(totals,list(rare))]:
            small_models.append((int(points[row[0]]),tuple(sorted(zip(axes.tolist(),points[row].tolist())))))
        key=tuple(sorted((int(rep[u]),int(rep[v]),int(rep[A[u,v]]),int(rep[A[u,opp[v]]]))))
        assert key not in per_space
        per_space[key]=(nb,len(selected))
    assert len(set(quotient_planes()))==11011
    assert before.tolist()==expected['before_count_by_sum'] and after.tolist()==expected['after_count_by_sum']
    assert sorted(t for t in eligible if not after[t])==expected['options_excluded']
    physical_order=sorted(support(u,v) for u,v in quotient_planes())
    assert len(set(physical_order))==11011
    assert {(physical_order[h]):(b,f) for h,b,f in expected['before_and_after_by_basis']}==per_space
    if args.rare_models:
        cases=json.loads(args.rare_models.read_bytes())
        assert sorted(small_models)==sorted((r['t'],tuple(sorted(map(tuple,r['table'])))) for r in cases)
        assert len(small_models)==13 and len(rare)==7
    print(json.dumps({'direction':D,'rref_spaces':11011,'all_unsigned_orbit_partitions':468,'signed_templates':len(tables),
                      'coarse_signed_models':int(before.sum()),'incidence_checked_signed_models':int(after.sum()),
                      'new_excluded_signed_values':len(expected['options_excluded']),'totals_with_local_models':int(np.count_nonzero(after))}))

if __name__=='__main__':
    main()
