"""Independent standard-library check of the exact one-orbit exclusion, including every witness."""
import argparse
import hashlib
import json
from functools import cache
from itertools import combinations, product
from pathlib import Path

root=Path(__file__).resolve().parent
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--frozen',type=Path,default=root/'guarded-185-five.json')
cli.add_argument('--certificate',type=Path,default=root/'exact-one-host-185.json')
args=cli.parse_args()
frozen=args.frozen
certificate=args.certificate
prefix=json.loads(frozen.read_text())
proof=json.loads(certificate.read_text())
frozen_digest=hashlib.sha256(frozen.read_bytes()).hexdigest()
def digest(value):
    raw=json.dumps(value,sort_keys=True,separators=(',',':')).encode()
    return hashlib.sha256(raw).hexdigest()
if 'sample_index' in proof:
    sample=proof['sample_index']
    assert prefix['sample_index']==sample and prefix['hosts']==proof['input_hosts']
    assert proof['input_host_sha256']==digest(prefix['hosts'])
    assert proof['enumeration_exhausted'] and not proof['survivors']
    expected=proof['signed_placements_checked']
    assert expected==proof['signed_placements'] and proof['frozen_assignment_excluded_by_this_orbit']
    case=json.loads((root/'rigid-bose-screen.json').read_text())['survivors'][sample]
    assert digest(case)==proof['sample_sha256']==prefix['sample_sha256']
    i=case['infinity']
    labels={a:b for b,a in enumerate(k for k in range(10) if k!=i)}
    spec=[]
    for f in (root/'k10-factorizations.txt').read_text().splitlines()[case['factorization']].split():
        matching=[(int(f[j]),int(f[j+1])) for j in range(0,len(f),2)]
        target,=[a if a!=i else b for a,b in matching if i in (a,b)]
        spec.extend([labels[a],labels[b],labels[target]] for a,b in matching if i not in (a,b))
    assert spec==case['specification']
    K=case['rows'];p=case['phases']
    seeds=[[K[a]+[p[a]],K[b]+[p[b]],K[c]+[(p[c]+1)%3]] for a,b,c in spec]
    conclusion='The frozen '+str(len(prefix['hosts']))+'-host assignment cannot extend to a uniform 27-point plane geometry.'
else:
    sample=185
    expected=proof['visited']
    seeds=json.loads((root/prefix['base']).read_text())['long_orbit_seeds']
    assert frozen_digest==proof['frozen_sha256']
    conclusion='The frozen five-host assignment cannot extend to a uniform 27-point plane geometry.'

def small_table(size):
    def ternary(a,b):
        ans=0
        for p in (1,3,9,27):
            ans+=((a//p+b//p)%3)*p
        return ans
    return [[ternary(a,b)for b in range(size)]for a in range(size)]
small=small_table(27)
large=small_table(81)
def add(a,b): return 27*large[a//27][b//27]+small[a%27][b%27]
minus=[add(a,a)for a in range(2187)]
def sub(a,b): return add(a,minus[b])
def proj(a): return min(a,minus[a])
def enc(v): return sum(t*(3**j)for j,t in enumerate(reversed(v)))
@cache
def line(a,b):
    assert a!=b
    return frozenset((proj(a),proj(b),proj(add(a,b)),proj(sub(a,b))))
pg=[d for d in range(1,2187)if d<minus[d]]
ix={d:k for k,d in enumerate(pg)}
def model(G,h,v,a):
    L1=line(h,a)
    L2=line(v,a)
    H=frozenset([a])|G|frozenset().union(*(line(d,a)for d in G))
    assert len(H)==13
    return H,L1-{a},L2-{v},H-(G|L1|L2)
def signed_table(D,G1,G2,shorts,v,a,sa,sv):
    D=D.copy()
    for dirs,t in [(G1,minus[a]if sa else a),(G2,minus[v]if sv else v),(shorts,0)]:
        for d in dirs:
            assert D.setdefault(d,t)==t
            assert D.setdefault(minus[d],t)==t
    return D
initial={1:0,2:0}
Gs=[];holes=[]
for coords in seeds:
    x,y,z=map(enc,coords)
    defect=add(add(x,y),z)
    h=proj(defect)
    dirs={proj(sub(x,y)),proj(sub(x,z)),proj(sub(y,z))}
    for d in dirs:
        assert initial.setdefault(d,defect)==defect and initial.setdefault(minus[d],defect)==defect
    holes.append(h);Gs.append(frozenset(dirs|{h}))
assert len(set().union(*Gs))==144
old_ns=set().union(*Gs)
old_short={1}
fixed=set()
for rec in prefix['hosts']:
    i=rec['orbit'];fixed.add(i)
    v=enc(rec['vertex_v']);a=enc(rec['vertex_a'])
    H,G1,G2,shorts=model(Gs[i],holes[i],v,a)
    initial=signed_table(initial,G1,G2,shorts,v,a,*rec['signs'])
    old_ns|=H-shorts
    old_short|=shorts
old_secants=set().union(*(line(a,b)-{a,b}for a,b in combinations(old_short,2)))
assert not old_short&old_secants

def all_placements(i):
    G=Gs[i];h=holes[i]
    # List each vector three-space containing G exactly once by passing to V/G.
    sofar=set(G)
    options={}
    blocks=0
    for p in pg:
        if p in sofar: continue
        H=frozenset([p])|G|frozenset().union(*(line(d,p)for d in G))
        sofar|=H;blocks+=1
        if 1 in H or (H&old_ns)!=G: continue
        for a in H-G:
            for v in G-{h}:
                H2,G1,G2,S=model(G,h,v,a)
                assert H2==H and len(S)==4
                if (H-S)&old_short or S&old_secants:continue
                if any((line(d,e)-{d,e})&old_short for d,e in combinations(S,2)):continue
                options[(ix[v],ix[a])]=(G1,G2,S,v,a)
    assert blocks==121 and len(sofar)==1093
    return options

selected=proof['selected_orbit_zero_based']
counts={}
orientations=None
for i in range(36):
    if i in fixed: continue
    options=all_placements(i)
    counts[i]=len(options)
    if i==selected:orientations=options
assert counts=={int(k):v for k,v in proof['unsigned_counts_by_unassigned_orbit'].items()}
assert min(counts,key=lambda i:(counts[i],i))==selected
todo={(v,a,s,t)for v,a in orientations for s,t in product(range(2),repeat=2)}
signed_count=len(todo)
triangle_count=0
longest=0
for vi,ai,sa,sv,stage,status,w in proof['witnesses']:
    todo.remove((vi,ai,sa,sv))
    G1,G2,S,v,a=orientations[vi,ai]
    D=signed_table(initial,G1,G2,S,v,a,sa,sv)
    assert stage=='mandatory triangle' and status==1 and w[2]==28
    xs=[0,w[0],w[1]]
    seen=set(xs)
    assert len(seen)==3
    for k,x in enumerate(xs):
        if len(xs)>=28:break
        for y in xs[:k]:
            d=sub(x,y)
            if d not in D:continue
            z=sub(D[d],add(x,y))
            if z not in seen:
                seen.add(z);xs.append(z)
                if len(xs)==28:break
    assert len(xs)==28
    triangle_count+=1
    longest=max(longest,len(xs)-3)
assert not todo and triangle_count==signed_count==expected
print(json.dumps({'specimen':sample,'frozen':frozen.name,'frozen_sha256':frozen_digest,
    'certificate_sha256':hashlib.sha256(certificate.read_bytes()).hexdigest(),
    'selected_unassigned_orbit_zero_based':selected,'unassigned_orbits_compared':len(counts),
    'projective_three_spaces_per_support':121,'unsigned_models_after_frozen_constraints':counts[selected],
    'signed_models_exhausted':triangle_count,'explicit_28_point_witnesses_replayed':triangle_count,
    'joins_per_replayed_witness':longest,'surviving_placements':0,
    'conclusion':conclusion},indent=2))
