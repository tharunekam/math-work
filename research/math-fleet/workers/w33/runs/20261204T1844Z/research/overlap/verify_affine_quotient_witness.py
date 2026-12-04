"""Independent exact checker of a below-half Q63 star normal form.

This imports no discovery code. Every affine plane is checked directly.
Star optimality is certified by a separate include/exclude recursion using
explicit clique-cover upper bounds and integer weight bounds. Every branch
is either explored or ruled out by a checked combinatorial bound.
"""
from collections import Counter
from datetime import datetime,timezone
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json,platform,time

ROOT=Path(__file__).resolve().parent
INPUT=ROOT/'affine-q64-minvar-positive-D.json'
raw=INPUT.read_bytes();obj=json.loads(raw);adj=obj['adjacency_masks']
q=len(adj);n=q-1
assert q==64
assert all(0<=a<1<<q for a in adj)
assert all(not(adj[v]>>v)&1 for v in range(q))
assert all(((adj[x]>>y)&1)==((adj[y]>>x)&1)for x in range(q)for y in range(q))
edges=[(x,y)for x,y in combinations(range(q),2)if(adj[x]>>y)&1]
assert len(edges)==753
planes={tuple(sorted((v,v^a,v^b,v^a^b)))for v in range(q)
        for a,b in combinations(range(1,q),2)}
assert len(planes)==q*(q-1)*(q-2)//24==10416
cycles=0
for a,b,c,d in planes:
    for order in [(a,b,c,d),(a,b,d,c),(a,c,b,d)]:
        cycles+=1
        assert not all((adj[order[i]]>>order[(i+1)%4])&1 for i in range(4))
assert cycles==31248
degrees=[a.bit_count()for a in adj]

def verify_link(conflict,weights,old):
    """Prove no independent set improves (cardinality, -weight)."""
    size=old.bit_count()
    cost=sum(weights[i]for i in range(n)if(old>>i)&1)
    assert all(not(conflict[i]&old)for i in range(n)if(old>>i)&1)
    nodes=0;cardinality_prunes=0;weight_prunes=0;leaves=0
    def prove(left,taken,taken_cost):
        nonlocal nodes,cardinality_prunes,weight_prunes,leaves
        nodes+=1
        if not left:
            leaves+=1
            assert taken<size or taken==size and taken_cost>=cost
            return
        # Partition the remaining vertices into cliques of the conflict
        # graph. An independent set can take at most one from each clique.
        remaining=left;cliques=[]
        while remaining:
            clique=0;available=remaining
            while available:
                choices=[i for i in range(n)if(available>>i)&1]
                v=max(choices,key=lambda i:(conflict[i]&available).bit_count())
                bit=1<<v;clique|=bit;remaining&=~bit;available&=~bit
                available&=conflict[v]
            assert clique and not(clique&~left)
            assert all((clique&~(1<<i))&~conflict[i]==0 for i in range(n)if(clique>>i)&1)
            cliques.append(clique)
        assert sum(c.bit_count()for c in cliques)==left.bit_count()
        assert sum(cliques)==left
        upper=taken+len(cliques)
        if upper<size:
            cardinality_prunes+=1;return
        if upper==size:
            need=size-taken
            cheapest=sorted(weights[i]for i in range(n)if(left>>i)&1)[:need]
            if taken_cost+sum(cheapest)>=cost:
                weight_prunes+=1;return
        choices=[i for i in range(n)if(left>>i)&1]
        v=max(choices,key=lambda i:(conflict[i]&left).bit_count())
        bit=1<<v
        prove((left&~bit)&~conflict[v],taken+1,taken_cost+weights[v])
        prove(left&~bit,taken,taken_cost)
    prove((1<<n)-1,0,0)
    return {'nodes':nodes,'cardinality_prunes':cardinality_prunes,
            'weight_prunes':weight_prunes,'leaves':leaves}

start=time.monotonic();records=[]
for v in range(q):
    vertices=[y for y in range(q)if y!=v]
    conflicts=[0]*n
    for i,j in combinations(range(n),2):
        y,z=vertices[i],vertices[j];t=v^y^z
        if(adj[y]>>t)&1 and(adj[z]>>t)&1:
            conflicts[i]|=1<<j;conflicts[j]|=1<<i
    old=sum(1<<i for i,y in enumerate(vertices)if(adj[v]>>y)&1)
    weights=[2*(degrees[y]-((old>>i)&1))+1 for i,y in enumerate(vertices)]
    record=verify_link(conflicts,weights,old);record['vertex_type']=v
    records.append(record)

delta=Fraction(sum(d*d for d in degrees),2*q)-Fraction(n*len(edges),q)+Fraction(n*(n-1),8)
assert delta==Fraction(387,16)
density=Fraction(2*len(edges),q*n)
assert density==Fraction(251,672)<Fraction(1,2)
receipt={'verified_at_utc':datetime.now(timezone.utc).isoformat(),
         'command':'python3 w33-research/overlap/verify_affine_quotient_witness.py',
         'python_version':platform.python_version(),'seconds':time.monotonic()-start,
         'input_sha256':sha256(raw).hexdigest(),
         'verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
         'quotient_vertices':q,'cube_dimension':n,'quotient_edges':len(edges),
         'density_exact':str(density),'below_one_half':True,
         'D_over_cube_vertices_exact':str(delta),
         'D_over_vertices_dimension_squared_exact':str(delta/(n*n)),
         'degree_histogram':dict(Counter(degrees)),
         'affine_planes_checked':len(planes),'affine_cycles_checked':cycles,
         'all_star_edge_optima_and_minimum_energy_ties_checked':True,
         'exact_branch_nodes':sum(r['nodes']for r in records),
         'per_vertex':records,'dense_normal_form_counterexample_claim':False,
         'global_extremality_claim':False,'full_erdos86_proof_claim':False,
         'graph_lift_verified_in_Lean':False,'exit_status':0}
(ROOT/'affine-q64-verification-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items()if k!='per_vertex'},indent=2))
