"""Find exact polarized-energy margins in every one of the original Grötzsch simplices."""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
import itertools, base64, json, lzma, math, sys

T = 23040
def compute(d):
    groups=d['groups']
    group = [next(i for i,g in enumerate(groups) if x in g) for x in range(11)]
    edges = [(k,(k+1)%5) for k in range(5)] + [(5+k,(k+s)%5) for k in range(5) for s in (-1,1)] + [(5+k,10) for k in range(5)]
    adj = [[b for a,b in edges if a==i]+[a for a,b in edges if b==i] for i in range(11)]
    assert len(edges)==20 and all(not(set(adj[i])&set(adj[j])) for i,j in edges)
    selectors={}; H=[]; degrees=[]
    @lru_cache(None)
    def translate(b,s):
        row=d['half_bank'][b]; den=s*12; h=tuple(z*T//den for z in row)
        assert all(z*T==v*den for z,v in zip(row,h)) and sum(h)==T//2
        if h not in selectors:
            selectors[h]=len(H);H.append(h);degrees.append([sum(h[j] for j in neigh) for neigh in adj])
        return selectors[h]
    @lru_cache(None)
    def gap(i,j):
        cost=sum(a*b for a,b in zip(H[i],degrees[j])); delta=T*T-25*cost
        assert delta>=0
        return delta
    ind=[m for m in range(2048) if all(not(m>>a&1 and m>>b&1) for a,b in edges)]
    imax=[m for m in ind if not any(m!=n and m&n==m for n in ind)]
    assert len(imax)==16
    @lru_cache(None)
    def active(p):
        twice=[2*p[g]//len(groups[g]) for g in group]; W=sum(p)
        return (sum((int(w==0)<<i) for i,w in enumerate(twice)),
                sum((int(5*sum(w for i,w in enumerate(twice) if m>>i&1)==4*W)<<j) for j,m in enumerate(imax)))
    cliques=0; bad_positive=0;bad_interior=0;bad_all=0;largest_tight=0;min_nonzero=None
    witness_no_active=None
    leaves=0;strict_uniform_leaves=0;closed_gap=0;least=None;worst=None;max_depth=0
    for idx,(indices,program) in enumerate(zip(d['simplices'],d['trees'])):
        it=iter(program);local=0
        def visit(cell,depth):
            nonlocal local,leaves,strict_uniform_leaves,closed_gap,least,worst,max_depth
            nonlocal cliques,bad_positive,bad_interior,bad_all,largest_tight,min_nonzero,witness_no_active
            entry=next(it)
            if not isinstance(entry,list):
                i,j=divmod(-entry-1,7);assert 0<=i<j<7
                p,q=cell[i],cell[j];a,b=sum(p),sum(q);r=tuple(x*b+y*a for x,y in zip(p,q));g=math.gcd(*r)
                m=tuple(x//g for x in r)
                l=cell.copy();l[j]=m;visit(l,depth+1);l=cell.copy();l[i]=m;visit(l,depth+1)
                return
            ids=tuple(translate(b,sum(p)) for b,p in zip(entry,cell))
            for h,p in zip(ids,cell):
                assert all(v*sum(p)*len(groups[g])<=T*p[g] for v,g in zip(H[h],group))
            gaps=[gap(h,k) for h in ids for k in ids]
            positive=[g for g in gaps if g]
            if positive:
                v=min(positive);min_nonzero=v if min_nonzero is None else min(min_nonzero,v)
            loops=[i for i in range(7) if gaps[8*i]==0]
            for length in range(1,len(loops)+1):
                for clique in itertools.combinations(loops,length):
                    if any(gaps[i*7+j] for i,j in itertools.combinations(clique,2)):continue
                    if any(k not in clique and all(gaps[k*7+i]==0 for i in clique) for k in loops):continue
                    z=(1<<11)-1;indmask=(1<<16)-1
                    for i in clique:
                        a,b=active(cell[i]);z&=a;indmask&=b
                    largest_tight=max(largest_tight,length);cliques+=1
                    bad_positive+=int(not z);bad_interior+=int(not indmask);bad_all+=int(not z and not indmask)
                    if not z and not indmask and witness_no_active is None:witness_no_active=[idx,local,clique]
            raw=sum(gaps)
            if least is None or raw<least:least=raw;worst=[idx,local]
            strict_uniform_leaves+=int(min(gaps)>0)
            closed_gap=max(closed_gap,min(gaps))
            leaves+=1;local+=1;max_depth=max(max_depth,depth)
        visit([tuple(d['vertices'][i]) for i in indices],0)
        assert next(it,None) is None
    assert leaves==114965 and least>0
    factor=Fraction(least,25*T*T)
    return {'ticks':T,'leaves':leaves,'max_depth':max_depth,'distinct_normalized_halves':len(H),
            'distinct_ordered_half_pairs':gap.cache_info().currsize,'least_sum_gap_numerator':least,
            'least_sum_gap_at_root_and_leaf':worst,'all_49_strict_leaves':strict_uniform_leaves,
            'maximal_tight_clique_occurrences':cliques,'maximum_tight_clique_size':largest_tight,
            'tight_cliques_without_common_zero_vertex':bad_positive,'tight_cliques_without_common_saturated_independent_set':bad_interior,
            'tight_cliques_without_either_active_constraint':bad_all,'example_if_present':witness_no_active,
            'smallest_positive_polarized_gap':str(Fraction(min_nonzero,25*T*T)),
            'largest_single_leaf_uniform_gap':str(Fraction(closed_gap,25*T*T)),
            'coefficient_for_min_barycentric_squared':str(factor),
            'minimum_certified_barycentre_margin':str(factor/49),
            'barycentre_TV_radius_if_independent_mass_at_most_two_fifths':str(factor*5/(4*49)),
            'middle_half_TV_radius_if_independent_mass_at_most_two_fifths':str(factor*5/(4*196))}
if __name__=='__main__':
    if len(sys.argv)>1: compressed=Path(sys.argv[1]).read_bytes()
    else:
        parts=[]
        for line in sys.stdin:
            if line.strip()=='END':break
            parts.append(line.strip())
        compressed=base64.b64decode(''.join(parts))
    import hashlib
    assert hashlib.sha256(compressed).hexdigest()=='77db2cb8a7cefc3c8d8723ddd2b080fe9970df92bd4e61da18d227e5c2dad748'
    print(json.dumps(compute(json.loads(lzma.decompress(compressed))),indent=2))
