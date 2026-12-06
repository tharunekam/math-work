from itertools import combinations_with_replacement
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
spec = spec_from_file_location("quota_rectangle_audit", Path(__file__).with_name("quota-rectangle-audit.py"))
audit = module_from_spec(spec)
spec.loader.exec_module(audit)
rank_graph, extend = audit.rank_graph, audit.extend

# Independent direct checks of the two structural lemmas, using graph rank
# recurrence rather than the constructive missing-row proofs.
counts={'matrices':0,'unit_witness_bounds':0,'width_one_cover_checks':0,'leaf_extensions':0,'cyclic_containment_checks':0}
for q in range(5):
    for p in range(1,4):
        for rows in combinations_with_replacement(range(1<<q),p):
            counts['matrices']+=1
            unit=0; cover=0
            for i,a in enumerate(rows):
                for b in rows[i+1:]:
                    d=a^b
                    if d and d.bit_count()==1:unit|=d
                    if a&~b==0 or b&~a==0:cover|=d
            assert unit.bit_count()+1<=len(set(rows))
            counts['unit_witness_bounds']+=1
            if max(a.bit_count() for a in rows)-min(a.bit_count() for a in rows)<=1:
                assert cover==unit
                if p<=q:assert cover!=(1<<q)-1
                counts['width_one_cover_checks']+=1
            old=rank_graph(rows,q)
            for i in range(p):
                for const in [0,1]:
                    new=extend(rows,q,const,i)
                    assert rank_graph(new,q)<=old+1
                    counts['leaf_extensions']+=1
for q in range(2,13):
    for t in range(1,q):
        intervals=[sum(1<<((i+j)%q) for j in range(t)) for i in range(q)]
        for U in range(1,1<<q):
            assert sum(U&~a==0 for a in intervals)<=max(0,t-U.bit_count()+1)
            counts['cyclic_containment_checks']+=1
counts['passed']=True
print(counts)
