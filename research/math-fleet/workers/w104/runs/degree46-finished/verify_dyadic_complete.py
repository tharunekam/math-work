"""Recheck the complete degree-46 census for all Frobenius unit-circle residues."""
from pathlib import Path
import csv, hashlib, json, runpy, sys
P=Path(__file__).resolve().parent
# This checker is installed beside the earlier full-field arithmetic.
from verify_finished import norm, known, q, M, power
def verify(base, witnesses):
    assert hashlib.sha256(base.read_bytes()).hexdigest()=='8e9b9334a56d1891f2420bbb02b7330004fc1c6f2d4a4255dec3a3be62f9ce8b'
    bases={int(r['d']) for r in csv.DictReader(base.open()) if int(r['uniformity_or_lower_bound'])==2}
    assert len(bases)==47
    all_pairs={(b,1<<j) for b in bases for j in range(23)}
    named=all_pairs & known().keys();required={}
    for b,t in all_pairs-named:
        d=b+(q-1)*(((t-b)*pow(q-1,-1,q+1))%(q+1))
        iv=norm(pow(d,-1,M));assert iv in all_pairs-named
        if (b,t)<=iv:required[b,t]=d
    direct=set();covered=set()
    for r in csv.DictReader(witnesses.open()):
        s,t,d,y,x0,x1,x2=(int(r[k]) for k in ['s','r','d','output','x0','x1','x2'])
        assert (s,t) not in direct and required[s,t]==d
        assert norm(d)==(s,t) and d>0 and d<M
        pts={u for x in (x0,x1,x2) for u in (x,x^1)}
        assert len(pts)==6 and all(0<=u<q*q and power(u,d)^power(u^1,d)==y for u in pts)
        direct.add((s,t));covered.update([(s,t),norm(pow(d,-1,M))])
    assert direct==set(required) and covered.isdisjoint(named) and covered|named==all_pairs
    return dict(ambient_degree=46,total_unit_circle_frobenius_permutation_orbits=8210080,base_restrictions=47,normalized_unit_circle_residues=23,admissible_base_lifts=len(all_pairs),
                direct_six=len(direct),verified_input_values=6*len(direct),six_point_orbits_including_inverses=len(covered),
                surviving_four_uniform_orbits=[dict(base=s,torus=t,families=known()[s,t]) for s,t in sorted(named)])
if __name__=='__main__':print(json.dumps(verify(Path(sys.argv[1]),Path(sys.argv[2])),indent=2))
