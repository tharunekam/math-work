"""Small independent checks of the mod-8 edge identity, residual slot counts, and seeds."""
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
P=Path(__file__).resolve().parent
raw=((-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),(12,8),(13,7),(14,-4),(16,4),(20,16))
Q=((10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12))
def main():
    modtests=0
    for S in (1,3,5,7):
        for a in range(8):
            for P0 in (0,1):
                b=(S-a)%8;direction=1 if a%2==P0 else -1
                tail=a if direction==1 else b
                for r in range(P0,4,2):
                    assert (pow((b-a)%8,-1,8)-direction*(S-2*r-4*(tail%4==(r+2)%4)))%8==0
                    modtests+=1
    long=[(a if a>=0 else None,b if b>=0 else None) for a,b in raw if a<0 or b<0]
    original=[(a,b) for a,b in raw if a>=0 and b>=0]
    cores=[original]+[r['hh'] for r in json.loads((P/'eight-corrections.json').read_bytes())]
    As=[2,-1,2,-2];Bs=[(0,0,-1,1),(0,1,-1,0),(0,1,-1,0),(0,1,-1,0),(0,0,-1,1),(0,-1,-1,2),(0,-1,-1,2)]
    tests=direct=two=0
    for C in range(26,92):
        H={*range(C+10)}
        occupied=[{C+8*j-e[k] for j in range(45) for e in Q} for k in (0,1)]
        o0,i0=(H-x for x in occupied)
        for idx,core in enumerate(cores):
            for s in range(C%2,C+10,2):
                es=long+list(core)
                out={a+s for a,b in es if a is not None};inc={b+s for a,b in es if b is not None}
                if not out<=o0 or not inc<=i0: continue
                for zclass in (s%4,(s+2)%4):
                    z=next((u for u in sorted(o0-out) if u%4==zclass),None)
                    if z is None:continue
                    os=o0-out-{z};ins=i0-inc
                    delta=[sum(x%4==r for x in os)-sum(x%4==r for x in ins) for r in range(4)]
                    formula=[As[(C-r)%4]-Bs[idx][(r-s)%4]-int(z%4==r) for r in range(4)]
                    assert delta==formula;tests+=1
                    if z%4==(s+2)%4:
                        direct+=1;assert all(delta[r]==2 for r in range(C%2,4,2))
                        if (C-s)%4==(0 if idx in (0,4) else 2):
                            two+=1;assert all(v%2==0 for v in delta)
    data=json.loads((P/'physical-reductions.json').read_bytes())
    charges=0
    for r in data['original_core_direct_examples']:
        seed=r['seed_only'];groups=[seed['quartet']]+[v for _,v in seed['integer_midpoint_primitive_rows']]
        for g in groups:
            assert len({a+b for a,b in g})==1
            assert sum(Fraction(1,b-a) for a,b in g)==0;charges+=1
    print(json.dumps(dict(mod8_edge_residue_identities=modtests,slot_formula_checks=tests,direct_residue_class_checks=direct,two_forced_mixed_pole_checks=two,seed_neutrality_checks=charges)))
if __name__=='__main__':main()
