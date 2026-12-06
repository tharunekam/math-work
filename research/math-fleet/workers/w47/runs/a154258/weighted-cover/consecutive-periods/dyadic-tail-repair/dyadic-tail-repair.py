"""Recompute dyadic deletion budgets after checking the native T6144 tile records.

Run from a directory containing the three tile-6144-h-g.ndjson records and
T4096-histogram.json. The first argument is the original consecutive-periods
directory; the second is the dyadic primitive-parts JSON in residue-covers.
Use primitive-tile.py and conditional-discriminant.c to regenerate each native
record; the manuscript gives the three shell commands.
"""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


def pinned(path, expected):
    raw=path.read_bytes()
    actual=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if actual!=expected:
        raise ValueError(f"wrong Git blob at {path}: {actual}")
    return json.loads(raw)


def check_discriminant(rec, modulus, points):
    assert int(rec["mod"])==modulus and 0<rec["root_count"]<=points
    assert len(bytes.fromhex(rec["sha256"]))==32
    divisor=int(rec["gcd"])
    if divisor==1:
        # One bin survives per distinct root, with its recorded multiplicity.
        assert 1<=rec["cap"]<=points - rec["root_count"] + 1
    else:
        assert 1<divisor<modulus and modulus%divisor==0
        children=rec["children"]
        factors=sorted(set((divisor,modulus//divisor)))
        assert [int(r["mod"]) for r in children]==factors
        for r,m in zip(children,factors):
            check_discriminant(r,m,points)
        assert rec["cap"]==max(r["cap"] for r in children)


def profile(h,g,modulus):
    path=Path(f"tile-6144-{h}-{g}.ndjson")
    rows=[json.loads(line) for line in path.read_text().splitlines()]
    assert [r["index"] for r in rows]==list(range(96))
    for r in rows:
        assert (r["T"],r["q"],r["h"],r["g"])==(6144,1024,h,g)
        assert r["x"]==r["y"]==[0,1,1] and r["tiles"]==[8,12]
        check_discriminant(r["proof"],modulus,r["points"])
    assert sum(r["points"] for r in rows)==1024**2
    return sum(r["proof"]["cap"] for r in rows)


def main():
    work=Path(sys.argv[1]); primitive=pinned(Path(sys.argv[2]),"99614770784163dd870801e0d163ea8215153298")
    old=pinned(work/"at-least-two-exceptional.json","22431078ae12bdd7c370562f1140cba3807bf590")
    orig=pinned(work/"normalized-dyadic.json","b7d36a6f8ebb62cb2b192974bf9611d070996ce3")
    hist=pinned(Path("T4096-histogram.json"),"5ebfec1c0033f5b812b3e55c21b2d64ae40317c3")
    S=2**60
    gains=[0,0]; details=[]
    for d in (4096,6144):
        parts=next(r for r in primitive["rows"] if r["d"]==d)
        prev=next(r for r in old["dyadic"]["saved_rows"] if r["D"]==d)
        layer=next(r for r in orig["low_layers"] if r["d"]==d)
        unit,rem=divmod(int(layer["units"][0])-sum(int(c) for _,c in layer["known"]),layer["unknown_quota"])
        assert rem==0 and unit in (670220511199830,878237318474622)
        residual=int(parts["unresolved"])
        for r in prev["details"]:
            p=int(r["s"])
            assert r["certified"] and residual%p==0
            while residual%p==0:
                residual//=p
        if d==4096:
            assert residual==int(hist["prime"]) and prev["tail"]==18
            assert hist["full_grid_count"]==4096**2 and hist["full_grid_cap"]==224
            new=[224*S//(4096**2)]*2
            details.append({"period":d,"individual_grid_caps":[224,224]})
        else:
            assert prev["tail"]==15 and int(parts["prime_lower_bound"])**16>residual
            a,b,c=[profile(h,g,residual) for h,g in [(0,1),(1,0),(1,1)]]
            caps=[2*a+2*b,4*c]
            new=[15*x*S//(2048**2) for x in caps]
            details.append({"period":d,"profile_caps":[a,b,c],"individual_grid_caps":caps})
        gains=[x+prev["tail"]*unit-y for x,y in zip(gains,new)]
    prior=[int(s) for s in old["dyadic_survival"]]
    # Underlying 21-field full-grid floors and independent 13-field marginal costs.
    deficits=[(J-1112*64+marginal)*S//262144 for J,marginal in [(67552,8912),(67600,8656)]]
    net=[g-d for g,d in zip(gains,deficits)]
    assert min(net)>0
    thresholds=[]
    for beta,delta in zip(prior,net):
        threshold=(1112*S-4096*(beta+delta))//S+1
        assert (threshold-1112)*S+4096*(beta+delta)>0
        assert (threshold-1-1112)*S+4096*(beta+delta)<=0
        thresholds.append(threshold)
    return {"scale":S,"periods":details,"new_independent_savings":gains,"old_localization_defects":deficits,
            "uniform_extra_over_old_eight_field_tail":net,"minimum_eight_field_survivors_for_positive_mass":thresholds}
if __name__=="__main__":
    print(json.dumps(main(),indent=2))
