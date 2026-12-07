"""Select all new short-period denominators in the declared range and targeted decimal-pattern examples."""
import hashlib
import json
from math import gcd
from pathlib import Path
from subprocess import check_output

HERE=Path(__file__).resolve().parent


def small_order(d,cap):
    r=1
    for length in range(1,cap+1):
        r=10*r%(d*d)
        if r==1:return length
    return None


def main():
    sphere=[d for d in range(511,4001) if gcd(10,d)==1 and small_order(d,6006) is not None]
    previous={759,1461}
    additions=[9999,10001,11111]
    tests=[d for d in sphere if d not in previous]+additions
    controls=[3,11,759,1461]
    rows=[]
    for d in controls+tests:
        r=json.loads(check_output([str(HERE/'.cyclic-denominator'),str(d)],text=True))
        if d in sphere:assert r['period']==small_order(d,6006)
        rows.append(r)
    assert rows[0]['square_denominator_orbits']==3
    assert all(r['square_denominator_orbits']==0 for r in rows[1:4])
    print(json.dumps(dict(new_short_period_denominators=sorted(set(sphere)-previous),
                          short_period_criterion='511<=d<=4000, gcd(d,10)=1 and ord_(d^2)(10)<=6006',
                          separately_selected_pattern_denominators=additions,positive_controls_and_prior_regressions=controls,
                          rows=rows,full_target_checked=False,
                          source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                                         for p in [Path(__file__),HERE/'cyclic_denominator.cpp']},
                          compile_command='g++ -std=c++17 -O3 cyclic_denominator.cpp -lgmpxx -lgmp -o .cyclic-denominator'),
                     indent=2))


if __name__=='__main__':main()
