"""Check a nine-site extremal family in integral quadratic-basis coordinates."""
import argparse
import json
from collections import Counter


def family(k):
    assert k >= 1
    s = 2**k
    t = s*s
    # Twice the coordinates: x=a+b sqrt(3), y=c+d sqrt(3).
    sites = [("O",0,0,0,0),("A1",2,0,0,0),("A2",2*t,0,0,0),
             ("B1",-1,0,0,1),("B2",-t,0,0,t),("C1",1,0,0,1),("C2",t,0,0,t),
             ("P",0,s,s,0),("Q",0,0,2*s,0)]
    profile = Counter()
    data = []
    for j, site in enumerate(sites):
        for other in sites[:j]:
            a,b,c,d = (x-y for x,y in zip(site[1:],other[1:]))
            constant = a*a+3*b*b+c*c+3*d*d
            radical = 2*(a*b+c*d)
            assert constant%4==0 and radical%4==0
            value = (constant//4,radical//4)
            assert value != (0,0)
            profile[value] += 1
            data.append([other[0],site[0],*value])
    marks = [(1+t,-s),(t*(1+t),-s*t)]
    assert {z for z in profile if z[1]} == set(marks)
    assert [profile[z] for z in marks] == [4,4]
    assert sum(profile.values()) == 36
    return {"index":k, "outer_scale":t, "edges":data,
            "counts":[[a,b,n] for (a,b),n in sorted(profile.items())]}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-index",type=int,default=128)
    args=parser.parse_args()
    sample=family(1)
    assert len(sample["counts"]) == 12
    assert sum(v<=9 for a,b,v in sample["counts"]) == 12
    for k in range(2,args.max_index+1):
        family(k)
    print(json.dumps({"max_index":args.max_index,"edge_checks":36*args.max_index,
                      "nine_site_sample":sample},indent=2))
