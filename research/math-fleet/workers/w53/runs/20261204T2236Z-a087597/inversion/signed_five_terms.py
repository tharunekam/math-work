"""Run exact inverse tests for every permitted shape of a signed five-term nonconstant part."""
from collections import Counter
from itertools import product
from fractions import Fraction
import argparse
import json
from inverse_polynomial import inspect as main_inspect, twice_tri
from audit_inverse import inspect as audit_inspect
from signed_supports import run
from fixed_output import decide
from signed_quartic import direct_check


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound",type=int)
    parser.add_argument("max_constant",type=int)
    parser.add_argument("--audit",action="store_true")
    args=parser.parse_args()
    bound,ec=args.bound,args.max_constant
    rows=[]
    hits=[]
    assert 5*(ec+5*bound)*(ec+5*bound+1)<10**6//2
    for group in run(5):
        zi=group["negative_rank"]-1
        for shape in group["supports"]:
            stats=Counter()
            counts=Counter()
            samples=list(product(range(1,bound+1),repeat=5))
            for magnitudes in samples:
                values=list(magnitudes)
                values[zi]*=-1
                index=dict(zip(shape,values))
                radix=10**6
                fixed=sum(v*radix**i for i,v in index.items())
                for e in range(ec+1):
                    counts["indices"]+=1
                    index[0]=e
                    if args.audit:
                        n=fixed+e
                        y=5*n*(n+1)
                        for _ in range(2*shape[-1]+1):
                            y,r=divmod(y,radix)
                            if r>radix//2:
                                break
                        else:
                            assert y==0
                            counts["nonnegative_output"]+=1
                            audit_inspect(list(index.items()),stats)
                    else:
                        coefficients=twice_tri(index)
                        if min(coefficients.values())<0:
                            continue
                        counts["nonnegative_output"]+=1
                        local=[]
                        main_inspect(index,stats,local)
                        if local:
                            q=[Fraction(coefficients.get(i,0),2) for i in range(2*shape[-1]+1)]
                            f=[index.get(i,0) for i in range(shape[-1]+1)]
                            for family in decide(q)["families"]:
                                hits.append({"index":f,"family":family,"direct_replay":direct_check(f,family)})
            rows.append({"degrees":shape,"negative_exponent":shape[zi],
                         "counts":dict(counts),"search":dict(stats)})
    print(json.dumps({"bound":bound,"max_constant":ec,"audit":args.audit,"rows":rows,
                      "verified_hits":hits},indent=2))


if __name__=="__main__":
    main()
