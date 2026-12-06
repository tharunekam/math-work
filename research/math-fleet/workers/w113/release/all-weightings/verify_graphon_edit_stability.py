"""Exact host projection and balanced-pattern coefficients for Vega13 edit stability."""
import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

ROWS = (300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392)
ORIGINAL = "5614a658303066b712cbd7391fa018cc8da286fca1bc1183c08b12a07b2af4d9"
NEAR = F(1,5)


def read_products(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == ORIGINAL
    census = json.loads(data)
    records = {row["support"]: row["classes"] for row in census["cert"]}
    masks = [s for s in records if all(t == s or s&t != s for t in records)]
    assert sorted(masks) == sorted(census["maximal"]) and len(masks) == 42
    products = []
    for support in masks:
        classes = [[v for v in range(13) if m>>v&1] for m in records[support]]
        assert all(classes) and len(set(sum(classes, []))) == sum(map(len, classes))
        for i, group in enumerate(classes):
            for v in group:
                assert (ROWS[v]&support) == records[support][(i-1)%5] | records[support][(i+1)%5]
        products.append((support,classes))
    return products


def projection(w, products):
    assert len(w)==13 and sum(w)==1 and min(w)>=0
    def kept(product):
        return sum(min(NEAR,sum(w[v] for v in group)) for group in product[1])
    support,classes = max(products, key=kept)
    z = [F(0)]*13
    for group in classes:
        need = NEAR
        for v in group:
            z[v] = min(w[v], need)
            need -= z[v]
        z[group[0]] += need
    tau = 1-kept((support,classes))
    assert all(sum(z[v] for v in group)==NEAR for group in classes)
    assert sum(abs(x-y) for x,y in zip(w,z))/2 == tau
    return support,z,tau


def check_patterns():
    patterns = []
    for i in range(5):
        j = (i+2)%5
        for pivot in ((i+3)%5,(i+4)%5):
            p = [F(0)]*5
            p[i]=p[j]=1
            p[pivot]=F(1,2)
            assert sum(p)==F(5,2)
            assert sum(p[k]*p[(k+1)%5] for k in range(5))/25==F(1,50)
            patterns.append(p)
    sums=[[sum(p[i]*p[j] for p in patterns)/F(10) for j in range(5)] for i in range(5)]
    for i in range(5):
        assert sorted(sums[i])==sorted([F(9,20),F(1,10),F(1,10),F(3,10),F(3,10)])
        for j in range(5):
            expected=F(9,20) if i==j else F(1,10) if (i-j)%5 in (1,4) else F(3,10)
            assert sums[i][j]==expected
    return sums


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--products",type=Path,default=Path(__file__).resolve().parent/
        "../../notes/vega-uniform/cycle-envelope/three-pentagon-halves/cyclic-fibres.json")
    parser.add_argument("--weights",nargs=13,type=F,metavar="MASS")
    parser.add_argument("--eta",type=F)
    args=parser.parse_args()
    ps=read_products(args.products)
    coeff=check_patterns()
    tested=0
    for s,gs in ps:
        w=[F(0)]*13
        for group in gs:
            for v in group:w[v]=NEAR/len(group)
        assert projection(w,ps)[2]==0
        tested+=1
        for v in range(13):
            sample=[x/F(2) for x in w]
            sample[v]+=F(1,2)
            projection(sample,ps)
            tested+=1
    sample=args.weights if args.weights else [F(1,13)]*13
    support,z,tau=projection(sample,ps)
    result={"projections_checked":tested,"pattern_coefficients":list(map(str,coeff[0])),
            "nearest_product_mask":support,"nearest_host_weighting":list(map(str,z)),"TV":str(tau)}
    if args.eta is not None:
        assert args.eta>=0
        result["edit_bound_assuming_half_minimum_at_least_one_fiftieth_minus_eta"]=str(
            20*args.eta+11*(tau-tau*tau/2))
    print(json.dumps(result))


if __name__=="__main__":
    main()
