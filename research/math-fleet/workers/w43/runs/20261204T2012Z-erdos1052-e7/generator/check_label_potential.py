"""Independent exact checks for the label-specific numerical prototype."""
from fractions import Fraction
from functools import cache
import hashlib
import json
from math import isqrt
from pathlib import Path
from label_subtree_benchmark import new

BASE=Path(__file__).resolve().parent


def main():
    model=new("high",(BASE/"SevenArith.snapshot.lean").read_text(),2)
    table=json.loads((BASE/"residue_potentials.json").read_text())["tables"]["1155"]["alpha"]
    @cache
    def oracle(p,j):
        if j==0:
            ordinary=Fraction(1,2) if p%3==2 else Fraction(1)
            tab=table.get(str(p%1155))
            return min(ordinary,Fraction(*tab)) if tab else ordinary
        terms=[Fraction(1,8)]
        for m in range(2,16,2):
            q=m*p-1
            if not model.composite(q):
                terms.append((1+oracle(q,j-1))/m)
        return min(oracle(p,j-1),max(terms))
    digest=hashlib.sha256()
    comparisons=0
    # Critical cutoff and table/composite prime exceptions; small composite
    # labels included deliberately to test equality of the executable function.
    labels=list(range(5,503))+[547,1155,1157,8191,10663,131071,524287]
    for p in labels:
        for j in range(3):
            x=Fraction(model.alpha(p,j),model.D[j])
            assert x==oracle(p,j)
            digest.update(f"{p}:{j}:{x.numerator}/{x.denominator}\n".encode())
            comparisons+=1
    # Independent small primality sieve: no probable-prime classification
    # appears in the edge checks. Include m>=16 to exercise the coarse tail.
    bound=5000
    end=64*bound
    isp=bytearray([1])*(end+1);isp[0:2]=bytes(2)
    for i in range(2,isqrt(end)+1):
        if isp[i]: isp[i*i:end+1:i]=bytes(1+(end-i*i)//i)
    checks,strict,tail=[0]*3,[0]*3,[0]*3
    for q in range(5,bound+1):
        if not isp[q]:continue
        for j in range(3):
            aq=model.alpha(q,j); d=model.D[j]
            assert d//8<=aq<=d
            if j:
                assert aq<=840*model.alpha(q,j-1)
                strict[j]+=aq<840*model.alpha(q,j-1)
            for m in range(2,65,2):
                p=m*q-1
                if isp[p]:
                    ap=model.alpha(p,j)
                    assert d+ap<=m*aq
                    assert not model.composite(p)
                    checks[j]+=1
                    tail[j]+=m>=16
    out={"scope":"Finite independent arithmetic validation; no kernel proof or exhaustive set of all prime edges",
         "oracle":"Exact Fraction; all seven allowed even multipliers examined without label-cache early exits",
         "source_sha256":{p:hashlib.sha256((BASE/p).read_bytes()).hexdigest() for p in
                          ("check_label_potential.py","label_path_potential.py","label_subtree_benchmark.py",
                           "residue1155_integer_certificate.json","residue_potentials.json")},
         "oracle_comparisons":comparisons,"oracle_value_digest":digest.hexdigest(),
         "prime_q_bound":bound,"even_m_bound":64,"exact_sieved_prime_edge_checks_by_level":checks,
         "large_m_edge_checks_by_level":tail,"strict_improvements_over_previous_among_prime_q":strict,
         "verified_lean":False}
    p=BASE/"label_potential_arithmetic.receipt.json"
    assert not p.exists()
    p.write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
