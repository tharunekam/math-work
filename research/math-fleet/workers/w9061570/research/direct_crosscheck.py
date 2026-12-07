"""Compare the accelerated terminal solver to a separate brute-force enumeration."""
from math import isqrt
from pathlib import Path
import argparse, json, subprocess
from verify_composites import encoded_factorization


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("maximum_digits",type=int)
    ap.add_argument("--binary",default="./decimal_frontier")
    opt=ap.parse_args()
    lim=10**opt.maximum_digits-1
    found=set()
    candidates=0
    for f in range(1,lim//2+1):
        data=encoded_factorization(f) if f>1 else []
        lo=data[-2]+1 if data else 2
        c="".join(map(str,data))
        for q in range(lo,lim//f+1):
            n,e=f*q,1
            while n<=lim:
                candidates+=1
                if str(n)==c+str(q)+str(e):
                    found.add(f"INTEGER F={f} C={int(c or '0')} q={q} e={e} n={n}")
                e+=1
                n*=q
    native=subprocess.check_output([opt.binary,str(opt.maximum_digits),"trace"],text=True)
    traced={line for line in native.splitlines() if line.startswith("INTEGER ")}
    assert found==traced
    print(json.dumps({"max_n":lim,"naively_tested_terminal_configurations":candidates,
                      "matching_integer_roots":sorted(found),"accelerated_summary":native.splitlines()[-1]},
                     sort_keys=True))
if __name__=="__main__":
    main()
