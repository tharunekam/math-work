"""Recover every integral terminal-prime progression for the enumerated prefixes."""
import argparse, json
from pathlib import Path
from sympy import factorint, isprime
from two_prime_classification import order_search
from verify_composites import encoded_factorization


def main():
    ap=argparse.ArgumentParser();ap.add_argument("prefixes",type=Path);ap.add_argument("families",type=Path)
    args=ap.parse_args();rows=[];checked=0;absent=0
    for line in args.prefixes.read_text().splitlines():
        f,c,last=map(int,line.split())
        fac=encoded_factorization(f)
        assert c==int("".join(map(str,fac))) and last==fac[-2]
        d=f-10
        assert 10*c<d<=100*c
        first,period=order_search(10,(-pow(10*c,-1,d))%d,d)
        assert pow(10,period,d)==1
        assert all(isprime(p) and pow(10,period//p,d)!=1 for p in factorint(period))
        checked+=1
        if first is None:
            absent+=1
        else:
            while first==0 or (first<=len(str(last))+1 and (10*c*10**first+1)//d<=last):
                first+=period
            assert (10*c*pow(10,first,d)+1)%d==0
            rows.append((f,c,first,period))
    args.families.write_text("F,C,first_length,period\n"+"".join(",".join(map(str,row))+"\n" for row in rows))
    fastest=sorted(rows,key=lambda r:(r[2],r[3]))[:20]
    print(json.dumps({"input_prefixes":checked,"no_integral_lengths":absent,
        "complete_integral_progressions":len(rows),"first_lengths_at_most_20000":sum(r[2]<=20000 for r in rows),
        "twenty_earliest":fastest},sort_keys=True))
if __name__=="__main__":
    main()
