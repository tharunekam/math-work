"""Certify the remaining exact-period-4096 characteristic and bind every input."""
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess
import argparse

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("outdir",type=Path)
    args=parser.parse_args()
    out=args.outdir.resolve()
    out.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).resolve().parent
    original=json.loads((here.parent/"third-largest/joint-census/residue-covers/dyadic-12288-primitive-parts.json").read_text())
    prior=json.loads((here/"at-least-two-exceptional.json").read_text())
    row=next(r for r in original["rows"] if r["d"]==4096)
    saved=next(r for r in prior["dyadic"]["saved_rows"] if r["D"]==4096)
    f=[0,1]
    for k in range(2,4098): f.append(f[-2]+f[-1])
    m=gcd(f[4096],f[4097]-1)
    proper=gcd(f[2048],f[2049]-1)
    while (factor:=gcd(m,proper))>1: m//=factor
    assert m==int(row["unresolved"]) and not row["explicit_primes"]
    for rec in saved["details"]:
        q=int(rec["s"])
        assert rec["certified"] and m%q==0
        while m%q==0: m//=q
    assert str(m)=="50023002657441668505734051281798632006164815525563108785740688607215220816049385513420452786904754250297381898342562475311659851996080980941281231807930745342088837303971841"
    cert=out/"T4096.gp"
    if not cert.exists():
        expr=f'p={m}; c=primecert(p); if(c[1][1]!=p || !primecertisvalid(c),quit(8)); write("{cert}",c); print("GENERATED"); quit(0)'
        gen=subprocess.run(["gp","-fq","-s","256M"],input=expr+"\n",text=True,capture_output=True,check=True)
        assert not gen.stderr and gen.stdout.strip()=="GENERATED"
    replay=f'c=read("{cert}"); if(c[1][1]!={m} || !primecertisvalid(c),quit(9)); print("FRESH_ROOT_VALID"); quit(0)'
    r=subprocess.run(["gp","-fq","-s","256M"],input=replay+"\n",text=True,capture_output=True,check=True)
    assert not r.stderr and r.stdout.strip()=="FRESH_ROOT_VALID"
    raw=cert.read_bytes()
    print(json.dumps({"D":4096,"prime":str(m),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw),"curves":len(json.loads(raw)),"stdout":r.stdout,"exit":r.returncode}))
if __name__=="__main__": main()
