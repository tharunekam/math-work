"""Replay the 872-seed rational point search with Python 3.10+, C++20 and GMP."""
import argparse
from fractions import Fraction
from pathlib import Path
import gzip
import hashlib
import json
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
EXPECTED="06c2c8f5354040e42b39d8cd9810d4c1b75ad435672b170fb9f016654febce64"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seeds",type=Path,help="original JSON or gzip-compressed JSON")
    ap.add_argument("work",type=Path,help="directory for intermediate files and compiler outputs")
    args=ap.parse_args()
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    raw=args.seeds.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw=gzip.decompress(raw)
    if hashlib.sha256(raw).hexdigest()!=EXPECTED:
        raise ValueError("Seed digest differs from the 872-shape source")
    seeds=work/"asymmetric-180-360-seeds.json"
    seeds.write_bytes(raw)
    table=json.loads(raw)
    with (work/"all-five.in").open("w") as stream:
        for index,item in enumerate(table):
            labels=sorted(map(Fraction,item[2]["original_five_labels"]))
            print(index,*[v for x in labels for v in (x.numerator,x.denominator)],file=stream)
    def program(name,*arguments,source=None,out=None):
        inp=(work/source).open("rb") if source else None
        dest=(work/out).open("wb") if out else None
        try:
            subprocess.run([str(work/name),*map(str,arguments)],stdin=inp,stdout=dest,check=True)
        finally:
            if inp: inp.close()
            if dest: dest.close()
    def script(name,*args):
        subprocess.run([sys.executable,str(HERE/name),*map(str,args)],check=True)
    for name in ("triple_offsets","extra_point_sieve","extra_point_exact","find_halves","certify_subgroup","certified_cosets"):
        libraries=[] if name in ("triple_offsets","extra_point_sieve") else ["-lgmpxx","-lgmp"]
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++20",str(HERE/(name+".cpp")),*libraries,"-o",str(work/name)],check=True)
    script("extra_generators.py",seeds,work)
    program("triple_offsets",4096,source="triples.in",out="triples-4096.log")
    script("extra_generators.py",seeds,work,"--hits",work/"triples-4096.log")
    with (work/"generators.in").open("rb") as inp,(work/"exact-4096.log").open("wb") as dest:
        with subprocess.Popen([str(work/"extra_point_sieve")],stdin=inp,stdout=subprocess.PIPE) as sieve:
            subprocess.run([str(work/"extra_point_exact"),str(work/"generators.in")],stdin=sieve.stdout,stdout=dest,check=True)
            sieve.stdout.close()
            if sieve.wait()!=0:
                raise RuntimeError("Modular sieve failed")
    script("check_campaign.py",seeds,work)
    program("find_halves",16384,8,source="all-five.in",out="half-16384-8.log")
    script("double_points.py",seeds,work/"half-16384-8.log",work)
    script("merge_generators.py",seeds,work)
    program("certify_subgroup",64,source="all-generators.in",out="outside.log")
    program("certified_cosets",work/"outside.log",8,source="all-generators.in",out="cosets-8.log")
    program("certified_cosets",work/"outside.log",15,8,source="all-generators.in",out="cosets-15.log")
    script("audit_cosets.py",seeds,work)


if __name__=="__main__":
    main()
