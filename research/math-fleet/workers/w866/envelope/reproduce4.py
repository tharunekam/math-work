"""Reproduce all 928 rows using the W91 archive, this search and the gain-three prime search."""
import argparse
import csv
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

orders=(113,121,125,127,128,131,137,139,149,151,157,163,167,169,173,179,181,191,193,197,199,211,223,227)
parser=argparse.ArgumentParser()
parser.add_argument("phases",type=Path)
parser.add_argument("prime_search",type=Path)
parser.add_argument("output",type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
with TemporaryDirectory() as name:
    work=Path(name)
    for source,dest in [(args.prime_search,work/"prime"),(here/"crop.cpp",work/"crop")]:
        subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror",source,"-o",dest],check=True)
    r=subprocess.run([work/"prime",args.phases,"100","1027","4","15000",work/"prime.csv"])
    assert r.returncode==1
    with (work/"prime.csv").open() as f:
        rows={int(r["m"]):[r["m"],"Bose",r["q"],r["d"],r["start"],r["width"]] for r in csv.DictReader(f)}
    missing=sorted(set(range(100,1028))-rows.keys())
    assert missing==[114,115,116,117,118,119,141,200]
    subprocess.run(["python3",here/"singer.py",args.phases,",".join(map(str,orders)),work/"bases.json"],check=True)
    bases=json.loads((work/"bases.json").read_bytes())
    with (work/"bases.txt").open("w") as f:
        for q in orders:
            row=bases[str(q)]
            print("Singer",q,row["modulus"],len(row["marks"]),*row["marks"],file=f)
    (work/"targets.txt").write_text("".join(f"{m} 4\n" for m in missing))
    subprocess.run([work/"crop",work/"bases.txt",work/"targets.txt",work/"extra.csv"],check=True)
    with (work/"extra.csv").open() as f:
        for r in csv.DictReader(f):
            m=int(r["m"]); assert m not in rows
            rows[m]=[r[k] for k in ("m","family","q","d","start","width")]
    with args.output.open("w") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["m","family","q","d","start","width"])
        w.writerows(rows[m] for m in range(100,1028))
