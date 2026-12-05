"""Verify a partial or final weight-nine archive from its number theoretic inputs."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys
import zipfile

here=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def module(name,file):
    spec=importlib.util.spec_from_file_location(name,here/file)
    target=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(target)
    return target

wild=module("wildcard_inputs","conductor-wildcards.py")
search=module("wildcard_search","check-wildcards.py")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("archive",type=Path)
args=parser.parse_args()
cases, modulus=wild.factor_small(9,json.loads((here/"trial-hints.json").read_text()))
assert len(cases)==53 and modulus.bit_length()==116973
with zipfile.ZipFile(args.archive) as archive:
    def read(name):
        return json.loads(archive.read(name))
    expected=read("excluded.json")
    assert len({(r["parity"],r["M"]) for r in expected})==len(expected)
    for parity in (0,1):
        sample=read(f"points-{parity}.json")
        values=[]
        for s,t in sample["points"]:
            assert s>=2 and t>=2 and (s%3 or t%3)
            assert (int(s%3!=0)+int(t%3!=0))%2!=parity
            z=wild.fibonacci_pair(s)[0]+wild.fibonacci_pair(t)[0]**2
            assert wild.separates(z,values,modulus)
            values.append(z)
        assert len(values)==sample["N"]
        for row in expected:
            if row["parity"]!=parity:continue
            c=cases[str(row["M"])]
            n=row["samples"]
            assert row["feasible"] is False and 0<n<=len(values)
            assert row["wildcards"]==c["quota"] and row["primes"]==len(c["ps"])
            columns=[search.compressed_column(values[:n],p) for p in c["ps"]]
            feasible,counts=search.exclude(columns,n,c["quota"])
            assert not feasible and counts["nodes"]>0
print(f"Verified {len(expected)} negative sectors of 106.")
