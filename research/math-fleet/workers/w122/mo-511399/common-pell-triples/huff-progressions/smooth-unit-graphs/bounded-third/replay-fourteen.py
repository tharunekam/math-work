#!/usr/bin/env python3
"""Reconstruct the complete fourteen-prime coefficient search."""
import base64
import gzip
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent
receipt=json.loads((base/"fourteen-prime-receipt.json").read_text())
def run(args,work,stdout=None,stderr=None):
    subprocess.run(list(map(str,args)),cwd=work,stdout=stdout,stderr=stderr,check=True)

with tempfile.TemporaryDirectory() as temporary:
    work=Path(temporary)
    raw=gzip.decompress(base64.b64decode((base/"fourteen-prime-source.tsv.gz.b64").read_bytes()))
    assert hashlib.sha256(raw).hexdigest()==receipt["source"]["normalized_sha256"]
    source=[tuple(map(int,line.split())) for line in raw.decode().splitlines()]
    assert len(source)==len(set(source))==receipt["complete_primitive_unit_triples"]
    for a,b in source:
        assert 0<a<=b and math.gcd(a,b)==1
        value=a*b*(a+b)
        for prime in receipt["primes"]:
            while value%prime==0:
                value//=prime
        assert value==1
    (work/"unit-abc-14.tsv").write_bytes(raw)
    run(["g++","-O3","-std=c++17",base.parent/"first-pairs-stream.cpp","-o",work/"first-pairs"],work)
    run([work/"first-pairs",14,"unit-abc-14.tsv","unit-pairs-raw-14.tsv"],work)
    with (work/"unit-pairs-sorted-14.tsv").open("w") as target:
        run(["sort","-T",work,"-S","32M","-k1,1n","-k2,2n","-k3,3n",
             "unit-pairs-raw-14.tsv"],work,target)
    run([sys.executable,base.parent/"first-pairs-group.py",14,5],work)
    profile=json.loads((work/"unit-pair-profile-14.json").read_text())
    assert profile["pairs"]==receipt["primitive_first_pairs"]
    assert profile["height_rows"]==receipt["distinct_height_rows"]
    assert profile["retained"]==receipt["pools_with_at_least_five"]
    assert profile["histogram"]["5"]==receipt["pools_with_exactly_five"]
    run([sys.executable,base/"prepare-fourteen.py",14,receipt["maximum_coefficient"],5],work)
    run(["g++","-O3","-std=c++17",base/"search-fourteen.cpp","-o",work/"search"],work)
    name="unit-third-any-14-"+receipt["maximum_coefficient"]+"-5.txt"
    with (work/"hits.tsv").open("w") as hits,(work/"search.log").open("w") as log:
        run([work/"search",name],work,hits,log)
    text=(work/"search.log").read_text()
    summary=re.search(r"DONE regions=(\d+) candidates=(\d+) modular=(\d+) primitive=(\d+) affirmative=(\d+)",text)
    assert summary
    assert list(map(int,summary.groups()))==[
        receipt["prepared_regions"],receipt["progression_terms"],receipt["modular_survivors"],
        receipt["primitive_survivors_after_modular_filter"],len(receipt["positive_models"])]
    observed=[]
    for line in (work/"hits.tsv").read_text().splitlines():
        values=list(map(int,line.split()))
        a,b,c=values[:3]
        xs=sorted(values[3:])
        assert len(xs)==len(set(xs))>=5 and len({a,b,c})==3
        assert math.gcd(a,b,c)==1 and max(a,b,c)<=int(receipt["maximum_coefficient"])
        for x in xs:
            value=(1+a*x)*(1+b*x)*(1+c*x)
            assert math.isqrt(value)**2==value
        observed.append({"coefficients":sorted([a,b,c]),"inputs":xs})
    assert observed==receipt["positive_models"]
    print(json.dumps({"verdict":"passed","counters":list(map(int,summary.groups())),
                      "positive_models":observed}),flush=True)
