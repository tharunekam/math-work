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
    optimized=json.loads((base/"joint-wheel-receipt.json").read_text())
    name="unit-third-any-14-"+receipt["maximum_coefficient"]+"-5.txt"
    assert hashlib.sha256((work/name).read_bytes()).hexdigest()==optimized["prepared_input_sha256"]
    for mode in ("joint","wheel"):
        run(["g++","-O3","-std=c++17",base/("search-fourteen-"+mode+".cpp"),"-o",work/mode],work)
        with (work/(mode+".tsv")).open("w") as hits,(work/(mode+".log")).open("w") as log:
            run([work/mode,name],work,hits,log)
        output=(work/(mode+".tsv")).read_bytes()
        assert hashlib.sha256(output).hexdigest()==optimized["positive_output_sha256"]
        text=(work/(mode+".log")).read_text()
        counters={key:int(value) for key,value in re.findall(r"(regions|candidates|wheel|modular|primitive|affirmative)=(\d+)",text.split("DONE ")[-1])}
        expected=optimized[mode]
        for key in ("regions","candidates","modular","primitive","affirmative"):
            assert counters[key]==expected[key],(mode,key,counters,expected)
        if mode=="wheel":
            assert counters["wheel"]==expected["wheel"]
        for line in output.decode().splitlines():
            values=list(map(int,line.split()))
            a,b,c=values[:3]
            xs=values[3:]
            assert len(xs)==len(set(xs))>=5 and len({a,b,c})==3
            assert math.gcd(a,b,c)==1 and max(a,b,c)<=int(receipt["maximum_coefficient"])
            for x in xs:
                value=(1+a*x)*(1+b*x)*(1+c*x)
                assert math.isqrt(value)**2==value
        print(json.dumps({"mode":mode,"verdict":"passed","counters":counters}),flush=True)
