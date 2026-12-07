#!/usr/bin/env python3
"""Regenerate every first-pair pool and verify the all-height ten-prime certificate."""
import base64
import gzip
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent
certificate=json.loads((base/"ten-prime-certificate.json").read_text())
def run(args,work,stdout=None):
    subprocess.run(list(map(str,args)),cwd=work,stdout=stdout,check=True)

with tempfile.TemporaryDirectory() as temporary:
    work=Path(temporary)
    source=gzip.decompress(base64.b64decode((base/"ten-prime-source.tsv.gz.b64").read_bytes()))
    assert hashlib.sha256(source).hexdigest()==certificate["source"]["normalized_sha256"]
    triples=[tuple(map(int,line.split())) for line in source.decode().splitlines()]
    assert len(triples)==len(set(triples))==certificate["source"]["count"]
    for a,b in triples:
        assert 0<a<=b and math.gcd(a,b)==1
        value=a*b*(a+b)
        for prime in certificate["primes"]:
            while value%prime==0:
                value//=prime
        assert value==1
    (work/"unit-abc-10.tsv").write_bytes(source)
    run(["g++","-O3","-std=c++17",base.parent/"first-pairs-stream.cpp","-o",work/"first-pairs"],work)
    run([work/"first-pairs",10,"unit-abc-10.tsv","unit-pairs-raw-10.tsv"],work)
    with (work/"unit-pairs-sorted-10.tsv").open("w") as target:
        run(["sort","-T",work,"-S","32M","-k1,1n","-k2,2n","-k3,3n",
             "unit-pairs-raw-10.tsv"],work,target)
    run([sys.executable,base.parent/"first-pairs-group.py",10,6],work)
    pools=json.loads((work/"unit-pair-pools-10.json").read_text())
    assert len(pools)==certificate["first_pairs"]["at_least_six"]
    assert all(max(a,b,*heights)<2**64 for a,b,heights in pools)
    run([sys.executable,base/"local-blocks.py",10],work)
    run(["g++","-O3","-std=c++17",base/"local-six-fast.cpp","-o",work/"local-six"],work)
    run([work/"local-six","unit-six-blocks-10.txt","frontier.txt"],work)
    rows=[]
    for line in (work/"frontier.txt").read_text().splitlines():
        values=list(map(int,line.split()))
        rows.append((values[0],values[1],values[2],values[3::2],values[4::2]))
    assert len(rows)==certificate["local"]["frontier"]
    run([sys.executable,base/"cover-prepare.py","frontier.txt","cover-input.txt","squareclasses.json"],work)
    run(["g++","-O3","-std=c++17",base/"cover-compact.cpp","-o",work/"cover"],work)
    run([work/"cover","cover-input.txt","cover.json"],work)
    cover=json.loads((work/"cover.json").read_text())
    assert [triple for triple,indices in cover]==certificate["triples"]
    for first in range(0,len(cover),20):
        last=min(first+20,len(cover))
        run(["node","--max-old-space-size=160",base/"verify-ten-fields.mjs",
             base/"ten-prime-certificate.json",first,last],work)
    seen=set()
    counts={"first":0,"second":0,"empty":0}
    for index,(triple,indices) in enumerate(cover):
        result=certificate["results"][index]
        assert result["status"]=="closed" and not result.get("error")
        for row_id in indices:
            assert row_id not in seen
            seen.add(row_id)
            a,b,g,heights,multipliers=rows[row_id]
            assert math.gcd(*heights)==g
            allowed={(h//g,d) for h,d in zip(heights,multipliers)}
            assert all(tuple(pair) in allowed for pair in triple)
            surviving=[]
            for c in map(int,result["solutions"]):
                if all((1+c*(h//g))%d==0 and
                       math.isqrt((1+c*(h//g))//d)**2*d==1+c*(h//g)
                       for h,d in zip(heights,multipliers)):
                    surviving.append(c)
            assert len(surviving)<=1 and all(c in (g*a,g*b) for c in surviving)
            key="empty" if not surviving else "first" if surviving[0]==g*a else "second"
            counts[key]+=1
    assert seen==set(range(len(rows))) and counts==certificate["counts"]
    print(json.dumps({"verdict":"passed","six_sets":len(rows),"fields":len(cover),"counts":counts}))
