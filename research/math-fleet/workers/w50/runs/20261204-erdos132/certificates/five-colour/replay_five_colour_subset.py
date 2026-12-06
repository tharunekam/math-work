"""Replay only the at-most-five-colour part of the published six-colour generation.

The ordinary integer polynomial checker and independent generation are reproduced
here as computational evidence. The geometric completeness statement still needs
a Lean proof. A restricted set of primary-source files and their digests is saved.
"""
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import sys

WORK = Path.cwd()
PUB = WORK/"published/seven-distances"
HERE = PUB/"certificates"
OUT = WORK/"selection"
OUT.mkdir()
HASHES = {
  "fewdist.py": "ad122f1e69dadfbb78c4994f9e45a005a0d088c1f14bc9f3696579d571e4feff",
  "certificates/check.py": "09cbb1fa91ad7fc654a8252c641eb42a54dbba9ad2b60de93cfcbb27eb3d02ff",
  "certificates/generate.py": "a909b3e882d39c035b0c808007d39fa1c08079083b17f1919e54a15e4b715958",
  "certificates/L5.json": "05b8d5e7967c2a694f893eee6e7624f53e55671b5deb1e0abd679cca60811ab7",
  "certificates/L6.json": "e0e78c34dde9ba90430b18cc3d81bbf24ecee4c318b7626d1c7c51239a3a9147",
  "certificates/L7.json": "20c9ee087b99a82c3ddf145f62c31afb78ffa96cd09128c26c419996574acb6c",
  "certificates/L8.json": "c0f18561de78660a488a6899d267d9ab01cdf6da5c2fe78eddcb8f4b7748fc93",
  "certificates/L9.json": "3a7bb14d49d597d6a7a6824e99582a7acf3008ac24f8557e169463875c65b49d",
  "data/L10.json": "39a9595682162a7e9e5ec48d65c6a1f42210856668349bd4ced5fadf8cd6cc3f",
  "certificates/level5.jsonl": "d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a"
}
for path,digest in HASHES.items():
    if hashlib.sha256((PUB/path).read_bytes()).hexdigest() != digest:
        raise ValueError("wrong primary source: "+path)
sys.path.insert(0,str(HERE))
import generate
from check import check
from fewdist import canonical

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

LEVELS = {
    "level5.jsonl":"d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a",
    "level6.jsonl.gz":"64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab",
    "level7.jsonl.gz":"c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3",
}
original = generate.kept
def kept(n):
    rows = (json.loads((PUB/"data/L10.json").read_bytes())["patterns"] if n==10 else original(n))
    return [tuple(row) for row in rows if max(row)<5]
generate.MAX_COLOURS = 5
generate.kept = kept
proved = {}
statistics = Counter()
terms = Counter()
maximum_terms = Counter()
with (OUT/"obstructions.jsonl").open("w",encoding="utf-8") as selection:
    for name,digest in LEVELS.items():
        raw = HERE/name
        if sha(raw) != digest:
            raise ValueError("wrong obstruction bank "+name)
        reader = gzip.open if name.endswith(".gz") else open
        with reader(raw,"rt",encoding="utf-8") as handle:
            for line in handle:
                cert = json.loads(line)
                palette = max(cert["pattern"])+1
                if palette>5:
                    continue
                if not check(cert):
                    raise ValueError("invalid geometric polynomial identity")
                n=cert["n"]
                key=canonical(cert["pattern"])
                bank=proved.setdefault(n,set())
                if key in bank:
                    raise ValueError("duplicate obstruction")
                bank.add(key)
                selection.write(line if line.endswith("\n") else line+"\n")
                group=(n,palette,sum(exp for _,exp in cert["product"]))
                statistics[group]+=1
                terms[group]+=len(cert["terms"])
                maximum_terms[group]=max(maximum_terms[group],len(cert["terms"]))
        print(name,"exact coefficient-vector identities checked",sum(map(len,proved.values())),flush=True)

counts = {}
for n in range(4,11):
    survivor = {canonical(row) for row in kept(n)}
    if n==4:
        from fewdist import all_patterns
        candidates={canonical(row) for row in all_patterns(n,max_colours=5)}
    else:
        candidates=generate.candidates(n,jobs=2)
    forbidden=proved.get(n,set())
    if forbidden & survivor or candidates != survivor|forbidden:
        raise ValueError("candidate accounting failed at size "+str(n))
    counts[n]={"kept":len(survivor),"obstructions":len(forbidden),"candidates":len(candidates),
               "by_colours":dict(sorted(Counter(max(row)+1 for row in survivor).items()))}
    (OUT/("kept-"+str(n)+".json")).write_text(json.dumps(sorted(survivor),separators=(",",":"))+"\n")
    print("FULL FIVE-COLOUR LEVEL",n,counts[n],flush=True)
report={"primary":"f60293a1805d5574a842e128c09d9d1d884dc78c","primary_files":HASHES,
        "release_files":LEVELS,"selection_sha256":sha(OUT/"obstructions.jsonl"),
        "levels":counts,"by_degree":[{"n":n,"colours":k,"degree":d,"row_count":a,
                    "total_minor_terms":terms[(n,k,d)],"largest_certificate":maximum_terms[(n,k,d)]}
                     for (n,k,d),a in sorted(statistics.items())],
        "verified_with":"exact integer polynomial coefficients and primary independent complete graph generator",
        "formal_status":"The five-colour geometric completeness and numeric generation are not yet kernel-verified."}
(OUT/"five-colour-exact-replay.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report["by_degree"]),flush=True)
