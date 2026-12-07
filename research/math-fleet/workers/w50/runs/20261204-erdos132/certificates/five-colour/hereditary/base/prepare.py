"""Normalize the pinned primary banks without changing edge order or hues."""
import gzip
import hashlib
import json
import sys
from pathlib import Path

bank, output = map(Path,sys.argv[1:])
expected = {
    "L5.json": "05b8d5e7967c2a694f893eee6e7624f53e55671b5deb1e0abd679cca60811ab7",
    "L6.json": "e0e78c34dde9ba90430b18cc3d81bbf24ecee4c318b7626d1c7c51239a3a9147",
    "level5.jsonl": "d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a",
    "level6.jsonl.gz": "64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab",
}
for name,digest in expected.items():
    with (bank/name).open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest() == digest, name
def row(out,kind,n,i,word):
    assert len(word)==n*(n-1)//2 and max(word)<=4
    print(kind,n,i,"".join(map(str,word)),file=out)
with output.open("w",encoding="utf-8",newline="\n") as out:
    for n in (5,6):
        table=json.loads((bank/f"L{n}.json").read_bytes())
        for i,w in enumerate(table["patterns"]):
            if max(w)<5: row(out,"K",n,i,w)
    for n in (5,6):
        op=open if n==5 else gzip.open
        path=bank/("level5.jsonl" if n==5 else "level6.jsonl.gz")
        with op(path,"rb") as f:
            for i,line in enumerate(f):
                q=json.loads(line)
                if q["n"]==n and max(q["pattern"])<5: row(out,"F",n,i,q["pattern"])
