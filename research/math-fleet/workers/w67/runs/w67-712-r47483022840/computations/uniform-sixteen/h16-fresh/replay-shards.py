"""Validate regenerated search batches against the pinned journal, preserving progress across interruptions."""
import argparse
import errno
import gzip
import hashlib
import json
import os
from pathlib import Path
import time
import hereditary

R=Path(__file__).resolve().parent
ORIGINAL={"13":("h16search/seeds12-172.gz",172),"14":("h16-e172/ordinary172-h16.txt.gz",218)}

def save(path,b):
    while True:
        try:
            q=path.with_suffix(path.suffix+".tmp");q.write_bytes(b);q.replace(path);return
        except OSError as exc:
            if exc.errno!=errno.ENOSPC:raise
            time.sleep(2)

def main():
    ap=argparse.ArgumentParser();ap.add_argument("order",choices=ORIGINAL);ap.add_argument("lane",type=int)
    ap.add_argument("lanes",type=int);args=ap.parse_args()
    N=int(args.order);name,target=ORIGINAL[args.order]
    journal=[json.loads(l)for l in (R/f"order{N}.jsonl").read_text().splitlines()]
    folder=R/f"h{N}e{target}";folder.mkdir(exist_ok=True)
    D=R/f"fresh-{N}";D.mkdir(exist_ok=True)
    log=D/f"lane-{args.lane}-of-{args.lanes}.jsonl"
    existing={json.loads(l)["start"] for l in log.read_text().splitlines()} if log.exists() else set()
    rawhash=hashlib.sha256();size=0
    with gzip.open(R.parent/name,"rb") as inp,log.open("a") as audit:
        for ix,r in enumerate(journal):
            assert r["start"]==size
            data=[next(inp) for _ in range(r["count"])]
            rawhash.update(b"".join(data));size+=len(data)
            if ix%args.lanes!=args.lane or r["start"]in existing:continue
            a=hereditary.one((N-1,target,r["start"],[w.decode().rstrip("\n")for w in data]))
            assert a==r
            digest=hashlib.sha256();lines=0;src=folder/f"{r['start']:07}.gz"
            with gzip.open(src,"rb")as f:
                for chunk in iter(lambda:f.read(262144),b""):digest.update(chunk);lines+=chunk.count(b"\n")
            assert digest.hexdigest()==r["accepted_sha256"] and lines==r["accepted"]
            if N==13:src.replace(D/src.name)
            else:src.unlink()
            print(json.dumps(a,separators=(",",":")),file=audit,flush=True)
        assert not inp.read(1)
    assert rawhash.hexdigest()=={"13":"3d66a635eb254930f150b7e0bf7ad69987bc2363a948ccd0ba40d8fd44241405",
        "14":"ac2cf5ba652dd906422907cc0717c04f109153e5308f4aa80a66bcba960bf572"}[args.order]
    rows=[json.loads(l)for l in log.read_text().splitlines()]
    assert rows==journal[args.lane::args.lanes]
    print(json.dumps({"order":N,"lane":args.lane,"lanes":args.lanes,"batches":len(rows),
                      "parents":sum(r["count"]for r in rows),"eligible":sum(r["accepted"]for r in rows),
                      "input_sha256":rawhash.hexdigest()}),flush=True)

if __name__=="__main__":main()
