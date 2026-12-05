"""Verify an original RUP certificate incrementally without storing learnt hints in RAM."""
from array import array
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from residual_rup import read_inputs


def tuples(stream):
    data=""
    decoder=json.JSONDecoder()
    while '"steps":[' not in data:
        part=stream.read(65536)
        if not part or len(data)>262144:raise ValueError("missing certificate header")
        data+=part
    prefix,data=data.split('"steps":[',1)
    yield json.loads(prefix.rstrip(",")+"}")
    begin=True
    while True:
        data=data.lstrip()
        while not data:
            data=stream.read(65536).lstrip()
            if not data:raise ValueError("missing certificate terminator")
        if data.startswith("]"):
            if (data+stream.read()).strip()!="]}":raise ValueError("trailing certificate bytes")
            return
        if not begin:
            if data[0]!=",":raise ValueError("missing row delimiter")
            data=data[1:].lstrip()
        while True:
            try:
                row,end=decoder.raw_decode(data)
                break
            except json.JSONDecodeError:
                extra=stream.read(65536)
                if not extra:raise ValueError("truncated learned row")
                data+=extra
        yield row
        begin=False
        data=data[end:]


def check(root,file):
    db,ledger,allowed=read_inputs(root/"inputs")
    def signed_header(meta):
        k=meta["ledger_index"]
        assert k in allowed and meta["cube"] == ledger[k]["cube"]
        return {"ledger_index":k}
    return check_bound(db, file, signed_header)


def check_bound(original, file, validate_identity):
    """Replay every hint after checking the guard against an independent source."""
    db=list(original)
    base_len=len(db)
    op=gzip.open if file.suffix==".gz" else open
    with op(file,"rt") as stream:
        steps=iter(tuples(stream))
        meta=next(steps)
        identity=validate_identity(meta)
        cube=meta["cube"]
        assert meta["original_clauses"]==len(db)
        db.extend((lit,) for lit in cube)
        count=nhints=0
        terminal=False
        for clause,hints in steps:
            assert not terminal and hints
            falsified=set(clause)
            assert not any(-lit in falsified for lit in falsified)
            for pos,reason in enumerate(hints):
                assert 1<=reason<=len(db)
                active=None
                for lit in db[reason-1]:
                    if -lit in falsified:raise ValueError("satisfied hint")
                    if lit not in falsified:
                        if active is not None:raise ValueError("non-unit hint")
                        active=lit
                if active is None:
                    if pos!=len(hints)-1:raise ValueError("surplus conflict hints")
                    break
                falsified.add(-active)
            else:raise ValueError("no contradiction")
            db.append(array("h",clause))
            count+=1
            nhints+=len(hints)
            terminal=not clause
        assert terminal
    with file.open("rb") as raw:
        digest=hashlib.file_digest(raw,"sha256").hexdigest()
    return {**identity,"base":base_len,"guard_size":len(cube),"rows":count,
            "hints":nhints,"compressed_sha256":digest,"last_clause":[],"exit_status":0}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("certificates",type=Path,nargs="+")
    args=p.parse_args()
    for f in args.certificates:
        print(json.dumps(check(args.root,f)),flush=True)
