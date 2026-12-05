"""Collect a full two-parity native grid against its certified large catalogue."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys


def main(budget,grid,matrix_dir):
    root=Path(__file__).resolve().parent
    source=json.loads((root/"unrestricted-native-29.json").read_text())
    rows=[json.loads(f.read_text()) for f in grid.glob("*.json")]
    keys={(x["parity"],x["three"],x["five"]) for x in rows}
    expected=set(product((0,1),(-1,0,1,2),(-1,0,1,2,3,4)))
    assert len(rows)==48 and keys==expected
    assert all(x["budget"]==budget and x["feasible"] is False for x in rows)
    source["budget"]=budget
    source["claim"]=(f"At and above the specified parity-specific floors, the least prime factors of positive odd admissible residuals include at least {budget+1} distinct odd primes. A full counterexample progression must also use at least {budget+1} distinct odd primes.")
    source["per_parity_command"]=f"python3 run-native.py ./fast-count matrix-P.txt P {budget} ./shards"
    for p in (0,1):
        row=source["parities"][p]
        m=(matrix_dir/f"huge-matrix-{p}.txt").read_bytes()
        assert sha256(m).hexdigest()==row["matrix_sha256"]
        assert list(map(int,m.partition(b"\n")[0].split()))==[row["shifts"],4,row["explicit_primes"]]
        block=sorted((x for x in rows if x["parity"]==p),key=lambda x:(x["three"],x["five"]))
        row.update(nodes=sum(x["nodes"] for x in block),cuts=sum(x["cuts"] for x in block),shards=block)
    print(json.dumps(source,indent=2))


if __name__=="__main__":
    main(int(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]))
