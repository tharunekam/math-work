"""Cross-check a separately implemented clique search against all exact size-23 fiber maxima."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def merge(even,odd):
    return sum(1<<(2*i) for i in range(45) if even>>i&1) | sum(1<<(2*i+1) for i in range(45) if odd>>i&1)


def inspect(binary,reference):
    maxima={int(fixed):int(maximum) for fixed,maximum,_,_ in
            (line.split() for line in reference.read_text().splitlines())}
    assert len(maxima)==2892
    masks="".join(str(m)+"\n" for m in maxima).encode()
    checks=[]
    for need in [14,15,16,17,18]:
        raw=subprocess.check_output([str(binary),str(need)],input=masks)
        positive=0; nodes=0
        rows=[tuple(map(int,line.split())) for line in raw.splitlines()]
        assert [r[0] for r in rows]==list(maxima)
        for m,found,witness,n in rows:
            assert bool(found)==(maxima[m]>=need)
            if found:
                assert witness.bit_count()==need
                full=merge(m,witness)
                assert all(not(full & (full>>d) & (full>>(2*d)) & (full>>(3*d))) for d in range(1,30))
                positive+=1
            else:
                assert witness==0
            nodes+=n
        checks.append({"odd_threshold":need,"positive_fibers":positive,"search_nodes":nodes,
                       "complete_rows_sha256":hashlib.sha256(raw).hexdigest()})
    return {"source":"Independent complement coloring followed by four-role AP pruning",
        "reference_maxima_sha256":hashlib.sha256(reference.read_bytes()).hexdigest(),
        "cases":2892,"checks":checks}


if __name__=="__main__":
    print(json.dumps(inspect(Path(sys.argv[1]).resolve(),Path(sys.argv[2])),indent=2))
