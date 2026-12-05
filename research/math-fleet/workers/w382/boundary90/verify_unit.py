"""Validate the archived independent integer proof for each dense mask in both boundary classes."""
import gzip
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent

def audit(enumerate_region):
    receipt=json.loads((HERE/"unit-receipt.json").read_bytes())
    rows=[(a,d,w,c) for w,c in ((4,3),(12,8),(18,11),(24,14))
          for d in range(1,89//(w-1)+1) for a in range(90-(w-1)*d) if a+(w-1)*d>=45]
    assert len(rows)==1510
    for label,spec in receipt.items():
        chunks=[]
        for index,expected in enumerate(spec["chunks"]):
            raw=(HERE/("unit-"+label)/f"part-{index:02}").read_bytes()
            assert len(raw)==expected["bytes"] and hashlib.sha256(raw).hexdigest()==expected["sha256"]
            chunks.append(raw)
        blob=b"".join(chunks)
        assert len(blob)==spec["gzip_bytes"] and hashlib.sha256(blob).hexdigest()==spec["full_gzip_sha256"]
        raw=gzip.decompress(blob)
        assert hashlib.sha256(raw).hexdigest()==spec["raw_sha256"]
        words,visited=enumerate_region(spec["depth"],spec["prefix"])
        assert visited==spec["census_nodes"] and len(words)==spec["masks"]
        total_nodes=total_leaves=0
        for expected,line in zip(words,raw.splitlines(),strict=True):
            m,tree=json.loads(line);assert m==expected
            stack=[(tree,m,((1<<45)-1)^m)]
            while stack:
                node,yes,no=stack.pop()
                total_nodes+=1
                if node[0]==2:
                    _,j,on,off=node
                    assert type(j) is int and 0<=j<45
                    bit=1<<(j+45);assert not (yes|no)&bit
                    stack.extend([(on,yes|bit,no),(off,yes,no|bit)])
                    continue
                den,*ids=node
                assert den in (0,1)
                measure=[0]*90;cost=0
                for j in ids:
                    assert type(j) is int and 0<=j<len(rows)
                    a,d,w,c=rows[j];cost+=c
                    for t in range(w):measure[a+t*d]+=1
                remaining=sum(max(0,den-w) for i,w in enumerate(measure) if not no>>i&1)
                credit=sum(max(0,w-den) for i,w in enumerate(measure) if yes>>i&1)
                assert cost+remaining<41*den+credit
                total_leaves+=1
        assert total_nodes==spec["nodes"] and total_leaves==spec["leaves"]
        print(f"Independent original-window replay {label}: {len(words)} masks, {total_nodes} nodes, {total_leaves} leaves",flush=True)
