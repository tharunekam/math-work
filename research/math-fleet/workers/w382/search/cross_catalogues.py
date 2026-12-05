"""Cover all pairs of dense parity supports by original mixed four-term progressions."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys


def cover(masks):
    col=[sum(1<<i for i,m in enumerate(masks) if (m>>j)&1) for j in range(45)]
    full=(1<<len(masks))-1
    rows=[]
    for d in range(1,30,2):
        for a in range(90-3*d):
            four=[a+d*j for j in range(4)]
            left=[x//2 for x in four if x%2==0]
            right=[x//2 for x in four if x%2==1]
            ev=sum(1<<i for i in left)
            forbidden=col[right[0]]&col[right[1]]
            rows.append((ev,forbidden,a,d))
    certificates=[]
    for m in masks:
        active=[j for j,(em,om,_,_) in enumerate(rows) if em&m==em]
        pending=full
        selected=[]
        while pending:
            j=max(active,key=lambda k:(pending&rows[k][1]).bit_count())
            gain=pending&rows[j][1]
            assert gain
            selected.append(j)
            pending ^= gain
        # Directly recheck every licensed progression against the original masks.
        blocked=0
        for j in selected:
            em,colbits,a,d=rows[j]
            assert 0<=a and 0<d and a+3*d<90 and m&em==em
            blocked|=colbits
        assert blocked==full
        certificates.append([(rows[j][2],rows[j][3]) for j in selected])
    return certificates


def main(source,dest):
    masks=sorted(map(int,source.read_text().split()))
    assert len(masks)==len(set(masks))==2892 and all(m.bit_count()==23 for m in masks)
    rows=cover(masks)
    raw=json.dumps(list(zip(masks,rows)),separators=(",",":")).encode()
    packed=gzip.compress(raw,compresslevel=5,mtime=0)
    dest.write_bytes(packed)
    summary={"fixed_masks":len(masks),"moving_masks":len(masks),"ordered_pairs":len(masks)**2,
             "uncovered":0,"terms":sum(map(len,rows)),"terms_per_row":dict(sorted(Counter(map(len,rows)).items())),
             "certificate_sha256":hashlib.sha256(packed).hexdigest(),"certificate_raw_sha256":hashlib.sha256(raw).hexdigest(),
             "sorted_decimal_mask_sha256":hashlib.sha256(("".join(str(m)+"\n" for m in masks)).encode()).hexdigest(),
             "kernel_verified":False}
    dest.with_name("cross-catalogues.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary),flush=True)


if __name__=="__main__":main(*(Path(p) for p in sys.argv[1:]))
