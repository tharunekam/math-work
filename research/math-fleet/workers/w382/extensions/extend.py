"""Compute every one-site extension of every archived 23-point support using original 4-APs."""
from collections import Counter
from hashlib import sha256
import gzip,json
from pathlib import Path

HERE=Path(__file__).resolve().parent
def compute():
    masks=sorted(int(line.split()[0]) for line in (HERE.parent/"search/odd-maxima23.tsv").read_text().splitlines())
    assert len(masks)==len(set(masks))==2892
    bank=[(a,d,sum(1<<(a+j*d) for j in range(4))) for d in range(1,15) for a in range(45-3*d)]
    by_site=[[x for x in bank if (x[2]>>i)&1] for i in range(45)]
    records=[];sizes=Counter();extension_counts=Counter()
    for m in masks:
        assert m.bit_count()==23 and not any(m&b==b for _,_,b in bank)
        sup=m;witness=[]
        for i in range(45):
            if m>>i&1:continue
            new=m|(1<<i);hit=next(((a,d) for a,d,b in by_site[i] if new&b==b),None)
            if hit is None:
                sup=new|sup
                extension_counts[new]+=1
            else:witness.append((i,*hit))
        records.append((m,sup,witness));sizes[sup.bit_count()]+=1
    counts={str(k):v for k,v in sorted(sizes.items())}
    hist={str(k):v for k,v in sorted(extension_counts.items())}
    assert hist=={'31804531573431':24,'32608170874599':24} and counts=={'23':2844,'24':48}
    raw=("\n".join(json.dumps(r,separators=(",",":")) for r in records)+"\n").encode()
    report=dict(words=len(records),superset_sizes=counts,legal_extensions=hist,blocked_site_witnesses=sum(len(r[2]) for r in records),
                source_catalogue_sha256=sha256(("\n".join(map(str,masks))+"\n").encode()).hexdigest(),certificate_sha256=sha256(raw).hexdigest())
    return records,raw,report

if __name__=="__main__":
    _,raw,report=compute()
    with (HERE/"extension-witnesses.jsonl.gz").open("wb") as f,gzip.GzipFile(fileobj=f,mode="wb",filename="",mtime=0,compresslevel=6) as gz:gz.write(raw)
    (HERE/"extension-audit.json").write_text(json.dumps(report,indent=2)+"\n");print(report)
