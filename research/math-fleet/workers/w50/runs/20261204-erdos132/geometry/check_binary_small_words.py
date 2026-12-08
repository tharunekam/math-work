"""Replay binary ranks of the W50 11 through 13 six-color equality words."""
from pathlib import Path
import hashlib
import json
import re

geom = Path(__file__).resolve().parent
data = (geom.parent/"checks/six-distance-facets/SixColourWords.lean").read_bytes().replace(b"\r\n",b"\n")
blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
assert blob=="62de72515a5fee71d15c97d18b82cf06be9b14d4"

def word_rank(n, word):
    assert len(word)==n*(n-1)//2
    pivots={}
    anchors={}
    edges=((i,j) for i in range(n) for j in range(i+1,n))
    for label,(i,j) in zip(word,edges):
        edge=1<<i|1<<j
        row=edge^anchors.setdefault(label,edge)
        while row:
            lead=row.bit_length()-1
            if lead in pivots:
                row ^= pivots[lead]
            else:
                pivots[lead]=row
                break
    return len(pivots)

results={}
for n in (11,12,13):
    block=re.search(r"def words"+str(n)+r" : List String := \[([\s\S]*?)\]",data.decode()).group(1)
    words=re.findall(r'"([0-5]+)"',block)
    ranks=[word_rank(n,w) for w in words]
    results[str(n)]={"rank":ranks,"deficient":[i for i,r in enumerate(ranks) if r<n-1]}
assert [results[str(n)]["deficient"] for n in (11,12,13)]==[[8,44,54],[13,14],[]]
print(json.dumps({"source_blob":blob,"orders":results},indent=2))
