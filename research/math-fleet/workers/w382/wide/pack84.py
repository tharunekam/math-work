"""Replay every integer cover on 84 sites and form the input to the ordinary Lean width checker."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

from generate import body_mask

source,dest=(Path(arg).resolve() for arg in sys.argv[1:3])
dest.mkdir(parents=True,exist_ok=True)
manifest=json.loads((source/"complete.json").read_text())
expect=json.loads((source/"domain.json").read_text())["interval_order"][1]
assert manifest["width"]==84 and manifest["half"]==42 and manifest["upper"]==40
assert expect["total"]==96356 and expect["populations"]=={"21":95418,"22":938}
rows=[(a,d,w,b) for w,b in [(4,3),(12,8),(18,11),(24,14)]
      for d in range(1,83//(w-1)+1) for a in range(84-(w-1)*d) if a+(w-1)*d>=42]
assert len(rows)==1309

def expand(t):
    if t[0]=="s":
        _,point,positive,negative=t
        assert type(point) is int and 42<=point<84
        return ["s",point,expand(positive),expand(negative)]
    den,weights=t
    assert type(den) is int and den>=0
    for i,k in weights:
        assert type(i) is int and 0<=i<len(rows) and type(k) is int and k>0
    return ["l",den,[[*rows[i],k] for i,k in weights]]

all_words={}
leaves=0
for population,key in [(21,"population21"),(22,"population22")]:
    previous=0
    maximum=-1
    files=manifest[key]
    for expected_part,info in enumerate(files):
        assert info["index"]==expected_part and info["start"]==previous
        path=source/info["path"]
        raw=path.read_bytes()
        assert len(raw)==info["bytes"] and hashlib.sha256(raw).hexdigest()==info["sha256"]
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==info["git_blob"]
        count=0
        tips=0
        for line in raw.splitlines():
            w,tree=json.loads(line)
            assert type(w) is int and maximum<w<2**42 and w.bit_count()==population and w not in all_words
            assert not any(w&w>>d&w>>(2*d)&w>>(3*d) for d in range(1,14))
            if count==0:assert w==info["first_word"]
            tips+=body_mask(42,w,expand(tree),w,((1<<42)-1)^w,40)
            all_words[w]=tree
            maximum=w
            count+=1
        assert maximum==info["last_word"] and previous+count==info["stop"]
        assert tips==info["leaves"]==count+info["splits"]
        leaves+=tips
        previous+=count
    assert previous==expect["populations"][str(population)]
domain=hashlib.sha256()
archive=dest/"physical42.jsonl.gz"
with archive.open("wb") as original,gzip.GzipFile(filename="",mode="wb",fileobj=original,mtime=0,compresslevel=4) as out:
    for w,tree in sorted(all_words.items()):
        domain.update(w.to_bytes(8,"little"))
        out.write((json.dumps([w,expand(tree)],separators=(",",":"))+"\n").encode())
assert domain.hexdigest()==expect["uint64le_sha256"] and leaves==manifest["leaves"]
receipt={"width":84,"half":42,"upper":40,"counts":expect["populations"],
         "verified":{"profiles":len(all_words),"leaves":leaves},
         "physical_sha256":hashlib.sha256(archive.read_bytes()).hexdigest()}
(dest/"width-84.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt))
