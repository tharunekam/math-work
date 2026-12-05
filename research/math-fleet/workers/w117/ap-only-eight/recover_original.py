"""Expand the 1463 hosted Lean cut statements back to W02's original unsigned 16-bit preorder."""
import collections
import hashlib
import json
from pathlib import Path
import re
import struct
import sys
import zipfile

archive,original,out=map(Path,sys.argv[1:])
assert hashlib.sha256(archive.read_bytes()).hexdigest()=="c5e33f01b1cd73d0cffdc85c0c986e0a657c9104c6d3ddd09234e102801b4c32"
z=zipfile.ZipFile(archive)
steps={}
shards={}
for k in range(16):
    name=f"APShard{k:02}"
    src=z.read(name+".lean").decode()
    matches=re.findall(r"theorem step(\d+) [^\n]*\n  refuteChunk s(\d+) \[([^\]]*)\] \[([^\]]*)\] \(by decide \+kernel\) hn hp",src)
    assert matches and len(matches)==src.count("theorem step")
    ids=[]
    for decl,st,targets,blocks in matches:
        i=int(decl); assert i==int(st) and i not in steps
        refs=[int(v[1:]) for v in targets.split(",") if v]
        seq=[]
        for block in blocks.split(","):
            x=int(block,0)
            while x>1:
                x,w=divmod(x,8192);seq.append(w)
            assert x==1
        assert len(seq)<=192 and all(j<i for j in refs)
        assert collections.Counter(w-5000 for w in seq if w>=5000)==collections.Counter(range(len(refs)))
        steps[i]=(refs,seq);ids.append(i)
    shards[name]={"cuts":len(ids),"first":min(ids),"last":max(ids),"source_sha256":hashlib.sha256(src.encode()).hexdigest()}
assert set(steps)==set(range(1463))
seen=set();recovered=bytearray();sizes=collections.Counter()
def expand(i):
    assert i not in seen;seen.add(i)
    refs,seq=steps[i]
    for w in seq:
        if w>=5000:
            expand(refs[w-5000])
        else:
            d,a=divmod(w,256);d+=1
            assert a+16*d<256
            ordinal=1+a+sum(256-16*e for e in range(1,d))
            recovered.extend(struct.pack("<H",ordinal))
            sizes[d]+=1
expand(1462)
assert recovered==original.read_bytes() and len(seen)==1463 and len(recovered)==402726
doc={"basis_artifact_id":15927009370,"basis_sha256":hashlib.sha256(archive.read_bytes()).hexdigest(),
    "original_certificate_blob":"6582c4ed655e35a725cc49cf61e54d00d2201865","restored_binary_sha256":hashlib.sha256(recovered).hexdigest(),
    "restored_original_words":len(recovered)//2,"restored_bytes":len(recovered),"unique_reachable_cuts":len(seen),
    "boundary_references":sum(len(v[0]) for v in steps.values()),"restored_AP_step_sizes":dict(sorted(sizes.items())),
    "shard_sources":shards}
out.write_text(json.dumps(doc,indent=2)+"\n")
print(json.dumps({k:v for k,v in doc.items() if k!="shard_sources"}))
