"""Materialize the pinned ordinary eleven-vertex roster for the two C++ programs."""
import gzip
import hashlib
import json
import pathlib
import sys
b=pathlib.Path(sys.argv[1]).read_bytes()
assert hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()=="1be94bd44a2c213b441ecca0fce9752245056c2d"
d=json.loads(gzip.decompress(b))
assert {k:len(v) for k,v in d.items()}=={"s11e101":2732,"s11e102":40,"s11e103":0}
for count in [101,102,103]:
    name="s11e"+str(count)
    for i,word in enumerate(d[name]):
        assert len(word)==165 and set(word)<={"0","1"} and word.count("1")==count
        print(name,i,word)
