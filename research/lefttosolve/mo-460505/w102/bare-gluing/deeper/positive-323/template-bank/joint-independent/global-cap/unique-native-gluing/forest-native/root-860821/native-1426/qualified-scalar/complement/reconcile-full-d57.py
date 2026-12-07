"""Rebuild the D(1297)=57 union from its two certified native donors."""
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import zlib


def main():
    final = json.loads(Path(__file__).with_name("d57-all-planes-1505238.json").read_bytes())
    def fetch(key):
        pin, path = final["inputs"][key]
        return json.loads(subprocess.check_output(["git","show",pin+":"+path]))
    def mask(doc):
        raw = zlib.decompress(base64.b64decode(doc["bitmask_zlib_base64"]))
        assert len(raw) == 597872 and hashlib.sha256(raw).hexdigest() == doc["bitmask_sha256"]
        return raw
    assert fetch("cover")["exhaustive_mark7_donors"] == [1352,1426]
    a,b,c,d=map(lambda k:mask(fetch(k)),["bare","donor1352","donor1426","previous"])
    both=bytes(w|z|(x&y) for w,x,y,z in zip(a,b,c,d))
    assert both==mask(final)
    assert sum(t.bit_count() for t in both)==final["signed_cells"]==1505238
    assert sum(t.bit_count() for t in d)==1479206
    print(json.dumps(dict(checked_bytes=len(both),prior_signed_cells=1479206,new_short_orbits=4,new_long_orbits=8676,final_signed_cells=1505238,sha256=hashlib.sha256(both).hexdigest())))


if __name__=="__main__":
    main()
