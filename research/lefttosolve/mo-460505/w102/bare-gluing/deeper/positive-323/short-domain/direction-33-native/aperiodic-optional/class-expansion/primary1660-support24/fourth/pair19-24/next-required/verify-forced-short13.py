"""Check two separated pairs of planes using only original inside/outside flags.

Usage: python3 verify-forced-short13.py world-91-forced-short13.json path/to/flags
       fixed-host-quotient.json conditional1575739.bin
Place verify-first-59.py on the Python path or in this directory's parent.
"""
import base64
import hashlib
import json
import runpy
import sys
import zlib
from itertools import combinations
from pathlib import Path

def main():
    local = Path(__file__).resolve().parent
    helper = next(p / "verify-first-59.py" for p in (local, local.parent, local.parent.parent)
                  if (p / "verify-first-59.py").is_file())
    g = runpy.run_path(str(helper))
    add, axis, opposite, canonical = (g[k] for k in ("add", "axis", "opp", "canonical"))
    load = g["load"]
    proof, folder, catalogue, mask = sys.argv[1:]
    obj = load(proof)
    flags = b"".join(zlib.decompress(base64.b64decode(load(Path(folder) /
        f"bare-physical-flags-{i}.json")["flags_zlib_base64"], validate=True))
        for i in (0, 1150, 2300, 3450))
    negative = Path(mask).read_bytes()
    assert hashlib.sha256(flags).hexdigest()=="ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0"
    assert hashlib.sha256(negative).hexdigest()=="fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c"
    assert obj["keys"]==["7:1351","24:2854","19:1331","5:1053"]
    assert obj["forced_signed_value"]==[13,0] and len(obj["stages"])==2
    allowed={canonical(d,t) for key in obj["keys"] for d,t in obj["model_tables"][key]}
    signed = dict(g["bare_table"](load(catalogue)["catalogue"]))
    terms = []
    for k,stage in enumerate(obj["stages"]):
        assert stage["flag_source"]=="bare" and stage["keys"]==obj["keys"]
        for d,t in stage["extra"]:
            assert canonical(d,t) in allowed
            for a in (d,axis(d,t),axis(d,opposite[t])):
                assert signed.setdefault(a,t)==t
        known=set()
        counts={"base":0,"inside":0,"outside":0}
        for row in stage["membership"]:
            f=row["fragment"]
            for op,*q in row["trace"]:
                counts[op]+=1
                if op=="base":
                    j,x,s=q
                    assert f==j and s in (1,2) and flags[f*2187+x]==s
                else:
                    x,y,d,t,z=q
                    s={"inside":1,"outside":2}[op]
                    assert (f,x,1) in known and (f,y,s) in known
                    assert len({x,y,z})==3 and axis(x,y)==d and signed[d]==add(x,add(y,z))==t
                    x=z
                known.add((f,x,s))
            assert all((f,x,s) in known for x,s in row["targets"])
        kind,a,b,h,side,u,shared,*extra=stage["rule"]
        assert len(set(shared))==len(shared)==3
        assert all((a,x,1) in known and (b,add(x,h),1) in known for x in shared)
        if side==0:
            assert (a,u,1) in known and (b,add(u,h),2) in known
        else:
            assert side==1 and (b,u,1) in known and (a,add(u,opposite[h]),2) in known
        # The planes differ and share three points. Their common triple is a line.
        total=add(shared[0],add(shared[1],shared[2]))
        axes={axis(x,y) for x,y in combinations(shared,2)}
        if k==0:
            assert kind=="cross_line" and axes=={13} and total==0
            assert signed.setdefault(13,0)==0
        else:
            assert kind=="cross_negative" and extra==[1228,241] and 1228 in axes and total==241
            i=2187*1228+241
            assert negative[i//8] & (1<<(i%8))
        terms.append(dict(kind=kind,coords=counts))
    print(json.dumps({"world":91,"native_choices":obj["keys"],"forced":[13,0],
                      "impossible":[1228,241],"checks":terms},sort_keys=True))

if __name__=="__main__":
    main()
