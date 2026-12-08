"""Recheck the exact six-colour spectrum table by splitting its literal word evaluations."""
import argparse
import hashlib
import json
from pathlib import Path
import re

PIN="62de72515a5fee71d15c97d18b82cf06be9b14d4"
def emit(source,out):
    raw=source.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==PIN
    text=raw.decode()
    base=text.split("set_option maxRecDepth")[0]+"end Erdos132.SixColourFacets\n"
    out.mkdir(exist_ok=True,parents=True)
    (out/"SixColourWordLiterals.lean").write_text(base)
    pieces=[]
    for n in (11,12,13,14):
        block=re.search(rf"def words{n} : List String := \[(.*?)\]",text,re.S)[1]
        words=re.findall(r'"([0-5]+)"',block)
        for i,w in enumerate(words):
            assert len(w)==n*(n-1)//2
            hist=[w.count(str(c)) for c in range(6)]
            rare=sum(0<h<=n for h in hist)
            assert rare>=2
            name=f"SixColourWord{n}At{i:02}"
            prefix="Erdos132.SixColourFacets"
            theorem=f"rare_{n}_{i}"
            data=["import SixColourWordLiterals","",f"namespace {prefix}",
                "set_option maxHeartbeats 0","set_option maxRecDepth 20000",
                f'theorem {theorem} : rareCount {n} "{w}" = {rare} := rfl',
                "end "+prefix,"#print axioms "+prefix+"."+theorem,""]
            (out/(name+".lean")).write_text("\n".join(data))
            pieces.append({"n":n,"index":i,"word":w,"rare":rare,"name":name,"theorem":theorem})
    return pieces
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("source",type=Path);ap.add_argument("out",type=Path);args=ap.parse_args()
    print(json.dumps(emit(args.source,args.out),indent=2))
