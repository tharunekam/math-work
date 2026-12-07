"""Build one durable, independently checked interval for the W102 translated-plane census."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

N=2187
SOURCE="0553b827175f20e9e4bdc7a508a6f27cead6ea6b"
FLAGS="6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
CLASSES="ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
VERIFIER="ca03ae4635c3dea4ebb8c6202f7793cff3b50871ddb41b0275e50739611998c2"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work",type=Path)
    ap.add_argument("extractor",type=Path)
    ap.add_argument("original_verifier",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("totals",nargs="+",type=int)
    a=ap.parse_args();work=a.work.resolve()
    verifier=a.original_verifier.resolve()
    assert hashlib.sha256(verifier.read_bytes()).hexdigest()==VERIFIER
    rows=[]
    for t in a.totals:
        raw=json.loads((work/f"verified-root-{t}.json").read_text())
        assert raw["assumption"]==[41,t]
        if raw.get("open"):
            rows.append({"assumption":[41,t],"open":True,"full_merges":raw["full_merges"],
                         "additional_members":raw["additional_members"]})
            continue
        claims=raw["required_claims"]
        (work/f"claims-{t}.txt").write_text("".join(f"{k} {v}\n" for k,v in claims))
        subprocess.run([str(a.extractor.resolve()),str(t)],check=True,cwd=work)
        indices=list(map(int,(work/f"selected-{t}.txt").read_text().split()))
        assert indices==sorted(set(indices))
        steps=[]
        with (work/f"trace-{t}.bin").open("rb") as stream:
            for idx in indices:
                stream.seek(idx*12)
                steps.append(list(struct.unpack("<6H",stream.read(12))))
        rows.append({"assumption":[41,t],"translated_planes":raw["translated_planes"],
                     "steps":steps,"full_merges":raw["full_merges"],
                     "additional_members":raw["additional_members"]})
    proof={"flags_sha256":FLAGS,"classes_sha256":CLASSES,"rows":[r for r in rows if not r.get("open")]}
    if proof["rows"]:
        temp=work/"interval-positive.json";temp.write_text(json.dumps(proof,separators=(",",":"))+"\n")
        subprocess.run([sys.executable,str(verifier),str(work/"physical-6118.bin"),str(work/"export.groups"),
                        str(work/"native-initial.txt"),str(temp)],check=True)
    data={"flags_sha256":FLAGS,"classes_sha256":CLASSES,"rows":rows,"specimen":323,"axis":41,
          "inputs":a.totals,"pins":[SOURCE,"638190"]}
    a.output.write_text(json.dumps(data,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
