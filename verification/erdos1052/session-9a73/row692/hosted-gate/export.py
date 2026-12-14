#!/usr/bin/env python3
"""Export raw UTF-8 evidence as SHA256-bound base64 chunks, without compression."""
import argparse
import base64
import hashlib
import json
from pathlib import Path

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,default=Path("result"))
    args=ap.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    receipt=out/"receipt.json"
    if not receipt.exists():
        receipt.write_text(json.dumps({"success":False,"status":"MISSING_RUNNER_RECEIPT",
            "session_id":"sess-20261214-0600-9a73","original_row_692_proved":False,
            "whole_H3_proved":False,"stock_verdict":None})+"\n")
    files=[p for p in sorted(out.rglob("*")) if p.is_file() and not p.is_symlink()
           and p.name not in ("evidence-index.json","critical-export-index.json")
           and not p.name.endswith(".tmp")]
    inventory=[{"path":str(p.relative_to(out)),"bytes":p.stat().st_size,"sha256":digest(p)}
               for p in files]
    (out/"evidence-index.json").write_text(json.dumps(inventory,indent=2,sort_keys=True)+"\n")
    def critical(p):
        rel=p.relative_to(out)
        if rel.parts[0] in ("native","inputs"):
            return False
        if p.name.endswith((".resources.jsonl",".zip",".tar",".gz",".zst")):
            return False
        if rel.parts[0]=="harness" and p.suffix not in (".json",):
            return False
        if rel.parts[0]=="logs" and p.suffix==".json":
            return False  # commands.json contains every identical full record.
        return True
    selected=[p for p in files if critical(p)]+[out/"evidence-index.json"]
    index=[{"path":str(p.relative_to(out)),"bytes":p.stat().st_size,"sha256":digest(p)}
           for p in selected]
    idx=out/"critical-export-index.json"
    idx.write_text(json.dumps({"format":"raw-base64-utf8-v1","compression":None,
        "chunk_bytes":12000,"files":index},indent=2,sort_keys=True)+"\n")
    for p in [idx,*selected]:
        raw=p.read_bytes()
        parts=[raw[i:i+12000] for i in range(0,len(raw),12000)] or [b""]
        sha=hashlib.sha256(raw).hexdigest()
        for i,part in enumerate(parts):
            print("ROW6929A73_EXPORT "+json.dumps({"path":str(p.relative_to(out)),
                "bytes":len(raw),"sha256":sha,"part":i+1,"parts":len(parts),
                "encoding":"base64","compression":None,
                "base64":base64.b64encode(part).decode()},sort_keys=True),flush=True)
if __name__=="__main__":
    main()
