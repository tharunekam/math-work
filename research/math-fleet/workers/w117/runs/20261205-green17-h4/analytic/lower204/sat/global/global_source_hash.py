"""Bind the full generated physical source stream by canonical filename and raw SHA256."""
import argparse, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("pages",type=Path)
p.add_argument("catalogue",type=Path)
p.add_argument("output",type=Path)
args=p.parse_args()
results={}
for label,root,globs in [("numerical",args.pages,["GNumeric*.lean"]),("semantic",args.pages,["GLink*.lean"]),("original",args.pages,["GInitial*.lean"]),("shared",args.catalogue,["GlobalVars.lean","GMask*.lean"])]:
    files=sorted(set(f for pattern in globs for f in root.glob(pattern)))
    total=0;stream=hashlib.sha256()
    for f in files:
        data=f.read_bytes();total+=len(data);stream.update(f.name.encode()+b"\0"+hashlib.sha256(data).digest())
    results[label]={"files":len(files),"bytes":total,"name_nul_raw_sha256_stream_sha256":stream.hexdigest()}
assert [results[k]["files"] for k in ["numerical","semantic","original","shared"]]==[2011,2011,404,208]
pages=json.loads((args.pages/"global-pages-0-2011.json").read_text())["pages"]
assert len(pages)==2011 and pages[-1]["last"]==211485 and "theorem no_sparse_model" in (args.pages/"GLink2010.lean").read_text()
summary={"groups":results,"deductions":sum(p["steps"] for p in pages),"hints":sum(p["hints"] for p in pages),"original_rows":12664,"variables":1231,"terminal_id":211485,"source_generation_only":True}
assert (summary["deductions"],summary["hints"])==(128696,6224381)
args.output.write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n");print(json.dumps(summary))
