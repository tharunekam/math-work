from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import json

root=Path("w843_recovery/density-fresh/direct-sources")
identities=json.loads((root/"source-identities.json").read_text())["modules"]

def measure(text):
    outside_bytes=0
    kept=[]
    i=0
    depth=0
    in_string=False
    in_name=False
    while i<len(text):
        c=text[i]
        if depth:
            if text.startswith("/-",i):
                depth+=1
                i+=2
            elif text.startswith("-/",i):
                depth-=1
                i+=2
            else:
                if c=="\n":
                    kept.append(c)
                i+=1
            continue
        if in_string:
            kept.append(c)
            outside_bytes+=len(c.encode())
            i+=1
            if c=="\\" and i<len(text):
                kept.append(text[i])
                outside_bytes+=len(text[i].encode())
                i+=1
            elif c=='"':
                in_string=False
            continue
        if in_name:
            kept.append(c)
            outside_bytes+=len(c.encode())
            i+=1
            in_name=c!="»"
            continue
        if text.startswith("/-",i):
            depth=1
            i+=2
        elif text.startswith("--",i):
            end=text.find("\n",i)
            i=len(text) if end<0 else end
        else:
            kept.append(c)
            if not c.isspace():
                outside_bytes+=len(c.encode())
            in_string=c=='"'
            in_name=c=="«"
            i+=1
    assert not depth and not in_string and not in_name
    return len("".join(kept).encode()),outside_bytes

results=[]
for name in ["gap","mass"]:
    closure=json.loads((root/"object-analysis"/("closure-"+name+".json")).read_text())
    selected=defaultdict(set)
    for span in closure["resolved_spans"].values():
        selected[span["module"]].update(range(span["span"][0]-1,span["span"][2]))
    modules=[]
    for module,line_numbers in selected.items():
        entry=identities[module]
        raw=(root/"sources"/entry["path"]).read_bytes()
        assert sha256(raw).hexdigest()==entry["sha256"]
        lines=raw.decode().splitlines(keepends=True)
        text="".join(lines[i] for i in sorted(line_numbers))
        comment_free,tokens=measure(text)
        modules.append({"module":module,"original_line_bytes":len(text.encode()),"comment_free_bytes":comment_free,"nonformatting_bytes":tokens})
    record={
        "root":closure["root"],
        "original_line_bytes":sum(m["original_line_bytes"] for m in modules),
        "comment_free_bytes":sum(m["comment_free_bytes"] for m in modules),
        "nonformatting_bytes":sum(m["nonformatting_bytes"] for m in modules),
        "file_limit":524288,
        "scope":"Lexical measurement of the original selected declaration lines. Strings and quoted identifiers are retained byte-for-byte. Namespace contexts and imports would add source. No shortened Lean file was generated.",
        "modules":modules,
    }
    assert record["original_line_bytes"]==closure["raw_declaration_line_bytes"]
    results.append(record)
(root/"object-analysis"/"layout-measurement.json").write_text(json.dumps(results,indent=2)+"\n")
print(json.dumps([{k:v for k,v in r.items() if k!="modules"} for r in results]))
