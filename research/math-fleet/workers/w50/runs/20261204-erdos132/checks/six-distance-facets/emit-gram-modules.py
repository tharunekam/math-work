"""Split one reflected row after every minor and suffix sum into reusable Lean modules."""
from argparse import ArgumentParser
from hashlib import file_digest, sha256
from itertools import islice
from pathlib import Path
import gzip
import json
import runpy

here = Path(__file__).resolve().parent
generator = runpy.run_path(str(here/"emit-gram-steps.py"))

def split(record, level, row, directory):
    name, source = generator["make"](record, level, row)
    lines = source.splitlines()
    namespace = "Erdos132.SixColourFacets." + name
    directory.mkdir(exist_ok=True,parents=True)
    emitted = []
    def module(suffix, imports, declarations, audits=()):
        mod=name+suffix
        contents=["import "+imp for imp in imports]+["","namespace "+namespace,
                  "open Erdos132.ReflectedSparse Erdos132.ReflectedPattern",
                  "set_option maxHeartbeats 0","set_option maxRecDepth 150000",""]
        contents+=declarations+["","end "+namespace]+["#print axioms "+namespace+"."+short for short in audits]+[""]
        data="\n".join(contents).encode()
        (directory/(mod+".lean")).write_bytes(data)
        emitted.append({"name":mod,"sha256":sha256(data).hexdigest()})
        return mod
    shared=[s.removeprefix("private ") for s in lines if s.startswith(("private abbrev","private def","def cert"))]
    nil=next(s for s in lines if s.startswith("private theorem value_") and " := rfl" in s)
    base=module("Base",["ReflectedGramCore"],shared+[nil.removeprefix("private ")])
    minor_names={}
    for s in lines:
        if s.startswith("private theorem minor_"):
            index=int(s.split("minor_")[1].split(" ")[0])
            minor_names[index]=module("Minor"+str(index),[base],[s.removeprefix("private ")])
    prior=base
    for index in reversed(range(len(minor_names))):
        first=next(i for i,s in enumerate(lines) if s.startswith(f"private theorem value_{index} :"))
        proof=[lines[first].removeprefix("private "),*lines[first+1:first+3]]
        imports=list(dict.fromkeys([prior,minor_names[index]]))
        prior=module("Suffix"+str(index),imports,proof)
    first=next(i for i,s in enumerate(lines) if s.startswith("theorem all_checked"))
    module("Complete",[prior],lines[first:first+3],["all_checked"])
    return emitted

if __name__=="__main__":
    parser=ArgumentParser();parser.add_argument("source",type=Path);parser.add_argument("row",type=int);parser.add_argument("out",type=Path)
    args=parser.parse_args()
    with args.source.open("rb") as f:assert file_digest(f,"sha256").hexdigest()==generator["common"]["PINS"][args.source.name]
    op=gzip.open if args.source.suffix==".gz" else open
    with op(args.source,"rt") as f:record=json.loads(next(islice(f,args.row,None)))
    print(json.dumps(split(record,int(args.source.name[5]),args.row,args.out),indent=2))
