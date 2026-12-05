"""Recover original arithmetic imports required by a traditional Lean import.

The numerical producer exported each public facade and all its ordinary source files.
Traverse the literal import headers, recompiling only missing modules from that exact
source manifest. Existing sealed objects are reused. The returned archive includes all
three Lean 4.33.1 object facets and the receipt for every newly checked module.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

from check_compiled_sources import compile_files


IMPORT = re.compile(r"^(?:public )?import ([A-Z][A-Za-z0-9]*)$", re.M)


def required(first, last, numeric, support):
    receipt=json.loads((numeric/"sources.json").read_text())
    if not receipt["first"]<=first<=last<=receipt["last"]:
        raise ValueError("requested roots outside numerical source manifest")
    digests=receipt["source_sha256"]
    order=[]
    visiting=set()
    seen=set()
    def inspect(module):
        if module in seen:
            return
        if module in visiting:
            raise ValueError("cyclic source imports: "+module)
        path=numeric/(module+".lean")
        if path.name not in digests:
            if module!="Init" and not (support/(module+".olean")).is_file():
                raise ValueError("missing external verified import: "+module)
            seen.add(module)
            return
        data=path.read_bytes()
        if hashlib.sha256(data).hexdigest()!=digests[path.name]:
            raise ValueError("source hash mismatch: "+path.name)
        visiting.add(module)
        for dep in IMPORT.findall(data.decode()):
            inspect(dep)
        visiting.remove(module)
        sealed=all((numeric/(module+s)).is_file() for s in (".olean",".olean.private",".olean.server"))
        if not sealed:
            order.append(module)
        seen.add(module)
    for r in range(first,last+1):
        inspect("ProjectionNumeric"+str(r))
    return digests,order


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("first",type=int)
    ap.add_argument("last",type=int)
    for n in ["numeric","support","output"]:
        ap.add_argument(n,type=Path)
    ap.add_argument("--compiler",default=shutil.which("lean"))
    a=ap.parse_args()
    hashes, order=required(a.first,a.last,a.numeric,a.support)
    a.output.mkdir(exist_ok=True,parents=True)
    compile_files(a.compiler,a.numeric,[a.numeric,a.support],a.output,hashes,order)
    entries={}
    for name in order:
        for suffix in [".olean",".olean.private",".olean.server",".checked.json",".log"]:
            file=a.output/(name+suffix)
            entries[file.name]=hashlib.sha256(file.read_bytes()).hexdigest()
    (a.output/f"private-{a.first}-{a.last}-closure.json").write_text(json.dumps({
        "first":a.first,"last":a.last,"modules":order,"initial_source_manifest":
        hashlib.sha256((a.numeric/"sources.json").read_bytes()).hexdigest(),"sha256":entries},indent=2)+"\n")
    print(len(order),"previously private arithmetic imports kernel-verified",flush=True)


if __name__=="__main__":
    main()
