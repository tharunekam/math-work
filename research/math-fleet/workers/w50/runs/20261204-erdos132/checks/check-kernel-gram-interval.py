"""Check a contiguous, source-hashed interval of published six-colour certificates."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

SOURCES = {6:"64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab",
           7:"c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3"}


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("bank",type=Path)
    p.add_argument("sites",type=int,choices=(6,7))
    p.add_argument("first",type=int)
    p.add_argument("count",type=int)
    a=p.parse_args()
    if a.first<0 or a.count<1 or digest(a.bank)!=SOURCES[a.sites]:
        raise ValueError("Invalid interval or original compressed-bank hash")
    base=Path(os.environ["GITHUB_WORKSPACE"])
    src=Path(__file__).resolve().parent
    run=src.parent
    build=base/"kernel";build.mkdir(exist_ok=True)
    results=base/"results";results.mkdir(exist_ok=True)
    generated=results/"sources";generated.mkdir(exist_ok=True)
    subprocess.run([sys.executable,str(src/"emit_integer_hitting_cases.py"),str(a.bank.resolve()),
                    str(generated),str(a.sites),"6","--first",str(a.first),"--count",str(a.count),
                    "--chunk-size","16"],check=True)
    manifest=json.loads((generated/"manifest.json").read_text(encoding="utf-8"))
    cursor=a.first
    for entry in manifest:
        if entry["first"]!=cursor or digest(generated/(entry["module"]+".lean"))!=entry["source_sha256"]:
            raise ValueError("Generated interval has overlapping records or a source mismatch")
        cursor+=entry["count"]
    if cursor!=a.first+a.count:
        raise ValueError("Incomplete generated interval")
    lean=shutil.which("lean")
    env=os.environ.copy();env["LEAN_PATH"]=str(build)
    receipt={"revision":os.environ["GITHUB_SHA"],"input_sha256":SOURCES[a.sites],
             "release":"alonamit1729/planar-distance-sets:g7-certificates-v1",
             "source_commit":"2291ca086a40cbe91af37edcaaa608d5d0b4cab1",
             "lean":subprocess.check_output([lean,"--version"],text=True).strip(),
             "sites":a.sites,"colours":6,"first":a.first,"count":a.count,"modules":{}}
    cores=[run/"finite"/(name+".lean") for name in
           ["ReflectedSparseCore","ReflectedGramCore","IntegerHittingCore","IntegerGramCore","IntegerCasesCore"]]
    modules=cores+[generated/(entry["module"]+".lean") for entry in manifest]
    for path in modules:
        module=path.stem
        local=build/path.name
        shutil.copyfile(path,local)
        command=[lean,"-j1","-o",module+".olean",path.name]
        print("::group::"+module,flush=True)
        print("+ "+" ".join(command),flush=True)
        pr=subprocess.run(command,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        raw=pr.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
        print(raw,flush=True)
        log=results/(module+".log");log.write_text(raw,encoding="utf-8")
        audit=subprocess.run([sys.executable,str(src/"audit_lean_log.py"),str(local),str(log)])
        printed=path in cores or all(re.search(r"'[^']+\."+decl+r"' (?:does not depend on any axioms|depends on axioms:)",raw)
                                    for decl in ("bank","size","words"))
        ok=not pr.returncode and not audit.returncode and bool(printed)
        receipt["modules"][module]={"source_sha256":digest(path),"command":command,
            "exit_status":pr.returncode,"audit_status":audit.returncode,"printed_all_obligations":bool(printed)}
        if ok:
            receipt["modules"][module]["olean_sha256"]=digest(build/(module+".olean"))
        receipt["status"]="IN_PROGRESS" if ok else "FAIL"
        (results/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
        print("::endgroup::",flush=True)
        if not ok:
            sys.exit(1)
    receipt["status"]="PASS"
    (results/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
