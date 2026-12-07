"""Replay finite prefix and fixed-prime calculations, then verify every generated Lean module."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--source-commit",required=True)
    ap.add_argument("--jobs",default=2,type=int)
    ap.add_argument("--lean",default="lean")
    args=ap.parse_args()
    root,out=args.source.resolve(),args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    graph=root/"consecutive-shifts"
    prefix=graph/"prefix-maximum"
    candidates=[root/"hard-rectangle-proth"/"lean"/"RectangleArithmetic.lean",
                root/"hard-rectangle-proth"/"height-quartets"/"QuartetCore.lean",
                graph/"ShiftDigits.lean",graph/"ExplicitWindows.lean"]
    extras=["PrefixShell","PrefixFibonacci","PrefixLower","MoreWindows","SixPrimeWindows","PrefixConditional"]
    candidates.extend(prefix/(m+".lean") for m in extras)
    for p in candidates:
        shutil.copyfile(p,out/p.name)
    subprocess.run([sys.executable,str(prefix/"generate_prefix.py"),str(out)],check=True)
    env={**os.environ,"LEAN_PATH":str(out),"MALLOC_ARENA_MAX":"1"}
    version=subprocess.check_output([args.lean,"--version"],text=True,env=env).strip()
    if "4.33.1" not in version or "819816b2e0a3" not in version:raise RuntimeError(version)
    print(version,flush=True)
    def check(m):
        cmd=[args.lean,"-j1","--root=.","-DautoImplicit=false","-o",m+".olean",m+".lean"]
        logfile=out/(m+".log")
        with logfile.open("w") as log:
            result=subprocess.run(cmd,cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT)
        output=logfile.read_text()
        obj=out/(m+".olean")
        if result.returncode or not obj.is_file() or not obj.stat().st_size or any(
          x in output for x in ("error:","warning:","sorryAx","Lean.ofReduceBool")):
            raise RuntimeError(f"{m}: exit {result.returncode}\n{output}")
        rec={"module":m,"source_sha256":digest(out/(m+".lean")),"olean_sha256":digest(obj),
             "command":cmd,"stdout":output,"exit":result.returncode}
        (out/(m+".receipt.json")).write_text(json.dumps(rec,indent=2)+"\n")
        print("checked "+m,flush=True)
        return rec
    recs=[check(m) for m in ["RectangleArithmetic","QuartetCore","ShiftDigits","ExplicitWindows",
                            "PrefixShell","PrefixFibonacci","PrefixLower","MoreWindows","SixPrimeWindows","PrefixData","PrefixConditional"]]
    order=(out/"build.txt").read_text().splitlines()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        recs.extend(pool.map(check,[m for m in order if m.startswith("PrefixRow")]))
    recs.extend(check(m) for m in order if m.startswith("PrefixJoin") or m=="PrefixAllRows")
    (out/"PrefixChecked.lean").write_text("""module
prelude
public import PrefixConditional
public import PrefixAllRows
@[expose] public section
namespace SunA154258.ConsecutiveShifts.PrefixRectangle
theorem checked_prefix_fits {i k H : Nat} (bound : H ≤ 190) (hi : i+k < 394)
    (hw : entry (i+k) < entry i + H) : entry k < 2+H :=
  prefix_fits all_rows bound hi hw
#print axioms checked_prefix_fits
end SunA154258.ConsecutiveShifts.PrefixRectangle
""")
    recs.append(check("PrefixChecked"))
    (out/"all-receipts.json").write_text(json.dumps({"source_commit":args.source_commit,"version":version,
        "modules":recs,"exit":0},indent=2)+"\n")
    print("checker_exit=0",flush=True)


if __name__=="__main__":
    run()
