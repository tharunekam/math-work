"""Prioritize the least expensive unchecked ordinary retained roots on a memory-limited local runner."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

from bind_archived_numeric import bind
from check_compiled_sources import compile_files
from emit_projection_aggregate import layout


def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path); p.add_argument("--skip",nargs="*",type=int,default=[5375,5377,5396])
    opt=p.parse_args();work=opt.work.resolve();source=Path(__file__).resolve().parent
    areas={n:work/n for n in ["support","stream-unspecialized","stream-sources","stream-objects","stream-bound"]}
    for a in areas.values():a.mkdir(exist_ok=True,parents=True)
    support,raw,generated,out,final=[areas[n] for n in ["support","stream-unspecialized","stream-sources","stream-objects","stream-bound"]]
    subprocess.run([sys.executable,str(source/"emit_bulk_projected.py"),str(support/"root-projected-sets.tsv.xz"),str(raw),
                    "--first","5359","--last","5469"],check=True)
    index=json.loads((work/"retained-complexity.json").read_text())
    pages={r:j for j,(roots,_) in enumerate(layout(source,12)[0]) for r in roots}
    def check(folder,names):
        actual={n+".lean":hashlib.sha256((folder/(n+".lean")).read_bytes()).hexdigest() for n in names}
        compile_files(shutil.which("lean"),folder,[support],out,actual,names)
        return actual
    for groups,rows,r in index:
        if r in opt.skip or (out/f"root-{r}.json").is_file():
            continue
        subprocess.run([sys.executable,str(source/"conditional_root.py"),str(r),str(raw),str(generated),"--shared-pages"],check=True)
        first=(generated/f"ProjectionR{r}.order").read_text().splitlines()
        first_sha=check(generated,first)
        light=generated/f"ProjectionLight{r}.lean"
        second=bind(r,light.read_text(),pages[r],final)
        second_sha=check(final,second)
        info={"root":r,"arithmetic_rows":rows,"geometric_references":groups,"join_page":pages[r],
              "numeric_sha256":first_sha,"binding_sha256":second_sha,"numerical_order":first,"binding_order":second,
              "remaining_premises":0,"theorem":f"Erdos132.Coverage.ProjectionComplete.R{r}.classify_root"}
        (out/f"root-{r}.json").write_text(json.dumps(info,indent=2)+"\n")
        print("VERIFIED UNCONDITIONAL RETAINED ROOT",r,rows,groups,flush=True)


if __name__=="__main__":
    run()
