"""Bind the exact possible nine-site target IDs to the already-verified root cases."""
import hashlib
import json
from pathlib import Path
import re
import shutil

from check_compiled_sources import compile_files


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def attach(src, merged, output, imports, verified):
    opts=json.loads((src/"retained-nine-target-lists.json").read_text())
    possible=opts["targets_per_root"]
    if any(int(r) not in range(5359,5470) for r in possible):
        raise ValueError("target list refers to a root outside the retained six interval")
    if any(x not in range(5521,5525) for seq in possible.values() for x in seq):
        raise ValueError("target list refers to a model outside the retained nine interval")
    support=merged/"RetainedTerminalTargets.lean"
    shutil.copyfile(src/support.name,support)
    hashes={support.name:sha(support)}
    generated=[support.stem]
    report={}
    for block in verified["order"][:-1]:
        defs=(merged/(block+".lean")).read_text()
        roots=[int(x) for x in re.findall(r"theorem complete(\d+) : Complete ",defs)]
        if not roots: raise ValueError("merged root group contains no exact full certificates")
        module=block+"ExactTargets"; path=merged/(module+".lean")
        lines=["module","public import RetainedTerminalTargets","public import "+block,
               "public section","namespace Erdos132.Coverage."+module,
               "open Catalogue ProjectionFinish ProjectionCovered RetainedTerminalTargets",
               "set_option maxHeartbeats 0","set_option maxRecDepth 32768"]
        for r in roots:
            matches=re.findall(rf"theorem complete{r} : Complete (JoinPages\.P(\d+)\.d{r})",defs)
            if len(matches)!=1: raise ValueError("missing canonical join page for root "+str(r))
            d,page=matches[0]; chosen=possible.get(str(r),[])
            targets="["+ ", ".join(map(str,chosen)) +"]"
            if r in report: raise ValueError("duplicated root in precise binding")
            report[r]=chosen
            lines += [f"theorem words{r} : {d}.words.all (allowed ({targets} : List Id)) = true := by decide",
                      f"theorem classify{r} (t : TriangleJoin.Triple) :",
                      f"    Result ({targets} : List Id) (ambient (codes ({r} : Id)) t) :=",
                      f"  RetainedTerminalTargets.classify {d} ProjectionComplete.R{r}.complete{r}",
                      f"    JoinPages.P{page}.ok{r} {targets} words{r} t"]
            if not chosen:
                lines.extend([f"theorem impossible{r} (t : TriangleJoin.Triple) : Forbidden (ambient (codes ({r} : Id)) t) :=",
                              f"  of_empty (classify{r} t)"])
        lines.append("end Erdos132.Coverage."+module)
        for r in roots:
            prop="classify" if report[r] else "impossible"
            lines.append(f"#print axioms Erdos132.Coverage.{module}.{prop}{r}")
        path.write_text("\n".join(lines)+"\n");hashes[path.name]=sha(path);generated.append(module)
    if sorted(report)!=verified["roots"]:raise ValueError("precise outcomes do not cover the original bound interval")
    compile_files(shutil.which("lean"),merged,imports,output,hashes,generated)
    record={"interval":verified["range"],"source_sha256":hashes,"targets_per_root":report,
            "impossible":sum(not v for v in report.values()),"exact_root_count":len(report)}
    lo,hi=verified["range"]
    (output/f"exact-targets-{lo}-{hi}.json").write_text(json.dumps(record,indent=2)+"\n")
    print(len(report),"unconditional root-specific terminal model lists passed",flush=True)
