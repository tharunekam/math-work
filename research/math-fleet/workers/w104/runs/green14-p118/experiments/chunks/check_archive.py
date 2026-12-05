"""Check whole original p=118 residuals with small independently verified lane groups."""
from collections import deque
from pathlib import Path
import base64
import hashlib
import json
import lzma
import os
import subprocess
import sys
import time

build = Path(sys.argv[1]).resolve()
original = Path(sys.argv[2]).resolve()
lean = str(Path(sys.argv[3]).resolve())
sys.path.insert(0, str(original))
from packed import N, pack, propagate

def digest(data):
    return hashlib.sha256(data).hexdigest()

def unpack_tree(record):
    hints = lzma.decompress(base64.b64decode(record["hints_xz_base64"]))
    flags = base64.b64decode(record["topology_base64"])
    nodes = [None]
    hint_index = 0
    i = 0
    while i < len(nodes):
        if (flags[i//8] >> (i%8)) & 1:
            p = hints[hint_index]
            if p >= N:
                raise ValueError("board point outside range")
            hint_index += 1
            nodes[i] = [0, p, len(nodes), len(nodes)+1]
            nodes.extend([None,None])
        else:
            nodes[i] = [1]
        i += 1
    if hint_index != len(hints) or (i+7)//8 != len(flags) or int.from_bytes(flags, "little") >> i:
        raise ValueError("unused shape data")
    for node in reversed(nodes):
        if len(node) == 4:
            node[0] = nodes[node[2]][0]+nodes[node[3]][0]
    return nodes

def lean_pins(pins):
    return "["+",".join(f"({p},{str(v).lower()})" for p,v in pins)+"]"

def make_module(case,record):
    item = json.loads((original/f"state-{case}.json").read_bytes())
    pins = [(118,True),(217,True),*((p,False) for p in range(108,118))]
    pins.extend((p,verb=="choose") for _,_,verb,p in item["path"])
    nodes = unpack_tree(record)
    name = f"Archive{case}"
    lines = ["import SplitPins",f"namespace Green14Packed.Sweep.Iteration.{name}",
             "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
             f"def pins : List (Fin 218 × Bool) := {lean_pins(pins)}"]
    parts = []
    def emit(index,additional):
        node = nodes[index]
        w = node[0]
        label = f"subcase{index}"
        target = f"SolvedPins ({lean_pins(additional)} ++ pins)"
        if w > 36:
            _,p,tr,fl = node
            t = emit(tr,[(p,True)]+additional)
            f = emit(fl,[(p,False)]+additional)
            lines.append(f"theorem {label} : {target} := splitPins {p} {t} {f}")
            return label
        full = (1 << w)-1
        red,blue = [0]*N,[0]*N
        for p,v in pins+additional:
            (red if v else blue)[p] |= full
        def tree(i,lo):
            n = nodes[i]
            if len(n)==1:
                return f".leaf {lo}"
            _,p,t,f = n
            mid = lo+nodes[t][0]
            hi = mid+nodes[f][0]
            red[p] |= ((1 << (mid-lo))-1) << lo
            blue[p] |= ((1 << (hi-mid))-1) << mid
            return f".split {p} ({tree(t,lo)}) ({tree(f,mid)})"
        shape = tree(index,0)
        if any(r&b for r,b in zip(red,blue)):
            raise ValueError("opposite marks along the same path")
        r,b = pack(red,w),pack(blue,w)
        survivors,_,_,rounds = propagate(w,r,b)
        if survivors:
            raise ValueError("unrefuted lane")
        parts.append([w,rounds])
        lines.extend([f"private def {label}Tree : CubeCover := {shape}",
                      f"theorem {label} : {target} :=",
                      f"  solveStripe {w} {rounds} _ {label}Tree {hex(r)} {hex(b)} (by decide +kernel) (by decide +kernel)"])
        return label
    emit(0,[])
    lines.extend(["#print axioms subcase0",f"end Green14Packed.Sweep.Iteration.{name}"])
    source=("\n".join(lines)+"\n").encode()
    (build/(name+".lean")).write_bytes(source)
    return name, {"residual":case,"pins":len(pins),"terminal_cubes":nodes[0][0],"groups":len(parts),
                  "largest_group":max(p[0] for p in parts),"maximum_sweeps":max(p[1] for p in parts),
                  "source_sha256":digest(source),"source_bytes":len(source)}

def check(name,info):
    command=[lean,"-j1","-M","3500","-o",name+".olean",name+".lean"]
    start=time.monotonic()
    with (build/(name+".log")).open("w") as log:
        proc=subprocess.run(command,cwd=build,env={**os.environ,"LEAN_PATH":str(build)},
                            stdout=log,stderr=subprocess.STDOUT)
    log=(build/(name+".log")).read_text()
    info.update({"module":name,"exit":proc.returncode,"elapsed_seconds":round(time.monotonic()-start,3),"diagnostic":log})
    (build/(name+".json")).write_text(json.dumps(info,indent=2)+"\n")
    print(json.dumps(info),flush=True)
    if proc.returncode or "sorryAx" in log:
        raise SystemExit(1)

def check_groups(name, info):
    from group_modules import check as modular_check
    started = time.monotonic()
    try:
        report = modular_check(build / (name + ".lean"), build, Path(lean), 1400)
    except (OSError, RuntimeError, ValueError) as error:
        info.update({"module": name, "exit": 1, "diagnostic": str(error)})
        (build / (name + ".json")).write_text(json.dumps(info, indent=2) + "\n")
        return False
    final = report["checked_modules"][-1]
    if "depends on axioms" not in final["output"]:
        raise ValueError("joint root produced no axiom report")
    info.update({"module": name, "exit": 0, "elapsed_seconds": round(time.monotonic() - started, 3),
                 "checked_modules": len(report["checked_modules"]), "diagnostic": final["output"]})
    (build / (name + ".json")).write_text(json.dumps(info, indent=2) + "\n")
    print(json.dumps(info), flush=True)
    return True


version = subprocess.check_output([lean,"--version"],text=True).strip()
if "4.33.1" not in version or "819816b2" not in version:
    raise ValueError("pinned version required")
check("SplitPins",{"version":version})
records=json.loads((original/"compact-traces.json").read_text())["leaves"]
results = []
for case in [int(v) for v in sys.argv[4:]] or [1146,731,498,1152,1047,1051,122,1343]:
    results.append(check_groups(*make_module(case,records[str(case)])))
if not all(results):
    raise SystemExit(1)
