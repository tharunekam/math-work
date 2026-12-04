#!/usr/bin/env python3
"""Emit single-step proofs and symbolic composition for bounded memory pilots."""
import argparse, hashlib, importlib.util, json, subprocess, sys
from pathlib import Path
BASE = "08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49"
NS = "Packing35.CatalogRupReview"
CORE = "Packing35.CatalogRupCore"
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
    p = argparse.ArgumentParser()
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    base = Path(__file__).resolve().with_name("build_certificate.py")
    assert sha(base) == BASE, "Base generator identity changed"
    subprocess.run([sys.executable, "-I", str(base), "--archive", str(a.archive),
        "--output", str(a.output), "--mode", "probes"], check=True, timeout=90)
    spec = importlib.util.spec_from_file_location("fixed_emitter", base)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    _, hints, original = mod.inputs(a.archive)
    def block(start,count):
        return {"start":start,"dense_start":56519+start,"count":count,
            "hints":sum(map(len,hints[start:start+count])),
            "original_first":original[start],"original_last":original[start+count-1]}
    chunks=[block(start,min(32,19836-start)) for start in range(0,19836,32)]
    assert len(chunks)==620 and sum(c["count"] for c in chunks)==19836
    worst=block(max(range(19836),key=lambda i:len(hints[i])),1)
    heaviest=max(chunks,key=lambda c:c["hints"])
    assert (worst["start"],worst["hints"])==(16595,1186)
    assert (heaviest["start"],heaviest["count"],heaviest["hints"])==(12384,32,9425)
    path=a.output/"GENERATION.json"
    g=json.loads(path.read_text())
    modules=[]
    for name,steps,prefix,compose in (
        ("CatalogPilotAtomicSingle",[worst],"atomic_single_",False),
        ("CatalogPilotAtomicMulti",[block(i,1) for i in range(12384,12416)],"atomic_multi_",True)):
        source="import CatalogDatabase35\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 1000000000\nnamespace "+NS+"\n"
        declarations=[]
        for c in steps:
            decl=prefix+"%05d"%c["start"]
            declarations.append(NS+"."+decl)
            source+=("theorem "+decl+" : "+CORE+".scan "
                "(step catalogDB catalogHints) %d 1 = true := by\n  decide +kernel\n"
                "#print axioms "%c["dense_start"]+decl+"\n")
        if compose:
            term=prefix+"%05d"%steps[-1]["start"]
            for c in reversed(steps[:-1]):
                term="("+CORE+".scan_append (a := %d) (k := 1) (l := %d) %s%05d %s)"%(
                    c["dense_start"],12416-c["start"]-1,prefix,c["start"],term)
            source+=("theorem atomic_multi_composed : "+CORE+".scan "
                "(step catalogDB catalogHints) 68903 32 = true := by\n  exact "+term+"\n"
                "#print axioms atomic_multi_composed\n")
            declarations.append(NS+".atomic_multi_composed")
        source+="end "+NS+"\n"
        output=a.output/(name+".lean")
        output.write_text(source)
        g["files"][output.name]={"bytes":output.stat().st_size,"sha256":sha(output)}
        g["ordered_modules"].append(name);g["required_reports"].extend(declarations)
        modules.append({"module":name,"steps":steps,"chunks":[heaviest if compose else worst],
            "hints":sum(c["hints"] for c in steps),"declarations":declarations,
            "symbolic_composition":compose})
    g.update(mode="bounded_atomic_pilots",chunks=[worst,heaviest],pilot_modules=modules,
        candidate_partition={"chunk_size":32,"chunk_count":620,"positive_additions":19836,
            "hints":1183030,"kernel_checked":False,"all_chunks":chunks},
        distinct_pilot_steps=33,base_generator_sha256=BASE,pilot_generator_sha256=sha(__file__))
    path.write_text(json.dumps(g,indent=2)+"\n")
    print(json.dumps({"mode":g["mode"],"modules":len(g["ordered_modules"]),
        "new_theorems":34,"distinct_steps":33,"kernel_checked":False}))
if __name__=="__main__":main()
