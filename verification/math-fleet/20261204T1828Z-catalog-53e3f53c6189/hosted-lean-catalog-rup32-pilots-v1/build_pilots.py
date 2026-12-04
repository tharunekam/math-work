#!/usr/bin/env python3
"""Emit only two bounded 32-step normalization pilots from the pinned trace."""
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
    chunks = []
    for start in range(0, 19836, 32):
        count = min(32, 19836-start)
        chunks.append({"start":start, "dense_start":56519+start, "count":count,
            "hints":sum(map(len,hints[start:start+count])),
            "original_first":original[start], "original_last":original[start+count-1]})
    assert len(chunks) == 620 and sum(c["count"] for c in chunks) == 19836
    selected = sorted(chunks, key=lambda c:(-c["hints"],c["start"]))[:8]
    path = a.output/"GENERATION.json"
    g = json.loads(path.read_text())
    probes = []
    for name, rows, prefix in (("CatalogPilot32Single",selected[:1],"pilot32_single"),
                              ("CatalogPilot32Multi",selected,"pilot32_multi")):
        source = "import CatalogDatabase35\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 1000000000\nnamespace "+NS+"\n"
        declarations = []
        for i, c in enumerate(rows):
            declaration = prefix+"_%03d"%i
            declarations.append(NS+"."+declaration)
            source += ("theorem "+declaration+" : "+CORE+".scan "
                "(step catalogDB catalogHints) %d %d = true := by\n  decide +kernel\n"
                "#print axioms "%(c["dense_start"],c["count"])+declaration+"\n")
        source += "end "+NS+"\n"
        output = a.output/(name+".lean")
        output.write_text(source)
        g["files"][output.name] = {"bytes":output.stat().st_size,"sha256":sha(output)}
        g["ordered_modules"].append(name)
        g["required_reports"].extend(declarations)
        probes.append({"module":name,"chunks":rows,"hints":sum(c["hints"] for c in rows),
                       "declarations":declarations})
    g.update(mode="bounded_32_pilots",chunks=selected,pilot_modules=probes,
        candidate_partition={"chunk_size":32,"chunk_count":620,"positive_additions":19836,
            "hints":1183030,"kernel_checked":False,"all_chunks":chunks},
        distinct_pilot_steps=sum(c["count"] for c in selected),
        base_generator_sha256=BASE,pilot_generator_sha256=sha(__file__))
    path.write_text(json.dumps(g,indent=2)+"\n")
    print(json.dumps({"mode":g["mode"],"pilots":probes,"kernel_checked":False}))
if __name__ == "__main__": main()
