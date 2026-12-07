"""Check a central right support with one to four actual left completions, then reflect each completion."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil

from check_central_resolution import (HERE, bits, configure, decode, dimacs, finish, formula, merged,
                                      original, resolve, segment, sources, wires)

DATA = HERE / "matrix/central-compatibility/fibre-resolution"
MANIFEST = json.loads((DATA / "manifest.json").read_bytes())


def prepare(build, prior, executable, module="CentralFibre"):
    stock, version, restore = configure(build, prior, executable)
    staged = set()

    def copy(name):
        if name in staged or name == "Std" or name in stock.BASE:
            return
        staged.add(name)
        origin = next(p for root in (HERE, HERE.parent/"lean", HERE.parent/"census")
                      if (p := root / (name+".lean")).is_file())
        shutil.copyfile(origin, build / origin.name)
        for dependency in stock.imports(origin):
            copy(dependency)

    copy(module)
    restore(module)
    return stock, version


def check_case(build, stock, identifier, data=DATA):
    record = json.loads((data / (identifier+".json")).read_bytes())
    core, demand, candidates = record["core"], record["demand"], record["completions"]
    assert 0 <= core < 2**45 and demand in (19, 20, 21, 22)
    tags, rows = formula(45, demand, [])
    edges = {}
    for edge in record["edges"]:
        mask, a, d = edge["mask"], edge["a"], edge["d"]
        points = [a+j*d for j in range(4)]
        assert 0 <= a < 45 <= points[-1] < 90 and d > 0
        assert all((core >> (p-45)) & 1 for p in points if p >= 45)
        assert mask == sum(1 << p for p in points if p < 45) and mask not in edges
        edges[mask] = edge
    assert candidates == sorted(set(candidates)) and not (set(candidates) & set(edges))
    for word in candidates:
        assert word < 2**45 and word.bit_count() == demand
        board = word | (core << 45)
        assert not any(board & (board>>d) & (board>>(2*d)) & (board>>(3*d)) for d in range(1,30))
    masks = [*edges, *candidates]
    rows.extend((("excluded", m), [-j-1 for j in range(45) if m >> j & 1]) for m in masks)
    formula_digest = hashlib.sha256(dimacs(tags, rows)).hexdigest()
    assert formula_digest == record["dimacs_sha256"] and len(rows) == record["inputs"]
    raw = (data/(identifier+".varints")).read_bytes()
    assert len(raw) == record["bytes"] and hashlib.sha256(raw).hexdigest() == record["sha256"]
    chains = list(decode(raw))
    assert len(chains) == record["derived"]
    vals = [bits(clause) for _, clause in rows]
    for parents in chains:
        assert parents and all(0 <= p < len(vals) for p in parents)
        value = vals[parents[0]]
        for p in parents[1:]:
            value = resolve(value, vals[p])
        vals.append(value)
    assert vals[-1] == (0,0) and sum(len(c)-1 for c in chains) == record["resolutions"]

    inputs = len(rows)
    used = sorted({p for c in chains for p in c if p < inputs})
    first = len(used)
    remap = {p:i for i,p in enumerate(used)}
    filtered = [rows[p] for p in used]
    active = [origin[1] for origin,_ in filtered if origin[0] == "excluded"]
    kept_edges = [m for m in active if m in edges]
    assert active == kept_edges + candidates
    table = [vals[p] for p in used] + vals[inputs:]
    normalized = [[remap[p] if p<inputs else first+p-inputs for p in c] for c in chains]
    prefix = "Fibre" + identifier.capitalize()
    space = "Erdos142Interval90." + prefix

    def kernel(name):
        stock.kernel(build, name)
        print(json.dumps({"kernel": name, "exit_status": 0}), flush=True)

    def together(names):
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(kernel, names))

    modules = sources(build, prefix, table, 512)
    wire = wires(build, prefix, tags)
    together(modules[:-1]+[wire])
    kernel(modules[-1])
    geometric = [original(build,prefix,45,demand,i,filtered[i:i+32],i//32)
                 for i in range(0,first,32)]
    steps = []
    for i in range(0,len(chains),96):
        seq = normalized[i:i+96]
        module, local = segment(build,prefix,first+i,seq,i//96)
        steps.append(dict(module=module,local=local.removesuffix(".sound"),first=first+i,stop=first+i+len(seq)))
    together([r["module"] for r in geometric+steps])
    inputs_root = merged(build,prefix,45,demand,geometric,0,True)
    proof_root = merged(build,prefix,45,demand,steps,0,False)
    together([inputs_root["module"],proof_root["module"]])
    covered = finish(build,prefix,45,demand,inputs_root,proof_root,active)
    kernel(covered)
    module = prefix+"Physical"
    rows_text = ",\n".join(f"  ⟨{m}, ⟨{edges[m]['a']}, {edges[m]['d']}, by decide, by decide⟩⟩"
                           for m in kept_edges)
    lines = ["import CentralFibre", "import "+covered, "", "namespace "+space,
             "open Erdos142Interval90.CentralResolution Erdos142Interval90.CentralFibre",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
             "def edges : List Edge := [",rows_text+"]",f"def completions : List Nat := {candidates}",
             "private theorem layout : edges.map Edge.support ++ completions = GeometricCoverage.catalogue := by decide +kernel",
             f"theorem alternatives : Alternatives {core} {demand} completions := by",
             "  apply of_cover edges completions (by decide +kernel)", "  intro s safe enough",
             "  rw [layout]", "  exact GeometricCoverage.covered safe enough", "end "+space,""]
    (build/(module+".lean")).write_text("\n".join(lines),encoding="utf-8",newline="\n")
    kernel(module)
    return dict(id=identifier,module=module,namespace=space,core=core,demand=demand,completions=candidates,
                formula_sha256=formula_digest,certificate_sha256=record["sha256"],
                input_rows=first,derived_rows=len(chains),resolutions=record["resolutions"])


def check(build, prior, executable, key):
    stock, version = prepare(build, prior, executable)
    if key is None:
        declarations = [("CentralFibre","Erdos142Interval90.CentralFibre."+n) for n in
                        ("of_cover","reflected_stop","excludes_dense_pair","total_of_twenty_one")]
        audits = stock.audit(build,"CentralFibreAudit",declarations)
        print(json.dumps({"compiler":version,"axioms":audits,"exit_status":0}),flush=True)
        return
    group = next(g for g in MANIFEST["positive"] if g["core"]==key)
    primary = check_case(build,stock,group["certificate"])
    assert primary["core"]==key and primary["demand"]==20 and primary["completions"]==group["completions"]
    cases = [primary]
    stop = "stop_nil"
    for word in reversed(group["completions"]):
        spec = next(row for row in MANIFEST["reverse"] if row["word"]==word)
        mirror = int(f"{word:045b}"[::-1],2)
        assert spec["reflected"] == mirror
        reverse = check_case(build,stock,spec["certificate"])
        assert reverse["core"]==mirror and reverse["demand"]==21 and reverse["completions"]==[]
        stop=f"(stop_cons (reflected_stop (word := {word}) (mirror := {mirror}) (by decide +kernel) {reverse['namespace']}.alternatives) {stop})"
        cases.append(reverse)
    final = "FibrePair"+str(key)
    ns = "Erdos142Interval90."+final
    lines = ["import "+c["module"] for c in cases]+["", "namespace "+ns, "open FourTermInterval",
             "open FourTermInterval.Extrema Erdos142Interval90.CentralFibre Erdos142Interval90.TruthColumns",
             f"private theorem stops : StopList {primary['namespace']}.completions := {stop}",
             "theorem left_bound {s : Nat → Bool} (free : Free s 90)",
             f"    (shared : mask s 45 45 &&& {key} = {key}) (right : 21 ≤ count s 45 45) : count s 0 45 ≤ 19 :=",
             f"  excludes_dense_pair {primary['namespace']}.alternatives stops free shared right",
             "theorem upper {s : Nat → Bool} (free : Free s 90)",
             f"    (shared : mask s 45 45 &&& {key} = {key}) (right : count s 45 45 = 21) : count s 0 90 ≤ 40 :=",
             f"  total_of_twenty_one {primary['namespace']}.alternatives stops free shared right","end "+ns,""]
    (build/(final+".lean")).write_text("\n".join(lines),encoding="utf-8",newline="\n")
    stock.kernel(build,final)
    declarations = [(c["module"],c["namespace"]+".alternatives") for c in cases]
    declarations += [(final,ns+".left_bound"),(final,ns+".upper")]
    report = dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
                  key=key,proofs=cases,axioms=stock.audit(build,final+"Audit",declarations),
                  full_interval_target_verified=False,exit_status=0)
    (build/(final+".json")).write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("build",type=Path)
    p.add_argument("prior",type=Path)
    p.add_argument("executable",type=Path)
    p.add_argument("key",type=int,nargs="?")
    args = p.parse_args()
    check(args.build.resolve(),args.prior.resolve(),args.executable.resolve(),args.key)
