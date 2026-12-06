"""Replay one frozen left-support refutation in Lean and apply it to its physical right core."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
for folder in ("search", "pages", "segments", "census"):
    sys.path.insert(0, str(HERE.parent / folder))
from annotate_cnf import build as formula, dimacs
from generate import segment, sources
from geometry import wires, original, merged, finish
from native_project import configure
from partition_replay import bits, resolve


def decode(raw):
    offset = 0

    def word():
        nonlocal offset
        result, scale = 0, 1
        while offset < len(raw) and scale < 2**48:
            v = raw[offset]
            offset += 1
            result += (v & 127) * scale
            if v < 128:
                assert scale == 1 or v != 0
                return result
            scale *= 128
        raise ValueError("invalid integer in resolution certificate")

    while offset < len(raw):
        size = word()
        assert 0 < size <= len(raw) - offset
        yield [word() for _ in range(size)]


def prepare(build, prior, executable):
    stock, version, restore = configure(build, prior, executable)
    staged = set()

    def stage(module):
        if module in staged or module == "Std" or module in stock.BASE:
            return
        staged.add(module)
        source = next(path for root in (HERE, HERE.parent/"lean", HERE.parent/"census")
                      if (path := root / (module+".lean")).is_file())
        shutil.copyfile(source, build / source.name)
        for dep in stock.imports(source):
            stage(dep)

    stage("CentralResolution")
    restore("CentralResolution")
    return stock, version


def verify(build, prior, executable, core):
    folder = HERE / "matrix/central-compatibility/resolution"
    data = json.loads((folder / f"{core}.json").read_bytes())
    assert data["core"] == core and 0 <= core < 4096
    parts = []
    for name in data["parts"]:
        assert Path(name).name == name
        payload = (folder / name).read_bytes()
        parts.append(base64.b64decode(payload.strip(), validate=True) if name.endswith(".b64") else payload)
    raw = b"".join(parts)
    assert len(raw) == data["bytes"] and hashlib.sha256(raw).hexdigest() == data["sha256"]
    chains = list(decode(raw))
    tags, rows = formula(45, 20, [])
    chosen = {}
    for edge in data["edges"]:
        m, a, d = edge["mask"], edge["a"], edge["d"]
        pts = [a + t*d for t in range(4)]
        assert 0 <= a < 45 <= pts[-1] < 90 and d > 0
        assert all(core >> (p-45) & 1 for p in pts if p >= 45)
        assert m == sum(1 << p for p in pts if p < 45) and m not in chosen
        chosen[m] = edge
        rows.append((("excluded", m), [-j-1 for j in range(45) if m >> j & 1]))
    inputs = len(rows)
    assert len(tags) == data["variables"] and inputs == data["inputs"]
    assert len(chains) == data["derived"]
    vals = [bits(row) for _, row in rows]
    for chain in chains:
        assert chain and all(0 <= j < len(vals) for j in chain)
        clause = vals[chain[0]]
        for j in chain[1:]:
            clause = resolve(clause, vals[j])
        vals.append(clause)
    assert vals[-1] == (0, 0)
    assert sum(len(c)-1 for c in chains) == data["resolutions"]
    assert max(map(len, chains)) == data["longest_chain"]

    # Original rows unused by every retained resolution are dispensable.
    # Every row kept below receives its own geometric soundness check in Lean.
    used = sorted({p for chain in chains for p in chain if p < inputs})
    remap = {p: i for i, p in enumerate(used)}
    filtered = [rows[i] for i in used]
    first = len(filtered)
    expected = [vals[i] for i in used] + vals[inputs:]
    normalized = [[remap[j] if j < inputs else first+j-inputs for j in chain] for chain in chains]
    masks = [origin[1] for origin, _ in filtered if origin[0] == "excluded"]
    assert masks == sorted(set(masks)) and masks

    stock, version = prepare(build, prior, executable)
    prefix = f"CentralRef{core}"
    def run(module):
        stock.kernel(build, module)
        print(json.dumps({"kernel": module, "exit_status": 0}), flush=True)

    def batch(names):
        with ThreadPoolExecutor(max_workers=2) as workers:
            list(workers.map(run, names))

    vectors = sources(build, prefix, expected, 512)
    wire = wires(build, prefix, tags)
    batch(vectors[:-1] + [wire])
    run(vectors[-1])
    inputs_pages = [original(build, prefix, 45, 20, i, filtered[i:i+32], i//32)
                    for i in range(0, len(filtered), 32)]
    step_pages = []
    for i in range(0, len(normalized), 96):
        seq = normalized[i:i+96]
        name, local = segment(build, prefix, first+i, seq, i//96)
        step_pages.append(dict(module=name, local=local.removesuffix(".sound"),
                               first=first+i, stop=first+i+len(seq)))
    batch([r["module"] for r in inputs_pages + step_pages])
    initial = merged(build, prefix, 45, 20, inputs_pages, 0, True)
    proof = merged(build, prefix, 45, 20, step_pages, 0, False)
    batch([initial["module"], proof["module"]])
    cover = finish(build, prefix, 45, 20, initial, proof, masks)
    run(cover)
    namespace = "Erdos142Interval90." + prefix
    final = prefix + "Physical"
    edge_text = ",\n".join(f"  ⟨{m}, ⟨{chosen[m]['a']}, {chosen[m]['d']}, by decide, by decide⟩⟩"
                          for m in masks)
    lines = ["import CentralResolution", "import "+cover, "", "namespace "+namespace,
             "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CentralResolution",
             "open Erdos142Interval90.TruthColumns",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
             "def edges : List Edge := [", edge_text + "]",
             "private theorem same : edges.map Edge.support = GeometricCoverage.catalogue := by decide +kernel",
             "theorem excluded {s : Nat → Bool} (free : Free s 90)",
             f"    (shared : mask s 45 45 &&& {core} = {core}) : count s 0 45 ≤ 19 := by",
             f"  apply bound (core := {core}) edges (by decide +kernel) _ free shared",
             "  intro t safe enough", "  rw [same]",
             "  exact GeometricCoverage.covered safe enough",
             "#print axioms excluded", "end "+namespace, ""]
    (build / (final+".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")
    run(final)
    checked = stock.audit(build, final+"Audit",
                          [(final, namespace+".excluded"), (cover, namespace+".GeometricCoverage.covered"),
                           ("CentralResolution", "Erdos142Interval90.CentralResolution.bound")])
    receipt = {"source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
               "compiler": version, "core": core, "cnf_sha256": hashlib.sha256(dimacs(tags, rows)).hexdigest(),
               "input_rows": inputs, "used_input_rows": first, "used_edges": len(masks),
               "derived_rows": len(chains), "resolutions": data["resolutions"],
               "certificate_sha256": data["sha256"], "axioms": checked, "exit_status": 0,
               "target": namespace+".excluded", "full_upper40_kernel_verified": False}
    (build / (final+".json")).write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("build", type=Path)
    p.add_argument("prior", type=Path)
    p.add_argument("executable", type=Path)
    p.add_argument("core", type=int, nargs="?")
    args = p.parse_args()
    build, prior, exe = args.build.resolve(), args.prior.resolve(), args.executable.resolve()
    if args.core is None:
        stock, version = prepare(build, prior, exe)
        ax = stock.audit(build, "CentralResolutionAudit", [("CentralResolution",
                         "Erdos142Interval90.CentralResolution." + decl) for decl in ("Edge.missing", "bound")])
        print(json.dumps({"compiler": version, "axioms": ax, "exit_status": 0}), flush=True)
    else:
        verify(build, prior, exe, args.core)
