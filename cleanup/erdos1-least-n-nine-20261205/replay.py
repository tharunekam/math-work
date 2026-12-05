"""Replay the canonical proofs of the nine-element distinct subset sums result.

Run inside the pinned formal-conjectures checkout. The checkout supplies Mathlib.
The two arguments are the upstream OMA checkout and the immutable source manifest.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = "Erdos1.erdos_1.variants.least_N_9"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OUTPUT = Path(".lake/build/lib/lean")


def reduction_namespace(identifier):
    return "R_" + re.sub(r"[^a-zA-Z0-9]", "_", identifier)


def build(name):
    source = Path(*name.split(".")).with_suffix(".lean")
    output = OUTPUT / source.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    command = ["lake", "env", "lean", "-o", str(output), str(source)]
    completed = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = completed.stdout.decode(errors="replace")
    log_path = Path("receipts") / (name + ".log")
    log_path.write_text("$ " + " ".join(command) + "\n" + log + "\nexit " + str(completed.returncode) + "\n")
    print(f"{name}: exit {completed.returncode}", flush=True)
    if completed.returncode:
        print(log[-4000:], file=sys.stderr)
        raise RuntimeError(f"Lean failed on {name}")
    return log


def verified_axioms(log, theorem):
    pattern = re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]"
    match = re.search(pattern, log)
    if not match:
        raise ValueError("no axiom report for " + theorem)
    axioms = {s.strip() for s in match[1].split(",") if s.strip()}
    if not axioms <= ALLOWED_AXIOMS:
        raise ValueError("unexpected axiom: " + repr(axioms))
    return sorted(axioms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--generate-only", action="store_true")
    options = parser.parse_args()
    manifest = json.loads(options.manifest.read_text())
    assert manifest["root"] == ROOT
    reductions = {}
    leaves = {}
    for row in manifest["files"]:
        path = Path(row["path"])
        data = (options.canonical / path).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != row["git_blob"] or len(data) != row["bytes"]:
            raise ValueError("canonical source mismatch for " + str(path))
        source = data.decode()
        identifier = path.stem
        if path.parent.name == "reductions":
            target = identifier.rsplit(".R", 1)[0]
            if target in reductions:
                raise ValueError("two reductions for " + target)
            module = reduction_namespace(identifier)
            reducers = re.search(r"^theorem main\s*:\s*(.*?)\s*:=\s*by", source, re.M | re.S)
            if not reducers:
                raise ValueError("missing reduction theorem in " + identifier)
            premise_names = [p.strip() for p in reducers[1].split("→")[:-1]]
            if any(not re.fullmatch(r"H[1-9]\d*", p) for p in premise_names):
                raise ValueError("unexpected reduction premise list in " + identifier)
            reductions[target] = (identifier, module, premise_names)
            dest = Path("OMAReductions", module + ".lean")
        elif path.parent.name == "proofs":
            scope = "Leaf" + str(len(leaves))
            leaves[identifier] = scope
            imports = list(re.finditer(r"^import [^\n]+\n", source, re.M))
            if not imports or "_root_" in source:
                raise ValueError("unexpected leaf structure in " + identifier)
            cut = imports[-1].end()
            source = source[:cut] + "\nnamespace " + scope + "\n" + source[cut:] + "\nend " + scope + "\n"
            dest = Path("N9Leaves", scope + ".lean")
        else:
            raise ValueError("unexpected source " + str(path))
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(source)

    visited = set()
    def term(target, use_modules):
        if target in visited:
            raise ValueError("repeated obligation " + target)
        visited.add(target)
        if target in leaves:
            return leaves[target] + ".OMA.solution" if use_modules else "h" + leaves[target][4:]
        identifier, module, premises = reductions[target]
        children = [term(identifier + "." + h, use_modules) for h in premises]
        return "(OMA." + module + ".main " + " ".join(children) + ")"

    imports = ["import OMAReductions." + m for _, m, _ in reductions.values()]
    signature = "type_of% @_root_.Erdos1.erdos_1.variants.least_N_9"
    binders = []
    for name, scope in leaves.items():
        parent, hyp = name.rsplit(".", 1)
        binders.append(f"    (h{scope[4:]} : OMA.{reduction_namespace(parent)}.{hyp})")
    conditional = "N9Assembly.fromCheckedLeaves"
    root = "N9Assembly.leastNine"
    Path("Assembly.lean").write_text("\n".join(imports + ["", f"theorem {conditional}"] + binders +
        ["    : " + signature + " :=", "  " + term(ROOT, False), "#print axioms " + conditional, ""]))
    if visited != set(leaves) | set(reductions):
        raise ValueError("unused source in the canonical manifest")
    visited.clear()
    Path("LeastNine.lean").write_text("\n".join(["import Assembly"] +
        ["import N9Leaves." + scope for scope in leaves.values()] +
        ["", "theorem " + root + " : " + signature + " :=", "  " + term(ROOT, True),
         "#print axioms " + root, ""]))
    if options.generate_only:
        print(f"Generated {len(leaves)} proof modules, {len(reductions)} reductions, and the exact root.")
        return
    Path("receipts").mkdir(exist_ok=True)
    for target in sorted(reductions, key=lambda k: k.count(".")):
        build("OMAReductions." + reductions[target][1])
    verified_axioms(build("Assembly"), conditional)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(build, ("N9Leaves." + s for s in leaves.values())))
    axioms = verified_axioms(build("LeastNine"), root)
    Path("receipts/result.json").write_text(json.dumps({
        "theorem": root, "canonical_commit": manifest["canonical_commit"],
        "worker_commit": subprocess.check_output(["git","-C",str(options.manifest.resolve().parent),"rev-parse","HEAD"],text=True).strip(),
        "formal_conjectures": subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),
        "lean": subprocess.check_output(["lake","env","lean","--version"],text=True).strip(),
        "axioms": axioms, "leaves": len(leaves), "reductions": len(reductions), "exit": 0
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
