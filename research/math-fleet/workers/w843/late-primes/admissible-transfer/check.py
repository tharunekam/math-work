"""Compile the canonical sieve transfer and selected finite specializations with the pinned environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_module(name, source, objects, report, env, expected=()):
    path = source / (name + ".lean")
    artifact = objects / (name + ".olean")
    contents = path.read_text()
    if re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|implemented_by)\b", contents):
        raise ValueError("disallowed declaration in " + name)
    command = ["lean", "-j1", "-DwarningAsError=true", "--root="+str(source),
               "-o", str(artifact), str(path)]
    result = subprocess.run(command, env=env, text=True, capture_output=True)
    receipt = {"source_sha256": digest(path), "command": command, "exit": result.returncode,
               "stdout": result.stdout, "stderr": result.stderr, "axioms": {}}
    target = report / (name + ".json")
    target.write_text(json.dumps(receipt, indent=2)+"\n")
    print(name, result.returncode, result.stdout, result.stderr, flush=True)
    if result.returncode or result.stderr or "sorryAx" in result.stdout:
        raise ValueError("kernel rejected " + name)
    for theorem in expected:
        pattern = "^'"+re.escape(theorem)+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$"
        matches = re.findall(pattern, result.stdout, re.M)
        if len(matches) != 1:
            raise ValueError("missing kernel declaration receipt: "+theorem)
        axioms = sorted(x.strip() for x in matches[0].split(",") if x.strip())
        if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("unexpected axioms: " + str(axioms))
        receipt["axioms"][theorem] = axioms
    receipt["olean_sha256"] = digest(artifact)
    target.write_text(json.dumps(receipt, indent=2)+"\n")


def compile_sliced_parts(gap, late, source, objects, report, env):
    sliced = late / "admissible-components" / "sliced"
    rebuilt = report / "regenerated-parts"
    if not rebuilt.exists():
        subprocess.run(["node", str(sliced / "generate.mjs"),
                        str(late / "admissible-components" / "kernel"), str(rebuilt)], check=True)
    manifest = (rebuilt / "manifest.json").read_bytes()
    if manifest != (sliced / "generated" / "manifest.json").read_bytes():
        raise ValueError("the sliced partition differs from the checked repository manifest")
    case = next(row for row in json.loads(manifest)["cases"] if row["gap"] == gap)
    directory = "case" + str(gap)
    for item in case["files"]:
        name = item["name"]
        generated = rebuilt / directory / name
        raw = generated.read_bytes()
        pinned = (sliced / "generated" / directory / name).read_bytes()
        if raw != pinned or len(raw) != item["bytes"] or hashlib.sha256(raw).hexdigest() != item["sha256"]:
            raise ValueError("bounded certificate differs: " + name)
        shutil.copyfile(generated, source / name)
    compile_module("Case" + str(gap) + "Data", source, objects, report, env)
    for part in case["parts"]:
        compile_module(part["module"], source, objects, report, env, part["declarations"])


def main():
    late, report = (Path(arg).resolve() for arg in sys.argv[1:3])
    gaps = [int(arg) for arg in sys.argv[3:]]
    if not gaps or len(set(gaps)) != len(gaps) or any(k not in range(1,11) for k in gaps):
        raise ValueError("specify distinct gaps from 1 through 10")
    source, objects = report/"sources", report/"objects"
    for target in [report, source, objects]:
        target.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(objects), env.get("LEAN_PATH", "")])
    dependencies = ["TailMatching", "ProgressionTail", "LocalGap", "FourTimesPrime",
                    "WheelComponent", "PacketTransfer", "Component", "AdmissibleTransfer"]
    kernel = late / "admissible-components" / "kernel"
    for name in dependencies:
        original = kernel/(name+".lean") if name=="Component" else late/(name+".lean")
        shutil.copyfile(original, source/(name+".lean"))
        expected = ["Fleet687.Progression."+n for n in
                    ["survivor_row_walk","sieve_row_admissible","next_prime_bound_of_admissible"]] if name=="AdmissibleTransfer" else []
        compile_module(name, source, objects, report, env, expected)
    for k in gaps:
        gap = str(k)
        if k >= 8:
            compile_sliced_parts(k, late, source, objects, report, env)
        else:
            subprocess.run(["node", str(kernel/"export.mjs"), gap, str(source)], check=True)
        subprocess.run(["node", str(late/"admissible-transfer"/"export.mjs"), gap, str(source)], check=True)
        prefix = "Fleet687.Component.Case"+gap+"."
        compile_module("Case"+gap, source, objects, report, env,
                       [prefix+n for n in ["upper_in_normalized_period", "upper","attainable"]])
        compile_module("Transfer"+gap, source, objects, report, env,
                       ["Fleet687.Progression.next_prime_bound_gap"+gap])


if __name__ == "__main__":
    main()
