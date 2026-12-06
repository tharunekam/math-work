"""Check the arithmetic bridges and both genuine canonical propositions under an explicit premise."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def main():
    canonical, worker, results = (Path(arg).resolve() for arg in sys.argv[1:])
    objects = results / "objects"
    ancestors = objects / "OMAReductions"
    ancestors.mkdir(parents=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(objects), env.get("LEAN_PATH", "")])
    original = "Erdos687.erdos_687.parts.iii.R3"
    expected = {
        original: "f4a910c71de93d91c9e57afcedd98fec9236aa67",
        original + ".H1.R1": "3ad861c296e3426a8c942e8afb679f5a3dd6c247",
        original + ".H2.R1": "8a84063a278e0b8bc9a8d6c1efc01648f8804186",
        original + ".H1.R1.H1.R1": "e03c5951a50b1d51cefebcd3b7601c3d36341341",
    }
    receipt = {"source_commit": os.environ["GITHUB_SHA"], "canonical_commit": os.environ["CANONICAL"], "modules": []}
    receipt["lean_version"] = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    for key, blob in expected.items():
        src = canonical / "reductions" / (key + ".lean")
        actual = subprocess.check_output(["git", "hash-object", str(src)], text=True).strip()
        if actual != blob:
            raise ValueError(f"{key}: {actual} != {blob}")
        named = ancestors / ("R_" + key.replace(".", "_") + ".lean")
        shutil.copyfile(src, named)
        compile_module(named, objects, named.with_suffix(".olean"), results, env, receipt, False)
    modules = {
        "PrimeWindows": ("Fleet687.PrimeWindows", ("natural_gap_of_window", "natural_gap_of_epsilon", "primorial_window_of_gap")),
        "CanonicalWindows": ("Fleet687.PrimeWindows", ("gap_21_40_of_epsilon", "gap_5_8_of_epsilon")),
        "PsiWindows": ("Fleet687.PsiWindows", ("eventual_error_of_schoenfeld", "canonical_mass_of_error", "canonical_mass_of_schoenfeld")),
    }
    reports = {}
    for module, (namespace, declarations) in modules.items():
        src = worker / (module + ".lean")
        if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by)\b", src.read_bytes()):
            raise ValueError("unexpected proof directive")
        output = compile_module(src, src.parent, objects / (module + ".olean"), results, env, receipt, True)
        for short in declarations:
            name = namespace + "." + short
            pattern = "'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
            matches = re.findall(pattern, output)
            if len(matches) != 1:
                raise ValueError("expected one axiom report for " + name)
            axioms = sorted(x.strip() for x in matches[0].split(",") if x.strip())
            if set(axioms) - {"propext", "Quot.sound", "Classical.choice"}:
                raise ValueError(f"{name}: unexpected axiom {axioms}")
            reports[name] = axioms
    receipt["theorems"] = reports
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True))


def compile_module(source, root, obj, results, env, receipt, strict):
    argv = ["lean", "-j1", "--root=" + str(root), "-o", str(obj)]
    if strict:
        argv.append("-DwarningAsError=true")
    argv.append(str(source))
    p = subprocess.run(argv, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = p.stdout.decode()
    (results / (source.stem + ".log")).write_bytes(p.stdout)
    print(output, end="", flush=True)
    receipt["modules"].append({"source": source.name, "sha256": sha256(source.read_bytes()).hexdigest(),
                               "command": argv, "exit": p.returncode})
    if p.returncode or "sorryAx" in output or "uses 'sorry'" in output:
        raise SystemExit(p.returncode or 1)
    return output


if __name__ == "__main__":
    main()
