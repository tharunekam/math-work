"""Check the final W117 linker artifact and export its independently reusable terminal files."""
import hashlib
import json
import pathlib
import sys
import zipfile

archive, expected, output = sys.argv[1:]
archive = pathlib.Path(archive)
output = pathlib.Path(output)
output.mkdir(parents=True, exist_ok=True)

def sha(data):
    return hashlib.sha256(data).hexdigest()

if sha(archive.read_bytes()) != expected.removeprefix("sha256:"):
    raise ValueError("Hosted zip digest differs from its signed GitHub Actions record")
with zipfile.ZipFile(archive) as entries:
    named = {pathlib.PurePosixPath(name).name: name for name in entries.namelist()}
    def get(name):
        return entries.read(named[name])
    recorded = {}
    for line in get("root-objects.txt").decode().splitlines():
        digest, filename = line.split()
        recorded[filename] = digest
        if filename != "KernelBridge.lean":
            data = get(filename)
            if sha(data) != digest:
                raise ValueError("File digest mismatch for "+filename)
            (output/filename).write_bytes(data)
    if recorded["KernelBridge.lean"] != "daa223a2482e4322965db46d8d1d45e60c103af6add3641444db49fa53a4098a":
        raise ValueError("The original problem binder changed")
    if recorded["GreenEight.lean"] != "fb39dc9fd8039e5fa9023e314c9476e17571d81741c84d9aea6b5be7b75c07d0":
        raise ValueError("The computed 221-cut DAG differs from its original source")
    targets = {
        "GreenEight": ["GreenHitting.p220","GreenHitting.eightRedImpossible"],
        "OriginalBridge": ["GreenHitting.noTriple_of_cnf","GreenHitting.edges_of_cnf","GreenHitting.initial_of_cnf"],
        "ExactOriginalEight": ["GreenHitting.eight_excluded"],
        "KernelBridge": []
    }
    for mod, names in targets.items():
        filename = mod+".check.log"
        data = get(filename)
        lines = data.decode()
        if any(k in lines for k in ["warning:", "error:", "sorryAx", "Lean.ofReduceBool"]):
            raise ValueError("Diagnostic or inadmissible dependency in "+mod)
        if not all("'"+n+"' depends on axioms:" in lines for n in names):
            raise ValueError("Missing theorem in output for "+mod)
        (output/filename).write_bytes(data)
    for name in ["lean-version.txt","provenance.json","input-object-receipt.json","root-objects.txt"]:
        (output/name).write_bytes(get(name))
    print(json.dumps({"archive_sha256": expected, "objects": recorded,
        "lean": get("lean-version.txt").decode().strip(), "axiom_outputs":
        {mod:get(mod+".check.log").decode() for mod in targets},
        "coverage": "One excluded eight-red seed in the original 278-variable counterexample CNF",
        "upstream_target": "Green14.W_3_17.R1.H1.R1.H4"}, indent=2))
