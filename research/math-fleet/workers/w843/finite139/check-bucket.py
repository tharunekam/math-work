"""Export and check one complete width-414 source class at cutoff 139 with dependency-sized joins."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

WORKER = Path(__file__).resolve().parents[1]
DATA = WORKER / "finite139"
SHARED = WORKER / "finite-next"
ARCHIVE = Path("phase-evidence").resolve()
LOADER = Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py").resolve()


def import_source(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def export(label, destination, certificate=None):
    b, c, r = (int(label[0]), int(label[1]), int(label[3]))
    expected = [0, b, c, r]
    path = certificate or (DATA / "pieces" / (label + ".json"))
    raw = path.read_bytes()
    row = json.loads(raw)
    replay = import_source("independent_python_certificate", DATA / "integer-seven.py")
    counts = replay.verify_piece(row, expected)
    receipt = {"sha256": sha256(raw).hexdigest(), "leaves": counts["leaves"], "proof": counts}
    witness = json.loads((DATA / "witness139.json").read_bytes())
    full, primes = witness["length"] + 1, witness["primes"]
    if full != 414 or tuple(primes) != replay.PRIMES or witness["cutoff"] != 139:
        raise ValueError("inconsistent cutoff or prime list")
    core = import_source("kernel_leaf_exporter", WORKER / "exact61/export_lean.py")
    core.NAMESPACE, core.LENGTH, core.PRIMES = "Fleet687.Exact139", full, tuple(primes)
    destination.mkdir(parents=True)
    shutil.copyfile(SHARED / "WeightedCover.lean", destination / "WeightedCover.lean")
    spec = "Spec139"
    declarations = [
        f"def primes : List Nat := {primes}",
        f"def spec : Fleet687.Weighted.Spec := ⟨primes, {full}, {max(primes).bit_length()}⟩",
        "abbrev Profile := Fleet687.Weighted.Profile",
        "abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec",
        "abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec",
        "abbrev BucketOK := Fleet687.Weighted.BucketOK spec",
        "abbrev blockedFromPrimes_of_all_residues := @Fleet687.Weighted.blockedFromPrimes_of_all_residues spec",
        "abbrev blockedFromPrimes_of_leaf := @Fleet687.Weighted.blockedFromPrimes_of_leaf spec",
        "abbrev leafOK_of_bucketOK := @Fleet687.Weighted.leafOK_of_bucketOK spec",
    ]
    core.module(destination, spec, ["WeightedCover"], declarations)
    prefix = "Kernel139P" + label.replace("-", "")
    initial = tuple(zip((2, 3, 5, 7), expected, strict=True))
    modules = ["WeightedCover", spec]
    owners, leaves, forks = {}, [], []

    def visit(node, fixed):
        if "prime" in node:
            prime = node["prime"]
            if prime not in primes or prime in dict(fixed) or len(node["children"]) != prime:
                raise ValueError("bad residue split")
            for r, child in enumerate(node["children"]):
                visit(child, fixed + ((prime, r),))
            forks.append((fixed,prime))
            return
        if node["type"] != "weights" or any(n%2 != 1 for n,w in node["sites"]):
            raise ValueError("not an odd weighted leaf")
        sites = sorted(node["sites"])
        leaves.append((fixed,core.leaf(fixed,sites)))

    visit(row["tree"],initial)
    if len(leaves) != receipt["leaves"] or len(forks) != receipt["proof"]["splits"]:
        raise ValueError("tree counts differ")
    for i in range(0,len(leaves),12):
        name = f"{prefix}L{i//12:04}"
        chunk = leaves[i:i+12]
        core.module(destination,name,[spec],[decl for _,decl in chunk])
        modules.append(name)
        for fixed,_ in chunk:
            owners[fixed] = name
    for i in range(0,len(forks),12):
        name = f"{prefix}J{i//12:04}"
        dependencies, declarations = set(), []
        for fixed,prime in forks[i:i+12]:
            for r in range(prime):
                owner = owners[fixed+((prime,r),)]
                if owner != name:
                    dependencies.add(owner)
            declarations.append(core.branch(list(fixed),prime))
            owners[fixed] = name
        core.module(destination,name,[spec,"Init.Data.Fin.Lemmas",*sorted(dependencies)],declarations)
        modules.append(name)
    root_module = prefix+"Root"
    declaration = core.NAMESPACE+"."+core.name(initial)
    core.module(destination,root_module,[owners[initial]],[f"#print axioms {declaration}"])
    modules.append(root_module)
    (destination/"modules.txt").write_text("\n".join(modules)+"\n", encoding="utf-8", newline="\n")
    contract = {"WeightedCover":["Fleet687.Weighted."+n for n in
        ("leafOK_of_bucketOK","blockedFromPrimes_of_leaf","blockedFromPrimes_of_all_residues")],
        root_module:[declaration]}
    return {"label":label,"source_sha256":receipt["sha256"],"leaves":len(leaves),"split_nodes":len(forks),
            "modules":len(modules),"root_module":root_module,"declaration":declaration,"profile":initial},contract


def main():
    label = sys.argv[1]
    if label.replace("-", "") not in {x.replace("-", "") for x in json.loads((DATA/"alignment-seven.json").read_bytes())["representatives"]} or len(label) != 4 or label[2] != "-":
        raise ValueError("unrecognized phase")
    head = subprocess.check_output(["git","-C",str(WORKER),"rev-parse","HEAD"],text=True).strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("unexpected checkout")
    ARCHIVE.mkdir()
    sources = ARCHIVE / "sources"
    manifest, contract = export(label,sources)
    repeated = Path(os.environ["RUNNER_TEMP"]) / ("phase139-repeat-"+label)
    independent, again = export(label,repeated)
    if manifest != independent or contract != again:
        raise ValueError("nondeterministic generation")
    source_hashes = {path.name:sha256(path.read_bytes()).hexdigest() for path in sorted(sources.iterdir())}
    if {path.name:sha256(path.read_bytes()).hexdigest() for path in sorted(repeated.iterdir())} != source_hashes:
        raise ValueError("generated files differ")
    write_json(ARCHIVE/"source-hashes.json",source_hashes)
    write_json(ARCHIVE/"contract.json",contract)
    raw=LOADER.read_bytes()
    if sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("native loader differs")
    loader = import_source("pinned_windows_loader",LOADER)
    loader.TEMP.mkdir()
    lean=loader.toolchain()
    version=subprocess.check_output([str(lean),"--version"],text=True).strip()
    if "version 4.33.1" not in version or loader.KERNEL not in version:
        raise ValueError("wrong kernel")
    write_json(ARCHIVE/"environment.json",{"worker":head,"version":version,"release":loader.ASSET,
        "executable_sha256":loader.digest(lean),**manifest})
    env=dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ["PATH"])
    subprocess.run([sys.executable,"-X","utf8","-I",str(SHARED/"check.py"),str(sources),
        str(ARCHIVE/"objects"),str(ARCHIVE/"receipts"),str(ARCHIVE/"contract.json")],check=True,env=env)
    verdict=json.loads((ARCHIVE/"receipts/success.json").read_bytes())
    if verdict != {"exit":0,"modules":manifest["modules"],"theorems":4}:
        raise ValueError("incomplete original phase output")


if __name__=="__main__":
    main()
