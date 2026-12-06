"""Build the registered reduction from its original six sources and audit the exact H1 statement."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL, REGISTRY, BUILD, PRIOR = map(lambda v: Path(v).resolve(), sys.argv[2:])
PLAN = json.loads((HERE / "exact90-upstream.json").read_bytes())
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def revision(folder):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=folder, text=True).strip()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def stage():
    assert revision(FORMAL) == FC and revision(REGISTRY) == PLAN["base"]
    catalog = json.loads((REGISTRY / "data/catalog.json").read_bytes())
    assert catalog["meta"]["upstreamCommit"] == FC
    assert (FORMAL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    manifest = (FORMAL / "lake-manifest.json").read_bytes()
    assert hashlib.sha256(manifest).hexdigest() == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
    for mod, item in PLAN["sources"].items():
        data = (REGISTRY / item["path"]).read_bytes()
        assert blob(data) == item["blob"], mod
        imports = re.findall(r"^import (OMA(?:Reductions|Statements)\.[A-Za-z_0-9]+)\s*$", data.decode(), re.M)
        assert imports == item["imports"] and all(m in PLAN["sources"] for m in imports)
        target = FORMAL / (mod.replace(".", "/") + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    config = FORMAL / "lakefile.toml"
    original = config.read_text()
    assert 'name = "OMAReductions"' not in original
    config.write_text(original + '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                      'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')


def certify():
    assert revision(FORMAL) == FC and revision(REGISTRY) == PLAN["base"]
    assert revision(FORMAL / ".lake/packages/mathlib") == MATHLIB
    assert revision(PRIOR.parents[3]) == "ea256c557a19175ef7970286c71faa34f7479641"
    for package in json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]:
        assert revision(FORMAL / ".lake/packages" / package["name"]) == package["rev"]
    physical = json.loads((BUILD / "physical-upper40.json").read_bytes())
    assert physical["worker"] == os.environ["GITHUB_SHA"] and physical["exit_status"] == 0
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(BUILD)] + paths)
    commands = []
    def lean(label, *args):
        cmd = ["lean", *args]
        res = subprocess.run(cmd, cwd=BUILD, env=env, text=True, encoding="utf-8",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (BUILD / (label + ".log")).write_text(res.stdout, encoding="utf-8")
        commands.append(dict(argv=cmd, exit_status=res.returncode, stdout=label + ".log"))
        print(label, res.returncode, res.stdout[-4000:], flush=True)
        res.check_returncode()
        return res.stdout
    version = lean("registered-version", "--version").strip()
    assert COMPILER in version and "4.33.1" in version
    transfers = {"IntervalBridge": (HERE.parent / "extrema/CanonicalBridge.lean", None),
        "CountTransfer": (PRIOR / "CountTransfer.lean", "2fdd2d3e8bded76cdfc78b65367f4ca7e68cbfb9"),
        "SharpWitness90": (PRIOR / "SharpWitness90.lean", "f110a93cb3f9a6164939c5f79bfbc6b514493079"),
        "SharpWitness90Finset": (PRIOR / "SharpWitness90Finset.lean", "53e1323c3460c173e070284743c98ca2443a26dd"),
        "Exact90Finset": (HERE / "Exact90Finset.lean", None)}
    for mod, (path, expected) in transfers.items():
        data = path.read_bytes()
        if expected:
            assert blob(data) == expected
        (BUILD / (mod + ".lean")).write_bytes(data)
        lean(mod, "-DwarningAsError=true", "-j1", "-o", mod + ".olean", mod + ".lean")
    prefix = "Erdos142Interval90.Exact90."
    names = [prefix + d for d in ("upper90", "registered", "sharp")]
    target = PLAN["module"].replace("OMAReductions.", "OMA.") + ".H1"
    source = "import Exact90Finset\nexample : _root_." + target + " := _root_." + prefix + "registered\n"
    source += "".join("#print axioms " + d + "\n" for d in names)
    (BUILD / "AuditExact90Finset.lean").write_text(source)
    raw = lean("registered-axioms", "-DwarningAsError=true", "--json", "AuditExact90Finset.lean")
    audit = {}
    for line in raw.splitlines():
        notice = json.loads(line)
        assert notice["severity"] == "information"
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", notice["data"].strip())
        assert match and match[1] not in audit
        audit[match[1]] = sorted(s.strip() for s in (match[2] or "").split(",") if s.strip())
        assert set(audit[match[1]]) <= ALLOWED
    assert set(audit) == set(names)
    result = dict(compiler=version, formal_conjectures=FC, mathlib=MATHLIB, upstream=PLAN,
                  worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], target=target,
                  lower=40, upper=40, physical_receipt="physical-upper40.json", commands=commands,
                  axioms=audit, exit_status=0)
    (BUILD / "registered-exact90.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if sys.argv[1] == "stage":
    stage()
elif sys.argv[1] == "certify":
    certify()
else:
    raise ValueError(sys.argv[1])
