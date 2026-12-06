"""Kernel-check 32 explicit square dissections and three compositional packing theorems."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(os.environ["GITHUB_WORKSPACE"])
FORMAL = ROOT / "formal"
WORK = ROOT / "work"
MODS = ROOT / "native-modules"
RESULTS = ROOT / "results"
GEOMETRY = WORK / "research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CANONICAL = [
  [
    "OMAStatements/S_mo_314229",
    "statements/mo-314229.lean",
    "74c0cbfdfbcd48454f8d1d69d2cf0d938daf5ebd"
  ],
  [
    "OMAReductions/R_mo_314229_R1",
    "reductions/mo-314229.R1.lean",
    "b07d4e2eddfa1a7713bb196003e7c4c083f3cd43"
  ],
  [
    "OMARegistered/PriorH1",
    "proofs/mo-314229.R1.H1.lean",
    "02669b417dd88531e63c3a368323963722526b84"
  ]
]
PACKING = "research/math-fleet/workers/w101/packing/"
TABLES = [
    (PACKING + "certificate/Bridge.lean", "e1e9e100eeddb67a40de13e75beccb6e135f984a"),
    (PACKING + "n51-diagonal/TwoSquareShelf.lean", "2fe5311ecf4dc0cb169ed20df117ca28c67d7c60"),
    (PACKING + "n48-28-196/SevenSquares28.lean", "592b85fc639ac1a2a14fc6b1a08e91114a12b83a"),
]
CROSS = "research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/"
COMBINATORS = [
    ("CrossSquares", CROSS + "CrossSquares.lean", "4f27133a3f1446ad683f8c202c025afcb226ede6"),
    ("Refinements", CROSS + "Refinements.lean", "f94b739d0c13d38c1205210c193a31bb4ba6a853"),
    ("WindmillSquares", CROSS + "adjacent-windmill/WindmillSquares.lean", "31415995254aee6a41a36b4067eaa0079ab71d9e"),
    ("SevenPanels", "research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/SevenPanels.lean", "11c811d108de0ee9b22198650729d826bb8472af"),
]

def pinned(path, expected):
    data = path.read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if oid != expected:
        raise ValueError(f"{path}: expected {expected}, got {oid}")
    return data

def check(name, source, env, expected=()):
    file = MODS / (name + ".lean")
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_bytes(source)
    cmd = ["lean", "--root=" + str(MODS)]
    if expected:
        cmd.append("-DwarningAsError=true")
    cmd.extend(["-o", str(MODS / (name + ".olean")), str(file)])
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=FORMAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    tag = name.split("/")[-1]
    (RESULTS / (tag + ".stdout")).write_bytes(proc.stdout)
    report = {"command":cmd, "exit":proc.returncode, "seconds":time.monotonic()-start}
    (RESULTS / (tag + ".command.json")).write_text(json.dumps(report, indent=2))
    if proc.returncode:
        print(proc.stdout.decode("utf8", errors="replace"), flush=True)
        raise RuntimeError(f"{name}: exit {proc.returncode}\n{proc.stdout[-3000:].decode(errors='replace')}")
    if expected:
        output = proc.stdout.decode("utf8")
        pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        hits = list(re.finditer(pattern, output, re.S))
        if re.sub(pattern, "", output, flags=re.S).strip():
            raise RuntimeError(f"{name}: unexpected output: {output}")
        checked = {}
        for match in hits:
            theorem, axioms = match.groups()
            deps = {v.strip() for v in (axioms or "").split(",") if v.strip()}
            if theorem in checked or not deps.issubset(ALLOWED):
                raise RuntimeError(f"{name}: unexpected axiom report for {theorem}: {deps}")
            checked[theorem] = sorted(deps)
        if set(checked) != set(expected):
            raise RuntimeError(f"{name}: expected {expected}, got {checked}")
        (RESULTS / (tag + ".axioms.json")).write_text(json.dumps(checked,indent=2))
    print(f"{tag} passed in {report['seconds']:.1f}s", flush=True)

def main():
    MODS.mkdir(exist_ok=True)
    RESULTS.mkdir(exist_ok=True)
    lean_path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=FORMAL,text=True).strip()
    env = {**os.environ, "LEAN_PATH":str(MODS) + os.pathsep + lean_path}
    for name,path,blob in CANONICAL:
        check(name,pinned(ROOT/"canonical"/path,blob),env)
    bridge,shelf,seven = [pinned(WORK/path,blob) for path,blob in TABLES]
    cut = b"namespace Inventory5574"
    if seven.count(cut) != 1:
        raise ValueError("W101Tables source boundary changed")
    tables = b"import OMARegistered.PriorH1\n" + bridge + shelf + seven.split(cut)[0] + b"end W101Side28\n"
    check("W101Tables",tables,env)
    manifest = json.loads((GEOMETRY/"seven-panel-kernel-inputs.json").read_text())
    failures = []
    for row in manifest["declarations"]:
        try:
            check(row["module"],pinned(WORK/row["path"],row["blob"]),env,[t[0] for t in row["theorems"]])
        except Exception as exc:
            failures.append(str(exc))
    try:
        for name,path,blob in COMBINATORS:
            wanted = {
                "WindmillSquares": ["W101.CrossSquares.windmill_tiles"],
                "SevenPanels": ["W101.CrossSquares.sevenSpiral", "W101.CrossSquares.sevenStagger"],
            }.get(name, [])
            source = pinned(WORK/path,blob)
            if name == "WindmillSquares" and b"#print axioms W101.CrossSquares.windmill_tiles" not in source:
                source += b"\n#print axioms W101.CrossSquares.windmill_tiles\n"
            check(name,source,env,wanted)
    except Exception as exc:
        failures.append(str(exc))
    (RESULTS/"failures.json").write_text(json.dumps(failures,indent=2))
    if failures:
        raise RuntimeError("\n".join(failures))

if __name__ == "__main__":
    main()
