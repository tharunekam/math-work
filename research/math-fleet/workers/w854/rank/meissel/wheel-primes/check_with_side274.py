"""Check the W101 side-274 geometry and W854's optimized prime-rank helper independently."""
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

INPUTS = [
  {
    "dir": "canonical",
    "path": "statements/mo-314229.lean",
    "ref": "ec72006c24803cbbebbbccd7c37ae953325640b4",
    "blob": "74c0cbfdfbcd48454f8d1d69d2cf0d938daf5ebd"
  },
  {
    "dir": "canonical",
    "path": "reductions/mo-314229.R1.lean",
    "ref": "ec72006c24803cbbebbbccd7c37ae953325640b4",
    "blob": "b07d4e2eddfa1a7713bb196003e7c4c083f3cd43"
  },
  {
    "dir": "canonical",
    "path": "proofs/mo-314229.R1.H1.lean",
    "ref": "ec72006c24803cbbebbbccd7c37ae953325640b4",
    "blob": "02669b417dd88531e63c3a368323963722526b84"
  },
  {
    "dir": "w101",
    "path": "research/math-fleet/workers/w101/packing/certificate/Bridge.lean",
    "ref": "d400002df555445df712ba76fd0589fa37d160bb",
    "blob": "e1e9e100eeddb67a40de13e75beccb6e135f984a"
  },
  {
    "dir": "w101",
    "path": "research/math-fleet/workers/w101/packing/n51-diagonal/TwoSquareShelf.lean",
    "ref": "d400002df555445df712ba76fd0589fa37d160bb",
    "blob": "2fe5311ecf4dc0cb169ed20df117ca28c67d7c60"
  },
  {
    "dir": "w101",
    "path": "research/math-fleet/workers/w101/packing/n48-28-196/SevenSquares28.lean",
    "ref": "d400002df555445df712ba76fd0589fa37d160bb",
    "blob": "592b85fc639ac1a2a14fc6b1a08e91114a12b83a"
  },
  {
    "dir": "w101",
    "path": "research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/Side274.lean",
    "ref": "d400002df555445df712ba76fd0589fa37d160bb",
    "blob": "009ecd103e95c623930d5aac0951edc48fafc312"
  },
  {
    "dir": "work",
    "path": "research/math-fleet/workers/w854/rank/meissel/wheel-primes/SmallWheel.lean",
    "ref": "1cfc527b6273d13b82348f9ed8f52cae0c44006f",
    "blob": "0af7d22c2ebf8c4dac85ad316e3c854ec5d9772e"
  }
]
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
FORMAL = ROOT / "formal"
MODS = ROOT / "native-modules"
RESULTS = ROOT / "results"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read_original(item):
    raw = (ROOT / item["dir"] / item["path"]).read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if actual != item["blob"]:
        raise ValueError(f"Input mismatch at {item['path']}: {actual}")
    return raw


def make_module(name, raw):
    path = MODS / (name + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return path


def check(name, env, expected=None):
    command = ["lean", "--root=" + str(MODS)]
    if expected:
        command.append("-DwarningAsError=true")
    command.extend(["-o", str(MODS / (name + ".olean")), str(MODS / (name + ".lean"))])
    since = time.monotonic()
    process = subprocess.run(command, cwd=FORMAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    label = name.split("/")[-1]
    (RESULTS / (label + ".stdout")).write_bytes(process.stdout)
    meta = {"argv": command, "exit": process.returncode, "seconds": time.monotonic() - since}
    (RESULTS / (label + ".command.json")).write_text(json.dumps(meta, indent=2), encoding="utf8")
    if process.returncode:
        raise RuntimeError(f"{label}: Lean exited {process.returncode}: {process.stdout[-2500:].decode(errors='replace')}")
    if expected:
        lines = [s for s in process.stdout.decode("utf8").splitlines() if s.strip()]
        checked = set()
        for line in lines:
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            if not match or match[1] not in expected or not set(match[2].split(", ")).issubset(ALLOWED):
                raise RuntimeError(f"Unexpected audit output in {label}: {line}")
            checked.add(match[1])
        if checked != set(expected) or len(lines) != len(expected):
            raise RuntimeError(f"Incomplete {label} axiom audit: {checked}")
    print(f"{name} passed in {meta['seconds']:.1f}s", flush=True)


def main():
    MODS.mkdir(exist_ok=True)
    RESULTS.mkdir(exist_ok=True)
    source = [read_original(item) for item in INPUTS]
    (RESULTS / "inputs.json").write_text(json.dumps(INPUTS, indent=2), encoding="utf8")
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(MODS) + os.pathsep + lean_path)
    failures = []
    try:
        for name, raw in zip(["OMAStatements/S_mo_314229", "OMAReductions/R_mo_314229_R1", "OMARegistered/PriorH1"], source[:3]):
            make_module(name, raw)
            check(name, env)
        marker = b"namespace Inventory5574"
        if source[5].count(marker) != 1:
            raise ValueError("SevenSquares28 boundary changed")
        shared = b"import OMARegistered.PriorH1\n" + source[3] + source[4] + source[5].split(marker)[0] + b"end W101Side28\n#print axioms W101Side28.combine\n"
        make_module("W101Tables", shared)
        check("W101Tables", env)
        make_module("Side274", source[6])
        check("Side274", env, ["W101.Side274.tiles", "W101.Side274.finish"])
    except Exception as exc:
        failures.append(f"W101: {exc}")
    try:
        make_module("SmallWheel", source[7])
        check("SmallWheel", env)
        names = ["WheelTableA10425.prime_ok", "WheelTableA10425.fast_correct"]
        make_module("WheelAudit", ("import SmallWheel\n" + "".join("#print axioms " + name + "\n" for name in names)).encode())
        check("WheelAudit", env, names)
    except Exception as exc:
        failures.append(f"W854: {exc}")
    (RESULTS / "failures.json").write_text(json.dumps(failures, indent=2), encoding="utf8")
    if failures:
        raise RuntimeError("\n".join(failures))


if __name__ == "__main__":
    main()
