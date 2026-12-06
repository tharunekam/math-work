"""Replay the immutable canonical Ingham proof with its explicit density and window coefficients."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


CANONICAL = "61e934b0741523526a9391dd513c9c6f645735f1"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
EXPECTED = {
    "Erdos687.erdos_687.parts.iii.R4": "dde37c55b27099b0f5139377f3a9195033227cd3",
    "Erdos687.erdos_687.parts.iii.R3": "f4a910c71de93d91c9e57afcedd98fec9236aa67",
    "Erdos687.erdos_687.parts.iii.R3.H1.R1": "3ad861c296e3426a8c942e8afb679f5a3dd6c247",
}
NAMES = ["density_twenty_nine_tenths", "window_of_density", "window_above_nineteen_twenty_ninths",
         "prime_gap_twenty_one_thirty_seconds", "registered_five_eighths_of_density"]


def main():
    canonical, source, results = (Path(s).resolve() for s in sys.argv[1:])
    if subprocess.check_output(["git", "-C", str(canonical), "rev-parse", "HEAD"], text=True).strip() != CANONICAL:
        raise ValueError("canonical snapshot differs")
    objects = results / "objects"
    generated = results / "sources"
    ancestors = generated / "OMAReductions"
    ancestors.mkdir(parents=True)
    (objects / "OMAReductions").mkdir(parents=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(objects) + os.pathsep + env.get("LEAN_PATH", "")
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if KERNEL not in lean or "4.33.1" not in lean:
        raise ValueError("kernel differs")
    report = {"worker": os.environ["GITHUB_SHA"], "canonical": CANONICAL, "formal": FORMAL,
              "mathlib": MATHLIB, "lean": lean, "modules": [], "axioms": {}}

    def save():
        (results / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")

    def compile_file(path, obj, strict):
        argv = ["lean", "-j1", "--root=" + str(generated), "-o", str(obj)]
        if strict:
            argv.append("-DwarningAsError=true")
        argv.append(str(path))
        begin = time.monotonic()
        job = subprocess.run(argv, env=env, capture_output=True)
        data = job.stdout + job.stderr
        (results / (path.stem + ".log")).write_bytes(data)
        log = data.decode()
        row = {"module": path.stem, "argv": argv, "exit": job.returncode, "strict": strict,
               "source_sha256": sha256(path.read_bytes()).hexdigest(), "output_sha256": sha256(data).hexdigest(),
               "warnings": log.count("warning:"), "seconds": round(time.monotonic()-begin, 3)}
        if obj.exists():
            row["object_sha256"] = sha256(obj.read_bytes()).hexdigest()
        report["modules"].append(row)
        save()
        print(path.stem, job.returncode, flush=True)
        for line in log.splitlines():
            if "error" in line or "depends on axioms" in line:
                print(line, flush=True)
        if job.returncode or "sorryAx" in log or "uses 'sorry'" in log:
            raise RuntimeError(f"kernel failed for {path.name}")
        return log

    for key, expected in EXPECTED.items():
        original = canonical / "reductions" / (key + ".lean")
        raw = original.read_bytes()
        if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != expected:
            raise ValueError("canonical ancestor has changed: " + key)
        name = "R_" + key.replace(".", "_")
        target = ancestors / (name + ".lean")
        target.write_bytes(raw)
        compile_file(target, objects / "OMAReductions" / (name + ".olean"), False)

    original = canonical / "proofs/Erdos687.erdos_687.parts.iii.R4.H1.lean"
    input_file = generated / "InghamInput.lean"
    command = ["node", str(source / "build.mjs"), str(original)]
    provenance = subprocess.check_output(command + [str(input_file)], text=True)
    repeat = results / "independent-repeat.lean"
    subprocess.run(command + [str(repeat)], check=True)
    if input_file.read_bytes() != repeat.read_bytes():
        raise ValueError("input replay differs")
    repeat.unlink()
    report["input_provenance"] = json.loads(provenance)
    exported = generated / "InghamWindow.lean"
    shutil.copyfile(source / "InghamWindow.lean", exported)
    if sha256(exported.read_bytes()).hexdigest() != "10d8454f76ffe7bef23db70bfaf32c680f76cc3de0a7f21687ce6e0f18e38390":
        raise ValueError("export source differs")
    for path in (input_file, exported):
        if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by)\b", path.read_bytes()):
            raise ValueError("unexpected proof directive: " + str(path))
    compile_file(input_file, objects / "InghamInput.olean", False)
    log = compile_file(exported, objects / "InghamWindow.olean", True)
    for short in NAMES:
        name = "Fleet687.Ingham." + short
        matches = re.findall("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
        if len(matches) != 1:
            raise ValueError("expected exactly one complete axiom report: " + name)
        axioms = sorted(x.strip() for x in matches[0].split(",") if x.strip())
        if set(axioms) - {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError("unapproved axiom in " + name)
        report["axioms"][name] = axioms
    report["exit"] = 0
    save()


if __name__ == "__main__":
    main()
