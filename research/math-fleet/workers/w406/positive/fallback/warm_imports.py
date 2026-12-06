"""Build the ten unchanged canonical imports before the stock candidate checker runs."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def git(directory, *args):
    return subprocess.check_output(["git", *args], cwd=directory, text=True).strip()


def configure(formal, library):
    config = formal / "lakefile.toml"
    text = config.read_text(encoding="utf-8")
    globs = f'globs = ["{library}.+"]'
    options = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
    if f'name = "{library}"' not in text:
        text += f'\n[[lean_lib]]\nname = "{library}"\n{globs}\n{options}\n'
    elif globs + "\n" + options not in text:
        if globs + "\n" not in text:
            raise ValueError("unrecognized library configuration " + library)
        text = text.replace(globs + "\n", globs + "\n" + options + "\n", 1)
    else:
        return
    with config.open("w", encoding="utf-8", newline="\n") as output:
        output.write(text)


def now():
    return datetime.now(timezone.utc).isoformat()


def main(workspace):
    canonical = workspace / "canonical"
    formal = workspace / "formal"
    results = workspace / "results"
    destination = results / "original-imports"
    destination.mkdir(parents=True, exist_ok=True)
    base = os.environ["BASE"]
    formal_pin = os.environ["FCPIN"]
    if git(formal, "rev-parse", "HEAD") != formal_pin:
        raise ValueError("wrong Formal Conjectures checkout")
    text_inventory = results / "ancestor-blobs.txt"
    if text_inventory.is_file():
        original = [row.split(" ", 1) for row in text_inventory.read_text(encoding="utf-8").splitlines()]
    else:
        bounded_inventory = json.loads((results / "ancestor-blobs.json").read_text(encoding="utf-8"))
        original = [(row["git_blob"], row["path"]) for row in bounded_inventory]
    if len(original) != 10 or len({path for _, path in original}) != 10:
        raise ValueError("expected the ten distinct original reductions")
    for directory, library in (("reductions", "OMAReductions"), ("statements", "OMAStatements")):
        if (canonical / directory).is_dir():
            (formal / library).mkdir(exist_ok=True)
            configure(formal, library)
    problem = "FormalConjectures/ErdosProblems/1052.lean"
    targets = [(problem, problem[:-5].replace("/", "."), git(formal, "rev-parse", "HEAD:" + problem))]
    for expected, path in sorted(original, key=lambda row: len(row[1])):
        if not re.fullmatch(r"reductions/Erdos1052\.erdos_1052(?:\.[RH]\d+)+\.lean", path):
            raise ValueError("unexpected dependency " + path)
        if git(canonical, "rev-parse", base + ":" + path) != expected:
            raise ValueError("dependency is absent or different on pinned canonical main " + path)
        data = (canonical / path).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != expected:
            raise ValueError("dependency source differs from its git blob " + path)
        stem = "R_" + re.sub(r"[^A-Za-z0-9]", "_", Path(path).stem)
        (formal / "OMAReductions" / (stem + ".lean")).write_bytes(data)
        module = "OMAReductions." + stem
        targets.append((module, module, expected))
    receipt = {
        "canonical_base": base, "formal_conjectures": formal_pin,
        "mathlib": git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD"),
        "lean": subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip(),
        "lake": subprocess.check_output(["lake", "--version"], cwd=formal, text=True).strip(),
        "merged_imports_only": True, "builds": []
    }
    for index, (target, module, source_blob) in enumerate(targets):
        args = ["lake", "build", target]
        log = destination / f"{index:02d}.log"
        row = {"module": module, "source_blob": source_blob, "command": args,
               "start_utc": now(), "timeout_seconds": 1200, "log": log.name}
        print(f"Building merged dependency {index + 1}/{len(targets)}: {module}", flush=True)
        try:
            with log.open("wb") as stream:
                proc = subprocess.run(args, cwd=formal, stdout=stream, stderr=subprocess.STDOUT, timeout=1200)
            row["exit"] = proc.returncode
            if proc.returncode != 0:
                raise RuntimeError(log.read_bytes()[-2500:].decode("utf-8", errors="replace"))
            compiled = formal / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
            row["olean_sha256"] = hashlib.sha256(compiled.read_bytes()).hexdigest()
        finally:
            row["end_utc"] = now()
            receipt["builds"].append(row)
            (destination / "builds.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
