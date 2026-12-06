"""Compile the exact source closure and its two concrete logarithmic sum bounds."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def remove_comments(source):
    stripped = []
    depth = 0
    position = 0
    while position < len(source):
        if depth == 0 and source.startswith("--", position):
            line_end = source.find("\n", position)
            position = len(source) if line_end < 0 else line_end
        elif source.startswith("/-", position):
            depth += 1
            position += 2
        elif depth and source.startswith("-/", position):
            depth -= 1
            position += 2
        else:
            character = source[position]
            if not depth or character == "\n":
                stripped.append(character)
            position += 1
    if depth:
        raise ValueError("unterminated Lean comment")
    return "".join(stripped)


def main():
    provider, worker, results = (Path(value).resolve() for value in sys.argv[1:4])
    platform = "target"
    canonical, critical = (Path(value).resolve() for value in sys.argv[4:6])
    plan = json.loads((critical / "plan.json").read_text())
    if subprocess.check_output(["git", "-C", str(canonical), "rev-parse", "HEAD"], text=True).strip() != plan["canonical"]:
        raise ValueError("canonical base changed")
    manifest = json.loads((worker / "graph.json").read_text())
    if subprocess.check_output(["git", "-C", str(provider), "rev-parse", "HEAD"], text=True).strip() != manifest["provider_sha"]:
        raise ValueError("provider commit changed")
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if manifest[platform + "_kernel"] not in lean:
        raise ValueError("unexpected kernel " + lean)
    objects = results / "objects"
    objects.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(objects) + os.pathsep + env.get("LEAN_PATH", "")
    ledger = {"platform": platform, "worker": os.environ["GITHUB_SHA"], "provider": manifest["provider_sha"],
              "mathlib": manifest[platform+"_mathlib"], "lean": lean, "modules": [], "axioms": {}}
    ok = set()

    def save():
        (results / "kernel.json").write_text(json.dumps(ledger, indent=2) + "\n")

    def compile_source(name, source, root, strict=False):
        output = objects / (name.replace(".", "/") + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        argv = ["lean", "-j1", "--root=" + str(root), "-o", str(output)]
        if strict:
            argv.append("-DwarningAsError=true")
        argv.append(str(source))
        start = time.monotonic()
        job = subprocess.run(argv, env=env, capture_output=True)
        raw = job.stdout + job.stderr
        (results / (name + ".log")).write_bytes(raw)
        log = raw.decode()
        record = {"name": name, "argv": argv, "source_sha256": sha256(source.read_bytes()).hexdigest(),
                  "exit": job.returncode, "seconds": round(time.monotonic()-start, 3),
                  "stdout_sha256": sha256(raw).hexdigest(), "warnings": log.count("warning:")}
        if output.exists():
            record["object_sha256"] = sha256(output.read_bytes()).hexdigest()
        ledger["modules"].append(record)
        save()
        print(name, job.returncode, round(time.monotonic()-start, 1), flush=True)
        if job.returncode:
            print(log, flush=True)
        else:
            for line in log.splitlines():
                if "depends on axioms:" in line:
                    print(line, flush=True)
        if job.returncode == 0 and output.exists() and "uses 'sorry'" not in log:
            ok.add(name)
        return log

    adapters = json.loads((critical / "provider-adapters.json").read_bytes())
    if len(adapters) != 4:
        raise ValueError("unexpected number of target-version proofs")
    ledger["target_proof_sources"] = {}
    for entry in manifest["order"]:
        name = entry["module"]
        raw = (provider / entry["path"]).read_bytes()
        if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != entry["blob"] or sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("provider source differs: " + name)
        clean = remove_comments(raw.decode())
        if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b", clean):
            raise ValueError("unsupported directive in " + name)
        blocked = [x for x in entry["local_imports"] if x not in ok]
        if blocked:
            ledger["modules"].append({"name": name, "blocked_by": blocked})
            save()
            continue
        if name in adapters:
            spec = adapters[name]
            old, new = spec["old"].encode(), spec["new"].encode()
            if (raw.count(old) != 1 or entry["sha256"] != spec["original_sha256"] or
                    entry["blob"] != spec["original_blob"]):
                raise ValueError("unexpected input to target-version proof: " + name)
            adapted = raw.replace(old, new)
            if sha256(adapted).hexdigest() != spec["adapted_sha256"]:
                raise ValueError("target-version proof differs: " + name)
            adapted_root = results / "adapted-provider"
            adapted_file = adapted_root / entry["path"]
            adapted_file.parent.mkdir(parents=True, exist_ok=True)
            adapted_file.write_bytes(adapted)
            ledger["target_proof_sources"][name] = {
                "provider_blob": entry["blob"], "provider_sha256": entry["sha256"],
                "checked_sha256": spec["adapted_sha256"],
            }
            compile_source(name, adapted_file, adapted_root)
        else:
            compile_source(name, provider / entry["path"], provider)

    def inspect_axioms(name, log, exports):
        for declaration in exports:
            pattern = "'" + re.escape(declaration) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
            matches = re.findall(pattern, log)
            if len(matches) != 1:
                raise ValueError("incomplete axiom report: " + declaration)
            axioms = sorted(x.strip() for x in matches[0].split(",") if x.strip())
            if set(axioms) - {"propext", "Quot.sound", "Classical.choice"}:
                raise ValueError("nonstandard axiom: " + declaration)
            ledger["axioms"][declaration] = axioms
        save()

    generated = results / "sources"
    ancestors = generated / "OMAReductions"
    ancestors.mkdir(parents=True, exist_ok=True)
    for key, tag in [
        ("Erdos687.erdos_687.parts.iii.R3", "registered_grandparent"),
        ("Erdos687.erdos_687.parts.iii.R3.H1.R1", "registered_parent"),
        ("Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R1", "registered_mass_parent"),
    ]:
        inp = canonical / "reductions" / (key + ".lean")
        data = inp.read_bytes()
        blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != plan["source"][tag]:
            raise ValueError("registered ancestor differs: " + key)
        name = "OMAReductions.R_" + key.replace(".", "_")
        target = ancestors / (name.split(".")[-1] + ".lean")
        target.write_bytes(data)
        compile_source(name, target, generated)
    pair = generated / "PairFacts.lean"
    pair.write_bytes((worker / "PairFacts.lean").read_bytes())
    if sha256(pair.read_bytes()).hexdigest() != manifest["adapter_sha256"]:
        raise ValueError("source adapter differs")
    if len([item for item in manifest["order"] if item["module"] in ok]) == len(manifest["order"]):
        log = compile_source("PairFacts", pair, generated, True)
        if "PairFacts" in ok:
            inspect_axioms("PairFacts", log, ["Fleet687.ClassicalPairs."+n for n in manifest["source_reports"]])
    original = canonical / "proofs/Erdos687.erdos_687.parts.iii.R4.H1.lean"
    subprocess.run([sys.executable, "-I", str(critical / "build_phases.py"), str(original),
                    str(critical / "LargeScales.lean.inc"), str(generated / "CanonicalPhases.lean")], check=True)
    subprocess.run(["node", str(critical / "build_complete.mjs"), str(original), str(generated)], check=True)
    for name in ("ExponentPairs", "Normalized", "AllScales", "IntegerWindow", "ClassicalGap"):
        (generated / (name+".lean")).write_bytes((critical / (name+".lean")).read_bytes())
    for name, entry in plan["modules"].items():
        path = generated / (name+".lean")
        if sha256(path.read_bytes()).hexdigest() != entry["hash"]:
            raise ValueError("composed source differs: " + name)
        blocked = [dependency for dependency in entry["deps"] if dependency not in ok]
        if blocked:
            ledger["modules"].append({"name": name, "blocked_by": blocked})
            save()
            continue
        if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b", remove_comments(path.read_text())):
            raise ValueError("unexpected proof directive in " + name)
        strict = name in {"ExponentPairs", "Normalized", "AllScales", "IntegerWindow", "ClassicalGap"}
        log = compile_source(name, path, generated, strict)
        if name in ok:
            inspect_axioms(name, log, entry["proofs"])
    ledger["registered_type"] = plan["registered_type"]
    ledger["canonical"] = plan["canonical"]
    ledger["exit"] = 0 if "ClassicalGap" in ok else 1
    save()
    if ledger["exit"]:
        raise RuntimeError("registered five-eighths gap has not been accepted")
    audit = subprocess.run(["lean", "-j1", str(critical / "SourceClosure.lean")], env=env, capture_output=True)
    raw = audit.stdout + audit.stderr
    (results / "source-closure.log").write_bytes(raw)
    rows = [json.loads(line[len(b"W843-CLOSURE "):]) for line in raw.splitlines() if line.startswith(b"W843-CLOSURE ")]
    roots = {"Fleet687.ClassicalGap.registered_gap", "Fleet687.ClassicalGap.registered_mass"}
    summary = {"exit": audit.returncode, "sha256": sha256(raw).hexdigest(), "constants": len(rows),
               "all_roots": roots <= {row["name"] for row in rows},
               "missing_ranges": sum(row["span"] is None for row in rows),
               "opaque_or_theorem_without_value": [row["name"] for row in rows
                   if row["kind"] in ("axiom", "opaque", "theorem") and not row["hasValue"]],
               "scope": "Build audit only. Source ranges alone do not account for parsing or tactic prerequisites."}
    (results / "source-closure-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("Independent source-closure audit", summary["exit"], summary["constants"], flush=True)


if __name__ == "__main__":
    main()
