"""Check the repeated-41 research adapters in a pinned, staged OMA checkout."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

AREA = Path("research/erdos1052/prime41-tail")
PARENT = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1"
REQUIRED = {
    "Alternative41Registered": ["Alternative41Registered.exclusive"],
    "Alternative41RefinementRegistered": ["Alternative41RefinementRegistered.forces_131071"],
    "Repeated41TailDivisorClassesRegistered": ["Repeated41TailDivisorClassesRegistered.restrictions"],
    "Repeated41TailRowsRegistered": ["Repeated41TailRowsRegistered.excludes"],
    "Repeated41TailLowerRegistered": ["Repeated41TailLowerRegistered.lower"],
    "supplier_registered": ["SupplierRegistered.first_supplier"],
}
OPTIONAL = {
    "Repeated41TailPratt": ["Repeated41TailPratt.nodes_sound", "Repeated41TailPratt.row_transfer"],
    "Repeated41TailPrattData": ["Repeated41TailPrattData.nodes_checked", "Repeated41TailPrattData.numbers_checked"],
    "Repeated41TailPrattRegistered": ["Repeated41TailPrattRegistered.stock_lucas"],
    "Repeated41Tail1523": ["Repeated41Tail1523.rows_checked", "Repeated41Tail1523.exponent_lower"],
    "Repeated41Tail1523Registered": ["Repeated41Tail1523Registered.lower"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")

def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")

def discover(evidence):
    sources = {}
    for directory in (evidence, evidence / "lemmas", evidence / AREA, evidence / AREA / "candidates"):
        for file in sorted(directory.glob("*.lean")):
            sources.setdefault(file.stem, []).append(file)
    return sources

def imports(source):
    return [name for line in source.splitlines()
            if (m := re.match(r"^(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", line))
            for name in m[1].split("--", 1)[0].split()]

def extra_pratt_endpoints(name, source):
    namespaces = []
    names = []
    for line in source.splitlines():
        if m := re.match(r"^namespace\s+([\w.]+)\s*$", line):
            namespaces.append(m[1])
        elif m := re.match(r"^end\s+([\w.]+)\s*$", line):
            if namespaces and namespaces[-1] == m[1]:
                namespaces.pop()
        elif m := re.match(r"^(?:protected\s+)?theorem\s+([\w.]+)\b", line):
            names.append(".".join([*namespaces, m[1]]))
    return names

def resolve(evidence, sources, read_pin):
    endpoints = dict(REQUIRED)
    endpoints.update({m: names for m, names in OPTIONAL.items() if m in sources})
    for m in sorted(sources):
        if m.startswith("Repeated41Tail") and "Pratt" in m and m not in endpoints:
            endpoints[m] = extra_pratt_endpoints(m, sources[m][0].read_text())
    order, entries, visiting = [], {}, set()
    def visit(m):
        if m in entries:
            return
        if m in visiting:
            raise ValueError(f"Research import cycle at {m}")
        if m not in sources:
            raise ValueError(f"Missing source module {m}")
        visiting.add(m)
        file, *copies = sources[m]
        raw = file.read_bytes()
        if any(copy.read_bytes() != raw for copy in copies):
            raise ValueError(f"Different files supply {m}: {sources[m]}")
        rel = file.relative_to(evidence).as_posix()
        blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        if blob != read_pin(rel):
            raise ValueError(f"Working-tree source differs from the pinned input: {rel}")
        source = raw.decode()
        if re.search(r"\b(?:theorem|lemma|def|axiom)\s+(?:_root_\.)?OMA\.solution\b", source):
            raise ValueError(f"Research module unexpectedly declares OMA.solution: {rel}")
        owned = []
        for dep in imports(source):
            if dep in sources:
                visit(dep)
                owned.append(dep)
            elif dep not in {"Init", "Std", "Mathlib", PARENT} and not dep.startswith(("Mathlib.", "Init.", "Std.")):
                raise ValueError(f"Missing local or unexpected non-pinned import {dep} in {rel}")
        visiting.remove(m)
        entries[m] = {"path": rel, "git_blob": blob, "sha256": hashlib.sha256(raw).hexdigest(),
                      "imports": imports(source), "research_imports": owned}
        order.append(m)
    for m in endpoints:
        visit(m)
    return {"scope": "partial research adapter compilation", "canonical_module": PARENT,
            "build_order": order, "modules": entries, "audited_endpoints": endpoints}

def record(stage, args, work, env, log_dir, seconds=1200):
    out_path = log_dir / f"{stage}.stdout"
    err_path = log_dir / f"{stage}.stderr"
    timed_out = False
    with out_path.open("w") as out, err_path.open("w") as err:
        try:
            run = subprocess.run(args, cwd=work, env=env, stdout=out, stderr=err, timeout=seconds)
            code = run.returncode
        except subprocess.TimeoutExpired:
            timed_out, code = True, 124
    result = {"command": args, "exit": code, "timed_out": timed_out}
    if code:
        print(f"{stage} exited {code}", flush=True)
        for path in (out_path, err_path):
            print(path.read_text(errors="replace")[-5000:], flush=True)
    return result

def verify(plan, evidence, formal, results):
    objects = formal / "Repeated41IntegrationObjects"
    sources = results / "sources"
    objects.mkdir()
    library_env = subprocess.check_output(["lake", "env", "env", "-0"], cwd=formal)
    env = dict(field.split("=",1) for field in library_env.decode().split("\0") if "=" in field)
    def absolute_paths(value):
        return [str((formal / item).resolve()) for item in value.split(os.pathsep) if item]
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LD_LIBRARY_PATH"):
        if key in env:
            env[key] = os.pathsep.join(absolute_paths(env[key]))
    env["LEAN_PATH"] = os.pathsep.join([str(objects), env["LEAN_PATH"]])
    status = {}
    for m in plan["build_order"]:
        directory = results / "checks" / m
        directory.mkdir(parents=True)
        deps = plan["modules"][m]["research_imports"]
        blocked = [dep for dep in deps if not status[dep]["compiled"]]
        if blocked:
            status[m] = {"compiled": False, "blocked_by": blocked}
            save_json(directory / "status.json", status[m])
            continue
        row = status[m] = {}
        row["compile"] = record("compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                                                "-o", str(objects / (m+".olean")), m+".lean"], sources, env, directory)
        row["compiled"] = row["compile"]["exit"] == 0
        if row["compiled"] and m in plan["audited_endpoints"]:
            obj = objects / (m+".olean")
            row["object_sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest()
            row["kernel"] = record("kernel", ["leanchecker", m], sources, env, directory)
            names = plan["audited_endpoints"][m]
            audit = sources / ("Audit_" + m + ".lean")
            audit.write_text("import " + m + "\n" + "".join("#print axioms _root_."+name+"\n" for name in names))
            row["audit"] = record("audit", ["lean", "-j1", "-DwarningAsError=true", audit.name], sources, env, directory)
            lines = (directory / "audit.stdout").read_text().splitlines()
            reports = {}
            for line in lines:
                match = REPORT.fullmatch(line)
                if match:
                    reports[match[1]] = [a.strip() for a in (match[2] or "").split(",") if a.strip()]
            allowed = (len(lines) == len(names) == len(reports) and set(reports) == set(names)
                       and all(set(values) <= ALLOWED for values in reports.values()))
            row["axioms"] = reports
            row["axioms_allowed"] = allowed
        save_json(directory / "status.json", row)
        print(f"{m}: {row}", flush=True)
    save_json(results / "checks.json", status)
    return all(s["compiled"] and s.get("kernel", {}).get("exit",0)==0 and
               s.get("audit",{}).get("exit",0)==0 and s.get("axioms_allowed",True) for s in status.values())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--formal", type=Path)
    args = parser.parse_args()
    evidence, results = args.evidence.resolve(), args.results.resolve()
    results.mkdir(exist_ok=True, parents=True)
    def git(*a):
        return subprocess.check_output(["git", "-C", str(evidence), *a], text=True).strip()
    plan = resolve(evidence, discover(evidence), lambda f: git("rev-parse", "HEAD:"+f))
    plan["evidence_commit"] = git("rev-parse","HEAD")
    if os.environ.get("GITHUB_SHA") and plan["evidence_commit"] != os.environ["GITHUB_SHA"]:
        raise ValueError("Evidence checkout does not match the triggering commit")
    save_json(results / "manifest.json", plan)
    inputs = results / "sources"
    inputs.mkdir(exist_ok=True)
    for m in plan["build_order"]:
        shutil.copyfile(evidence / plan["modules"][m]["path"], inputs / (m+".lean"))
    print(f"{len(plan['modules'])} source modules, {len(plan['audited_endpoints'])} endpoint modules", flush=True)
    if args.formal and not verify(plan, evidence, args.formal.resolve(), results):
        raise SystemExit(1)

if __name__ == "__main__":
    main()
