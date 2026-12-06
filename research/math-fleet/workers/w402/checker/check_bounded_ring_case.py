"""Check one marked-cycle exclusion, including its concrete table and exact public shape."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

worker, out = (Path(arg).resolve() for arg in sys.argv[1:3])
tag = sys.argv[3]
out.mkdir(parents=True, exist_ok=True)
case = next(row for row in json.loads((worker / "checker/bounded-ring-modules.json").read_bytes())
            if row["tag"] == tag)
key = "-".join(map(str, [case["order"], *case["marks"]]))
numeric = out / "numeric"
with (out / "numerical-audit.json").open("wb") as log:
    subprocess.run(["node", str(worker / "search/bounded_ring_rows.mjs"), str(numeric), key],
                   stdout=log, check=True)
report, = json.loads((out / "numerical-audit.json").read_bytes())
for name in ("rows", "extensions", "certificate_sha256"):
    if report[name] != case[name]:
        raise ValueError("wrong independently audited finite certificate: " + name)
subprocess.run(["node", str(worker / "search/render_bounded_ring_modules.mjs"),
                str(worker), str(numeric), str(out), tag], check=True)

interfaces = json.loads((worker / "checker/sharp-interfaces.json").read_bytes())
source_order = {}


def include_interface(name):
    if name in source_order:
        return
    row = interfaces[name]
    for dependency in row["imports"]:
        include_interface(dependency)
    (out / (name + ".lean")).write_bytes((worker / row["source"]).read_bytes())
    source_order[name] = (row["sha256"], row["source"].startswith("exact-witnesses/"))


include_interface("ShortenEighteen")
bank = json.loads((out / (tag + ".manifest.json")).read_bytes())
if len(bank) != case["modules"] or bank[-1]["module"] != tag:
    raise ValueError("generated module order or length differs")
for row in bank:
    source_order[row["module"]] = (row["sha256"], True)
compiler = shutil.which("lean")
env = dict(os.environ)
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
version = subprocess.check_output([compiler, "--version"], cwd=out, env=env, text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("unexpected release or kernel commit")

records = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, (digest, strict) in source_order.items():
    source = out / (name + ".lean")
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("unexpected Lean input: " + name)
    exports = re.findall(r"^#print axioms (\S+)", raw.decode("utf8"), re.M)
    if name == tag and exports != ["W402.ShortCycleBound." + tag + ".exclude"]:
        raise ValueError("the final export changed")
    args = [compiler, "-j1"]
    if strict:
        args.append("-DwarningAsError=true")
    args += ["-o", name + ".olean", name + ".lean"]
    start = time.monotonic()
    stdout, stderr = out / (name + ".stdout"), out / (name + ".stderr")
    with stdout.open("wb") as log, stderr.open("wb") as err:
        try:
            status = subprocess.run(args, cwd=out, env=env, stdout=log, stderr=err,
                                    timeout=1800).returncode
        except subprocess.TimeoutExpired:
            status = 124
    text = stdout.read_text("utf8", errors="backslashreplace")
    messages = stderr.read_text("utf8", errors="backslashreplace")
    axioms = {}
    for declaration in exports:
        match = re.search(r"'" + re.escape(declaration) + r"' depends on axioms: \[([^\]]*)\]", text)
        if match:
            axioms[declaration] = [a.strip() for a in match[1].split(",") if a.strip()]
        elif "'" + declaration + "' does not depend on any axioms" in text:
            axioms[declaration] = []
    obj = out / (name + ".olean")
    accepted = status == 0 and obj.is_file() and set(axioms) == set(exports)
    accepted = accepted and all(set(deps) <= allowed for deps in axioms.values())
    record = {"module": name, "source_sha256": digest, "kernel": version, "command": args,
              "source_commit": os.environ.get("GITHUB_SHA"), "exit": status, "accepted": accepted,
              "elapsed_seconds": round(time.monotonic() - start, 3), "axioms": axioms,
              "olean_sha256": hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    records[name] = record
    (out / "receipts.json").write_text(json.dumps(records, indent=2) + "\n")
    print("W402_BOUNDED_RING_KERNEL " + json.dumps(record), flush=True)
    if not accepted:
        print(text, messages, sep="\n", flush=True)
        raise SystemExit(1)

print("W402_BOUNDED_RING_CASE " + json.dumps(case), flush=True)
