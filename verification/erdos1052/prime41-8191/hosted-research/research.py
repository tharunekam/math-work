"""Verify two mathematical strengthenings on pinned canonical imports and emit separate receipts."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
WORK = Path.cwd()
CANON = WORK / "canonical"
FORMAL = WORK / "formal"
OUT = WORK / "result" / "research"
LIB = FORMAL / ".lake/build/lib/lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CASES = ("h1", "h2")
EXTERNAL_ROOTS = {"Init", "Std", "Lean", "Mathlib", "FormalConjectures", "OMAReductions"}
PINS = json.loads((HERE / "pins.json").read_bytes())
FLAGS = ["-j1", "-DElab.async=false", "-DwarningAsError=true"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def git(dirpath, *args):
    return subprocess.check_output(["git", "-C", str(dirpath), *args], text=True).strip()


def staged_source(name, content):
    """Apply the single documented lint repair to the immutable H1 archive member."""
    if name != "PointwiseCanonical":
        return content
    demand(sha(content) == "ed7d43e360aedbb966748bec5010b79188c919893f48891f0deb269c1099d1ab",
           "unexpected original PointwiseCanonical source")
    source = content.decode("utf-8")
    imports = list(re.finditer(
        r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+[^\r\n]+\r?\n",
        source, re.M,
    ))
    demand(bool(imports), "PointwiseCanonical import header unavailable")
    offset = imports[-1].end()
    documentation = "\n/-! # Pointwise forced factor 8191\n\nCanonical application of the supplier-strengthening argument to the original\nunitary-perfect hypotheses, without the two auxiliary exponent bounds.\n-/\n"
    return (source[:offset] + documentation + source[offset:]).encode("utf-8")


def inventory():
    archive = HERE / "research-sources.zip"
    demand(sha(archive.read_bytes()) == PINS["bundle_sha256"], "source archive digest")
    manifests = {}
    records = {}
    with zipfile.ZipFile(archive) as z:
        for tag in CASES:
            raw = (HERE / (tag + "-sources.json")).read_bytes()
            demand(sha(raw) == PINS["manifest_sha256"][tag], tag + " manifest digest")
            manifest = json.loads(raw)
            manifest_names = [r["name"] for r in manifest["modules"]]
            if tag == "h1":
                demand(len(manifest_names) == 27, "expected twenty-seven H1 modules")
            else:
                forest = manifest["forest_modules"]
                demand(len(forest) == 22, "expected twenty-two verified forest modules")
                demand(manifest_names[:22] == [m["name"] for m in forest], "forest order")
                demand([m["sha256"] for m in manifest["modules"][:22]] == [m["sha256"] for m in forest], "forest digest")
            seen = set()
            for record in manifest["modules"]:
                name = record["name"]
                demand(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) and name not in seen, name)
                content = z.read(name + ".lean")
                demand(sha(content) == record["sha256"], name + " digest")
                imports = re.findall(
                    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z][A-Za-z0-9_.]*)\b",
                    content.decode("utf-8"), re.M,
                )
                local = [module for module in imports if module.split(".", 1)[0] not in EXTERNAL_ROOTS]
                demand(record["imports"] == local and set(local) <= seen, name + " dependency order")
                if name == "PointwiseCanonical":
                    record["original_sha256"] = record["sha256"]
                    record["sha256"] = sha(staged_source(name, content))
                demand(name not in records or records[name] == record, name + " shared definition")
                records[name] = record
                seen.add(name)
            manifests[tag] = manifest
        filenames = [name + ".lean" for name in records]
        demand(sorted(z.namelist()) == sorted(filenames), "unexpected or missing archive member")
    return manifests, records


def run(folder, label, command, timeout=1800):
    """Keep the command, output streams and status even when the command times out."""
    folder.mkdir(parents=True, exist_ok=True)
    t = time.monotonic()
    with (folder / (label + ".stdout")).open("wb") as out, (folder / (label + ".stderr")).open("wb") as err:
        inv = ["/usr/bin/timeout", "--kill-after=20s", str(timeout), *command]
        result = subprocess.run(inv, cwd=FORMAL, stdout=out, stderr=err, check=False)
    record = {"argv": inv, "cwd": str(FORMAL), "exit":result.returncode, "seconds":round(time.monotonic()-t,2),
              "stdout": label+".stdout", "stderr":label+".stderr"}
    write(folder / (label + ".json"), record)
    if result.returncode:
        for channel in ("stdout", "stderr"):
            stream=(folder / (label+"."+channel)).read_text(encoding="utf-8",errors="replace")
            if stream.strip():
                print(f"{folder.name}/{label}.{channel}:\n{stream[:18000]}",flush=True)
    demand(result.returncode == 0, f"{label} exit {result.returncode}; see {folder}")
    return record


def warm():
    manifests, records = inventory()
    demand(git(CANON, "rev-parse", "HEAD") == PINS["canonical_commit"], "canonical revision")
    for p, oid in PINS["ancestors"].items():
        demand(git(CANON, "rev-parse", "HEAD:" + p) == oid and git(CANON, "hash-object", p) == oid, p)
    warm_driver = WORK / "harness/verification/erdos1052/four-registered-stock/run.py"
    demand(sha(warm_driver.read_bytes()) == PINS["stock_driver_sha256"], "warm recipe digest")
    spec = importlib.util.spec_from_file_location("official_warm", warm_driver)
    recipe = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(recipe)
    recipe.BASE = PINS["canonical_commit"]
    recipe.warm()
    for m, field in ((FORMAL, "formal_commit"), (FORMAL/".lake/packages/mathlib", "mathlib_commit")):
        demand(git(m,"rev-parse","HEAD") == PINS[field], field)
    warm_dir = OUT / "common"
    parent = PINS["ancestor_module"]
    run(warm_dir,"stage",["lean","--run",str(CANON/"tools/oma_stage.lean"),str(CANON),parent,"--git"],180)
    run(warm_dir,"registered-ancestor",["lake","build",parent],1800)
    checked = {}
    for p, oid in PINS["ancestors"].items():
        name = "R_" + Path(p).stem.replace(".", "_")
        source = FORMAL / "OMAReductions" / (name + ".lean")
        object_path = LIB / "OMAReductions" / (name + ".olean")
        demand(source.read_bytes() == (CANON/p).read_bytes(), name + " staged source")
        checked[name] = {"path":p,"git_blob":oid,"source_sha256":sha(source.read_bytes()),"object_sha256":sha(object_path.read_bytes())}
    with zipfile.ZipFile(HERE / "research-sources.zip") as z:
        for name in records:
            source = FORMAL / (name + ".lean")
            demand(not source.exists(), "research module conflicts with checkout: " + str(source))
            source.write_bytes(staged_source(name, z.read(name+".lean")))
            demand(sha(source.read_bytes()) == records[name]["sha256"], name + " staged digest")
            if name == "PointwiseCanonical":
                (warm_dir / "PointwiseCanonical.repaired.lean").write_bytes(source.read_bytes())
    write(warm_dir/"bindings.json",{"pins":PINS,"ancestors":checked,"cases":list(manifests),"modules":len(records),
                                  "documentation_repair":records["PointwiseCanonical"]})


def audit_output(data, target):
    messages = [json.loads(line) for line in data.splitlines() if line.strip()]
    demand(len(messages) == 1 and messages[0].get("severity") == "information", "unexpected audit output")
    value = messages[0]["data"].strip()
    prefix = "'" + target + "'"
    if value == prefix + " does not depend on any axioms":
        axioms = []
    else:
        match = re.fullmatch(re.escape(prefix) + r" depends on axioms:\s*\[([^\]]*)\]", value, re.S)
        demand(match is not None, "missing explicit target audit")
        axioms = [a.strip() for a in match.group(1).split(",") if a.strip()]
    demand(set(axioms) <= ALLOWED, "axioms outside the allowlist: " + str(axioms))
    return axioms


def build_module(record, case_dir, tag):
    name = record["name"]
    obj = LIB / (name + ".olean")
    source = FORMAL / (name + ".lean")
    demand(sha(source.read_bytes()) == record["sha256"], name + " input changed")
    here = case_dir / "modules" / name
    shared = OUT / "checked" / (name+".json")
    if shared.exists():
        entry = json.loads(shared.read_bytes())
        demand(entry["source_sha256"] == record["sha256"], name + " cached source")
        demand(all(sha((LIB/p).read_bytes()) == h for p,h in entry["objects"].items()), name + " cached objects")
        write(here/"reused.json",entry)
        return
    run(here,"compile",["lake","env","lean",*FLAGS,"-o",str(obj),source.name])
    run(here,"kernel",["lake","env","leanchecker",name])
    outputs = {p.name:sha(p.read_bytes()) for p in (obj,Path(str(obj)+".private"),Path(str(obj)+".server"),LIB/(name+".ir"))
               if p.is_file()}
    demand(obj.name in outputs, name + " missing object")
    write(shared,{"module":name,"verified_in":tag,"source_sha256":record["sha256"],"objects":outputs})


def case(tag):
    cases, _ = inventory()
    manifest = cases[tag]
    case_dir = OUT / tag
    target = manifest["target"]
    checked = []
    verdict = {"target":target,"case":tag,"research_only":True,"accepted":False,"modules_checked":checked}
    try:
        demand((OUT/"common/bindings.json").is_file(),"canonical ancestor build unavailable")
        for record in manifest["modules"]:
            verdict["current_module"] = record["name"]
            build_module(record,case_dir,tag)
            checked.append(record["name"])
            if record["name"] == "Repeated41TenPrimeLower":
                output = (case_dir/"modules"/record["name"]/"compile.stdout").read_text(encoding="utf-8", errors="replace")
                for line in output.splitlines():
                    if "ten_prime_lower" in line and "axiom" in line:
                        print("VERIFIED_NATURAL_THEOREM", line, flush=True)
        probe = FORMAL / ("ResearchAudit" + tag.upper() + ".lean")
        probe.write_text("import " + checked[-1] + "\n\n/-! # Named research endpoint axiom audit -/\n\n#print axioms " + target + "\n", encoding="utf-8")
        (case_dir / probe.name).write_bytes(probe.read_bytes())
        verdict["endpoint_source_sha256"] = manifest["modules"][-1]["sha256"]
        verdict["audit_source_sha256"] = sha(probe.read_bytes())
        run(case_dir,"axiom-audit",["lake","env","lean","--json",*FLAGS,probe.name])
        verdict["axioms"] = audit_output((case_dir/"axiom-audit.stdout").read_text(encoding="utf-8"), target)
        verdict["accepted"] = True
    except Exception as exc:
        verdict["diagnostic"] = f"{type(exc).__name__}: {exc}"
    write(case_dir/"verdict.json",verdict)
    print(json.dumps(verdict), flush=True)
    return 0 if verdict["accepted"] else 1


def summary():
    result = {}
    for tag in CASES:
        file = OUT/tag/"verdict.json"
        result[tag] = json.loads(file.read_bytes()) if file.exists() else {"case":tag,"accepted":False,"diagnostic":"case step did not finish"}
    write(OUT/"summary.json",{"cases":result,"canonical_commit":PINS["canonical_commit"],"research_only":True})
    return 0 if all(v["accepted"] for v in result.values()) else 1


def main():
    args = sys.argv[1:]
    if args == ["inventory"]:
        manifests, records = inventory()
        print(json.dumps({"modules":len(records),"cases":{t:len(m["modules"]) for t,m in manifests.items()}}))
        return 0
    if os.name == "nt":
        shell = 'export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8; exec /usr/bin/python3 -I "$@"'
        return subprocess.call([r"C:\msys64\usr\bin\bash.exe","--noprofile","--norc","-c",
                                shell,"research-check",Path(__file__).resolve().relative_to(WORK).as_posix(),*args])
    if args == ["warm"]:
        warm()
        return 0
    if len(args) == 2 and args[0] == "case" and args[1] in CASES:
        return case(args[1])
    if args == ["summary"]:
        return summary()
    raise ValueError("expected inventory, warm, case h1, case h2, or summary")


if __name__ == "__main__":
    sys.exit(main())
