#!/usr/bin/env python3
"""Replay original sources against an already-built, pinned Formal Conjectures checkout.

Use --plan to verify the frozen sources and print their full import order offline.
Use --formal-project DIR --toolchain DIR --check-ready to inspect the cache.
Use --formal-project DIR --toolchain DIR --output NEW_DIR to compile and audit.
The script calls lean and leanchecker only. It never builds or writes to FC or Mathlib.
"""
import argparse
import datetime as dt
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from stage import blob, git, imports

MANIFEST_HASH = "a498cd9c0bcb7a3654ebdadb422475365a48794c5174b253a22f7c6dfe37430c"
FC_NAME = "FormalConjectures.ErdosProblems.«1052»"
FC_FILE = Path("FormalConjectures/ErdosProblems/1052.lean")
FINALS = {
    "outside": ["UnitaryOutsidePrime53.outside_prime_bounds",
                "UnitaryOutsidePrime53.binary_exponent_lower",
                "UnitaryOutsidePrime53Refined.component_prime_bound"],
    "level18": ["Level18Multiplier.exclusions"],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources_and_order(root, group):
    frozen = root / "manifest.json"
    if digest(frozen) != MANIFEST_HASH:
        raise ValueError("Pinned manifest checksum mismatch")
    m = json.loads(frozen.read_text())
    rows = m["sources"]
    dependencies = {}
    for name, row in rows.items():
        path = root / "sources" / row["path"]
        data = path.read_bytes()
        if (len(data) != row["bytes"] or blob(data) != row["git_blob"] or
                hashlib.sha256(data).hexdigest() != row["sha256"] or imports(data) != row["imports"]):
            raise ValueError("Full original source did not verify: "+name)
        deps = row["imports"]
        for dep in deps:
            if dep not in rows and not (dep == FC_NAME or dep in {"Init","Mathlib"}
                                        or dep.startswith("Mathlib.")):
                raise ValueError("Unresolved original import: "+dep)
        dependencies[name] = sorted(dep for dep in deps if dep in rows)
    selected = set()
    group_names = list(FINALS) if group == "both" else [group]
    def visit(name):
        if name not in selected:
            selected.add(name)
            for dep in dependencies[name]:
                visit(dep)
    for grp in group_names:
        for name in m[grp+"_modules"]:
            visit(name)
    graph = {name: dependencies[name] for name in sorted(selected)}
    return m, list(TopologicalSorter(graph).static_order()), group_names


def prerequisites(fc, toolchain, m):
    if git(fc, "rev-parse", "HEAD").decode().strip() != m["formal_conjectures"]:
        raise ValueError("Unexpected Formal Conjectures revision")
    if blob((fc/FC_FILE).read_bytes()) != m["fc_source_blob"]:
        raise ValueError("FC 1052 source differs from the pinned Git blob")
    native_manifest = json.loads(git(fc, "show", m["formal_conjectures"]+":lake-manifest.json"))
    if (fc/"lake-manifest.json").read_bytes() != git(fc, "show", m["formal_conjectures"]+":lake-manifest.json"):
        raise ValueError("Working Lake manifest differs from its committed version")
    lean = toolchain/"bin"/"lean"
    checker = toolchain/"bin"/"leanchecker"
    if not lean.is_file() or not checker.is_file():
        raise ValueError("Pass the pinned Lean installation directory, containing bin/lean and bin/leanchecker")
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    if m["lean"] not in version:
        raise ValueError("Wrong Lean toolchain: "+version)
    fc_lib = fc/".lake"/"build"/"lib"/"lean"
    libs = [fc_lib]
    pins = {}
    for item in native_manifest["packages"]:
        pkg = fc/native_manifest["packagesDir"]/item["name"]
        revision = git(pkg, "rev-parse", "HEAD").decode().strip()
        if revision != item["rev"]:
            raise ValueError("Package pin mismatch: "+item["name"])
        pins[item["name"]] = revision
        lib = pkg/".lake"/"build"/"lib"/"lean"
        if lib.is_dir():
            libs.append(lib)
    if pins.get("mathlib") != m["mathlib"]:
        raise ValueError("Wrong Mathlib commit")
    needed = [FC_FILE.with_suffix(""), Path("FormalConjecturesUtil"), Path("FormalConjecturesForMathlib")]
    checked = {}
    missing = []
    for relative in needed:
        for extension in (".olean",".trace"):
            name = relative.with_suffix(extension)
            path = fc_lib/name
            if path.is_file() and path.stat().st_size:
                checked[str(name)] = digest(path)
            else:
                missing.append(str(name))
    if missing:
        raise ValueError("Genuine FC cache is incomplete: "+", ".join(missing))
    return lean, checker, libs, version, pins, checked


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--plan", action="store_true")
    ap.add_argument("--check-ready", action="store_true")
    ap.add_argument("--only", choices=["both","level18","outside"], default="both")
    ap.add_argument("--formal-project", type=Path)
    ap.add_argument("--toolchain", type=Path)
    ap.add_argument("--output", type=Path)
    a = ap.parse_args()
    root = Path(__file__).resolve().parent
    m, order, groups = sources_and_order(root, a.only)
    if a.plan:
        print(json.dumps({"manifest_sha256":MANIFEST_HASH,"full_original_modules":order,
              "target_declarations":[n for g in groups for n in FINALS[g]]},indent=2))
        return
    if not a.formal_project or not a.toolchain:
        ap.error("Supply --formal-project and --toolchain")
    fc, tc = a.formal_project.resolve(), a.toolchain.resolve()
    lean, checker, libs, version, pins, checked = prerequisites(fc,tc,m)
    if a.check_ready:
        print("Pinned full FC cache ready")
        return
    if not a.output:
        ap.error("Supply a new --output directory")
    out = a.output.resolve()
    protected = [fc,tc,root/"sources",*[lib.resolve() for lib in libs]]
    if any(out.is_relative_to(p) for p in protected):
        raise ValueError("Choose an output directory outside source trees and dependency caches")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    env.pop("LEAN_SYSROOT",None)
    env.pop("LEAN_SRC_PATH",None)
    env.update(LEAN_PATH=os.pathsep.join(map(str,[out,*libs])),LEAN_NUM_THREADS="1")
    records = []
    now = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
    receipt = {"status":"running","started_utc":now(),"lean":version,
               "manifest_sha256":MANIFEST_HASH,"script_sha256":digest(Path(__file__)),
               "formal_conjectures":m["formal_conjectures"],"fc_source_blob":m["fc_source_blob"],
               "cached_fc_artifacts":checked,"lake_packages":pins,"sources":{n:m["sources"][n] for n in order},
               "checks":records,"output_directory":str(out),"requested_group":a.only}
    def save():
        temp = out/"receipt.pending.json"
        temp.write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+"\n")
        temp.replace(out/"receipt.json")
    def run(args, label):
        cmd = [str(arg) for arg in args]
        destination = out/(label+".log")
        print(now(), label, flush=True)
        with destination.open("w") as log:
            proc = subprocess.run(cmd,cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT)
        entry = {"label":label,"command":cmd,"exit_code":proc.returncode,
                 "log":destination.name,"log_sha256":digest(destination)}
        records.append(entry)
        save()
        if proc.returncode:
            diagnostic = destination.read_text(errors="replace").splitlines()[-15:]
            raise RuntimeError("\n".join([f"{label} exited with {proc.returncode}", *diagnostic]))
        return destination.read_text(errors="replace")
    save()
    try:
        flags = ["-j1","-DElab.async=false","-DwarningAsError=true"]
        for name in order:
            rel = Path(m["sources"][name]["path"])
            src = out/rel
            src.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(root/"sources"/rel,src)
            run([lean,*flags,"-o",rel.with_suffix(".olean"),rel],"compile-"+name)
        decls = [n for g in groups for n in FINALS[g]]
        top = sorted({s.rsplit(".",1)[0] for s in decls})
        (out/"Audit.lean").write_text("".join("import "+s+"\n" for s in top)
                                     +"".join("#print axioms "+d+"\n" for d in decls))
        audit = run([lean,*flags,"Audit.lean"],"audit")
        want = [f"'{d}' depends on axioms: [propext, Classical.choice, Quot.sound]" for d in decls]
        if audit.splitlines() != want:
            raise ValueError("Unexpected public target axiom report: "+audit)
        receipt["axiom_diagnostics"] = audit.splitlines()
        replay = run([checker,"-v",*order],"leanchecker")
        reported = set(replay.splitlines())
        for name in order:
            if "replaying "+name not in reported:
                raise ValueError("Missing kernel replay for "+name)
        receipt["status"] = "passed"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        receipt["finished_utc"] = now()
        save()


if __name__ == "__main__":
    try:
        main()
    except (ValueError,OSError,RuntimeError,subprocess.CalledProcessError) as err:
        print(err,file=sys.stderr)
        sys.exit(1)
