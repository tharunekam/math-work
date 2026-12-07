"""Replay the finite obstruction in independently checked batches, then join its exact endpoint."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

CHECKER_SHA = "735198188f67c119b36cedec7a2321c580705872a22716bf00e26afa2c31dec0"
CUTOFF = int(os.environ.get("W843_FINITE_CUTOFF", "151"))
SETTINGS = {151: (156, 449, 21, 189), 157: (162, 475, 16, 156)}
END, VALUE, COARSE_CLASSES, FINE_CLASSES = SETTINGS[CUTOFF]
BASE = ("WeightedCover", "Transport", f"Spec{CUTOFF}")
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def save(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")

def inputs(source):
    plan = read(source / "assembly.json")
    modules = (source / "modules.txt").read_text().splitlines()
    audit = read(source / "declarations.json")
    if (not plan["complete_sources"] or len(plan["required_seven"]) != COARSE_CLASSES
            or set(plan["generated_seven"]) != set(plan["required_seven"])
            or len(set(plan["used_eleven"])) != FINE_CLASSES or modules[-1] != f"Exact{CUTOFF}"
            or plan["modules"] != len(modules) or len(modules) != len(set(modules))
            or set(modules) != set(audit) or set(modules) != set(plan["source_sha256"])
            or plan["exports"] != sum(map(len, audit.values()))):
        raise ValueError(f"incomplete or inconsistent cutoff-{CUTOFF} module catalogue")
    for module in modules:
        if not module.isidentifier() or digest(source/(module+".lean")) != plan["source_sha256"][module]:
            raise ValueError("changed generated source " + module)
    return plan, modules, audit

def partition(source, modules, count):
    if count < 1:
        raise ValueError("at least one shard is required")
    leaves = [m for m in modules if re.fullmatch(rf"P{CUTOFF}_[0-9_]+_L[0-9]+", m)]
    if not leaves:
        raise ValueError("no leaf modules found")
    sizes = {m:(source/(m+".lean")).stat().st_size for m in leaves}
    assigned = [[] for _ in range(count)]
    loads = [0] * count
    for module in sorted(leaves, key=lambda m:(-sizes[m],m)):
        i = min(range(count), key=lambda j:(loads[j],j))
        assigned[i].append(module)
        loads[i] += sizes[module]
    return [sorted(batch) for batch in assigned]

def copied_input(source, target, selection, audit):
    target.mkdir(parents=True, exist_ok=True)
    for m in selection:
        shutil.copy2(source/(m+".lean"), target/(m+".lean"))
    (target/"modules.txt").write_text("\n".join(selection)+"\n")
    save(target/"audit.json", {m:audit[m] for m in selection})

def kernel(source, selection, out, checker, audit):
    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    if KERNEL not in version or "version 4.33.1" not in version:
        raise ValueError("wrong native kernel: " + version)
    (out/"kernel.txt").write_text(version+"\n")
    if digest(checker) != CHECKER_SHA:
        raise ValueError("original strict checker differs")
    src = out/"input"
    copied_input(source, src, selection, audit)
    command = [sys.executable, "-I", str(checker.resolve()), str(src), str(out/"objects"),
               str(out/"receipts"), str(src/"audit.json")]
    result = subprocess.run(command)
    save(out/"invocation.json", {"command":command, "exit":result.returncode,
                                 "kernel":version, "checker_sha256":digest(checker)})
    if result.returncode != 0:
        raise SystemExit(result.returncode)
    commands = read(out/"receipts/commands.json")
    expected = {"modules":len(selection),"exit":0,"theorems":sum(len(audit[m]) for m in selection)}
    if read(out/"receipts/success.json") != expected or [r["module"] for r in commands] != selection:
        raise ValueError("original checker returned incomplete command receipts")
    for r in commands:
        m = r["module"]
        obj = out/"objects"/(m+".olean")
        if (r["exit"] != 0 or set(r["axioms"]) != set(audit[m])
                or not all(set(names) <= STANDARD for names in r["axioms"].values())
                or r["source_sha256"] != digest(source/(m+".lean"))
                or obj.stat().st_size <= 0 or digest(obj) != r["olean_sha256"]):
            raise ValueError("incomplete source/object receipt for "+m)
    return commands, expected

def main():
    mode, source_arg, out_arg, checker_arg, count_arg = sys.argv[1:6]
    source, out, checker = map(Path, (source_arg,out_arg,checker_arg))
    count = int(count_arg)
    plan, modules, audit = inputs(source)
    groups = partition(source, modules, count)
    out.mkdir(parents=True, exist_ok=True)
    if mode == "plan":
        if len(groups) != count or any(not batch for batch in groups):
            raise ValueError("the planned batches are incomplete")
        allowed = set(BASE)
        for common in BASE:
            text = (source/(common+".lean")).read_text()
            for dependency in re.findall(r"^import (.+?)$", text, re.MULTILINE):
                if dependency in modules and dependency not in allowed:
                    raise ValueError("a common import depends on a leaf")
        for batch in groups:
            for m in batch:
                own = re.findall(r"^import (.+?)$", (source/(m+".lean")).read_text(), re.MULTILINE)
                if any(dep in modules and dep not in allowed for dep in own):
                    raise ValueError("leaf batch has a cross-batch dependency: "+m)
        save(out/"partition.json", {"source_manifest":digest(source/"assembly.json"),
             "modules":len(modules),"exports":plan["exports"],"leaf_shards":groups,
             "remaining":[m for m in modules if m not in set().union(*map(set,groups),BASE)]})
        print("W843_COMPLETE_INPUT",len(modules),plan["exports"],[len(group) for group in groups])
        return
    if mode == "shard":
        index = int(sys.argv[6])
        if index not in range(count):
            raise ValueError("invalid shard")
        selection = [*BASE, *groups[index]]
        commands, summary = kernel(source, selection, out, checker, audit)
        pack = {p.name:digest(p) for p in (out/"objects").iterdir() if p.is_file()}
        save(out/"verified.json", {"shard":index,"count":count,"source_manifest":digest(source/"assembly.json"),
             "modules":selection,"commands":commands,"summary":summary,"objects":pack})
        print("W843_CHECKED_SHARD",index,summary)
        return
    if mode != "join":
        raise ValueError("expected shard or join")
    shards = Path(sys.argv[6])
    objects = out/"objects"
    objects.mkdir(exist_ok=True)
    recorded = {}
    owners = {}
    for i in range(count):
        folder = shards/("part-"+str(i))
        receipt = read(folder/"verified.json")
        expected = [*BASE,*groups[i]]
        if (receipt["shard"] != i or receipt["count"] != count or receipt["modules"] != expected
                or receipt["source_manifest"] != digest(source/"assembly.json")
                or [r["module"] for r in receipt["commands"]] != expected
                or read(folder/"receipts/commands.json") != receipt["commands"]
                or read(folder/"receipts/success.json") != receipt["summary"]):
            raise ValueError("wrong original shard receipt: "+str(i))
        if set(receipt["objects"]) != {p.name for p in (folder/"objects").iterdir() if p.is_file()}:
            raise ValueError("unexpected or missing object in archive")
        for filename, expected_hash in receipt["objects"].items():
            p = folder/"objects"/filename
            if not p.is_file() or p.stat().st_size <= 0 or digest(p) != expected_hash:
                raise ValueError("damaged shard object "+filename)
            if filename in owners:
                if owners[filename] != expected_hash:
                    raise ValueError("different independently compiled shared import "+filename)
            else:
                try:
                    os.link(p, objects/filename)
                except OSError:
                    shutil.copy2(p, objects/filename)
                owners[filename] = expected_hash
        for r in receipt["commands"]:
            m = r["module"]
            if (r["exit"] or r["source_sha256"] != plan["source_sha256"][m]
                    or r["olean_sha256"] != owners[m+".olean"]
                    or set(r["axioms"]) != set(audit[m])
                    or not all(set(s) <= STANDARD for s in r["axioms"].values())):
                raise ValueError("invalid imported theorem report "+m)
            if m in recorded and m not in BASE:
                raise ValueError("duplicate non-foundation source "+m)
            recorded[m] = r
    remaining = [m for m in modules if m not in recorded]
    commands, summary = kernel(source, remaining, out, checker, audit)
    for r in commands:
        recorded[r["module"]] = r
    if set(recorded) != set(modules) or f"Fleet687.Exact{CUTOFF}.exact_on_interval" not in recorded[f"Exact{CUTOFF}"]["axioms"]:
        raise ValueError("the original catalogue or final theorem is incomplete")
    final = {"canonical_definition":"Erdos687.Y","theorem":f"Fleet687.Exact{CUTOFF}.exact_on_interval",
             "range":[CUTOFF,END],"value":VALUE,"kernel":KERNEL,"stage":"complete_native_kernel",
             "source_manifest":digest(source/"assembly.json"),"modules":len(modules),"exports":plan["exports"],
             "original_shards":count,"join_receipt":summary,
             "lower_and_upper_declarations":recorded[f"Bounds{CUTOFF}"],
             "unconditional_even_obstruction":recorded[f"Even{CUTOFF}"],
             "final_command":recorded[f"Exact{CUTOFF}"]}
    save(out/"complete.json", final)
    print(f"W843_FULL_{CUTOFF}_KERNEL", json.dumps(final))

if __name__ == "__main__":
    main()
