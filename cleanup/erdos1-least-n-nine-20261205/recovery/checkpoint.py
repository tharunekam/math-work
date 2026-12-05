"""Checkpoint and reassemble the canonical R1 proof using transferable Lean modules."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import replay

CANONICAL = "bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MANIFEST_HASH = "bf4c0125d2bb3d9fadb16f118dc3a5c4be0aa3d7751c5e66a4106edcecf71a51"
REPLAY_HASH = "ee6808d073cb874d2ea593dfbb50bde7bf27143adbec6e5e9af1b29ba12f60bf"
SHARDS = 12
MODULES = Path(".lake/build/lib/lean")
SOURCE = HERE.parent / "source-closure.json"
COMMON = Path("n9-common")
LEAF_OUT = Path("n9-leaves")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def put(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def identity():
    if digest(SOURCE) != MANIFEST_HASH or digest(HERE.parent / "replay.py") != REPLAY_HASH:
        raise ValueError("pinned proof manifest or generator changed")
    if git("rev-parse", "HEAD") != FORMAL:
        raise ValueError("unexpected formal-conjectures commit")
    lean = subprocess.check_output(["lake", "env", "lean", "--version"], text=True).strip()
    if "version 4.33.1," not in lean or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in lean:
        raise ValueError("unexpected Lean binary: " + lean)
    return {"canonical": CANONICAL, "formal": FORMAL, "manifest_sha256": MANIFEST_HASH,
            "generator_sha256": REPLAY_HASH, "lean": lean,
            "recovery_worker": git("-C", str(HERE), "rev-parse", "HEAD")}


def source_rows():
    manifest = json.loads(SOURCE.read_text())
    if manifest["canonical_commit"] != CANONICAL or manifest["root"] != replay.ROOT:
        raise ValueError("unexpected root")
    return manifest["files"]


def export_files(folder, paths):
    checksums = {}
    for path in paths:
        if not path.is_file():
            raise ValueError("missing output " + str(path))
        target = folder / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        checksums[str(path)] = digest(target)
    return checksums


def common_build(canonical, ident):
    if git("-C", str(canonical), "rev-parse", "HEAD") != CANONICAL:
        raise ValueError("unexpected upstream checkout")
    subprocess.run([sys.executable, str(HERE.parent / "replay.py"), str(canonical),
                    str(SOURCE), "--generate-only"], check=True)
    Path("receipts").mkdir(exist_ok=True)
    names = [Path(r["path"]).stem for r in source_rows() if r["path"].startswith("reductions/")]
    for rid in sorted(names, key=lambda s: s.count(".")):
        replay.build("OMAReductions." + replay.reduction_namespace(rid))
    axioms = replay.verified_axioms(replay.build("Assembly"), "N9Assembly.fromCheckedLeaves")
    files = sorted(p for folder in [Path("N9Leaves"), Path("OMAReductions"), MODULES / "OMAReductions",
                                    Path("receipts")] for p in folder.rglob("*") if p.is_file())
    files += [Path("Assembly.lean"), Path("LeastNine.lean"), *sorted(MODULES.glob("Assembly.*"))]
    if len(names) != 84 or len(list(Path("N9Leaves").glob("*.lean"))) != 148:
        raise ValueError("unexpected canonical source count")
    hashes = export_files(COMMON, files)
    for module in [replay.reduction_namespace(n) for n in names]:
        if str(MODULES / "OMAReductions" / (module + ".olean")) not in hashes:
            raise ValueError("missing compiled reduction " + module)
    if str(MODULES / "Assembly.olean") not in hashes:
        raise ValueError("missing conditional assembly")
    put(COMMON / "index.json", {"identity": ident, "sha256": hashes, "conditional_axioms": axioms})


def restore(folder, index, expected):
    if index["identity"] != expected:
        raise ValueError("checkpoint toolchain or source provenance mismatch")
    for name, sha in index["sha256"].items():
        rel = Path(name)
        if rel.is_absolute() or ".." in rel.parts or not rel.parts:
            raise ValueError("invalid module path")
        src = folder / rel
        if not src.is_file() or src.is_symlink() or digest(src) != sha:
            raise ValueError("checkpoint digest mismatch: " + name)
        rel.parent.mkdir(parents=True, exist_ok=True)
        if rel.exists():
            rel.unlink()
        try:
            os.link(src, rel)
        except OSError:
            shutil.copyfile(src, rel)


def leaf_axioms(log, name):
    if re.search(re.escape("'" + name + "'") + r" does not depend on any axioms", log):
        return []
    return replay.verified_axioms(log, name)


def leaf_files(number):
    return list(sorted((MODULES / "N9Leaves").glob(f"Leaf{number}.*")))


def validate_leaf(index, number, row, ident):
    name = f"Leaf{number}"
    source = Path("N9Leaves", name + ".lean")
    module = MODULES / "N9Leaves" / (name + ".olean")
    guard = ("\n#print axioms " + name + ".OMA.solution\n").encode()
    guarded_sha = hashlib.sha256(source.read_bytes() + guard).hexdigest()
    log = str(Path("receipts", "N9Leaves." + name + ".log"))
    if (index.get("theorem") != name + ".OMA.solution" or log not in index["sha256"] or
            index.get("guarded_source_sha256") != guarded_sha or index.get("identity") != ident or
            index.get("index") != number or index.get("upstream") != row or
            index.get("generated_source_sha256") != digest(source) or
            str(module) not in index["sha256"] or not set(index["axioms"]) <= replay.ALLOWED_AXIOMS):
        raise ValueError("invalid provenance for " + name)
    return module


def restore_existing(number, row, ident, copies):
    for folder in copies:
        index_path = folder / "manifest.json"
        if not index_path.is_file():
            continue
        index = json.loads(index_path.read_text())
        validate_leaf(index, number, row, ident)
        restore(folder, index, ident)
        theorem = f"Leaf{number}.OMA.solution"
        log = Path("receipts", f"N9Leaves.Leaf{number}.log").read_text()
        if not log.rstrip().endswith("exit 0") or leaf_axioms(log, theorem) != index["axioms"]:
            raise ValueError("inconsistent leaf checker receipt for " + theorem)
        return index
    return None


def compile_leaf(number, row, ident):
    name = f"Leaf{number}"
    source = Path("N9Leaves", name + ".lean")
    original = source.read_bytes()
    theorem = name + ".OMA.solution"
    try:
        # Shared source inputs are hard-linked on restore. Replacing this file leaves the verified copy untouched.
        guarded = original + ("\n#print axioms " + theorem + "\n").encode()
        source.unlink()
        source.write_bytes(guarded)
        log = replay.build("N9Leaves." + name)
        axioms = leaf_axioms(log, theorem)
    finally:
        source.write_bytes(original)
    out = LEAF_OUT / name
    products = leaf_files(number) + [Path("receipts", "N9Leaves." + name + ".log")]
    hashes = export_files(out, products)
    index = {"identity": ident, "index": number, "upstream": row, "theorem": theorem,
             "generated_source_sha256": digest(source), "guarded_source_sha256": hashlib.sha256(guarded).hexdigest(),
             "axioms": axioms, "sha256": hashes}
    validate_leaf(index, number, row, ident)
    put(out / "manifest.json", index)
    return index


def leaf_shard(shard, ident, rows, previous):
    if not 0 <= shard < SHARDS:
        raise ValueError("invalid shard")
    for number in range(shard, len(rows), SHARDS):
        name = f"Leaf{number}"
        prior = sorted(previous.glob("*/" + name)) if previous else []
        old = restore_existing(number, rows[number], ident, prior)
        if old is None:
            compile_leaf(number, rows[number], ident)
        else:
            hashes = export_files(LEAF_OUT / name, map(Path, old["sha256"]))
            if hashes != old["sha256"]:
                raise ValueError("resumed leaf changed")
            put(LEAF_OUT / name / "manifest.json", old)
            print(name + ": reused checked module", flush=True)


def append_root_audit(rows):
    root = Path("LeastNine.lean")
    body = root.read_text()
    original_hash = digest(root)
    names = [f"Leaf{i}.OMA.solution" for i in range(len(rows))]
    names += ["OMA." + replay.reduction_namespace(Path(r["path"]).stem) + ".main"
              for r in source_rows() if r["path"].startswith("reductions/")]
    command = """
open Lean Elab Command in
elab "#n9_direct " root:ident &" using " ds:ident* : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
  let some (.thmInfo thm) := (← getEnv).find? n | throwError "root theorem missing"
  let used := thm.value.getUsedConstants
  for decl in ds do
    let dep ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
    unless used.contains dep do throwError "missing direct proof dependency {dep}"
  if used.contains `Erdos1.erdos_1.variants.least_N_9 then
    throwError "root directly uses the original conjecture"
  logInfo m!"N9 verified direct constants: {ds.size}"
"""
    root.unlink()
    root.write_text(body + command + "\n#n9_direct N9Assembly.leastNine using " + " ".join(names) + "\n")
    return original_hash, len(names)


def finish(ident, rows, previous):
    records = []
    for n, row in enumerate(rows):
        record = restore_existing(n, row, ident, sorted(previous.glob(f"*/Leaf{n}")))
        if record is None:
            raise ValueError(f"no checked checkpoint for Leaf{n}")
        records.append(record)
    theorem = "N9Assembly.leastNine"
    original_hash, expected_direct = append_root_audit(rows)
    log = replay.build("LeastNine")
    axioms = replay.verified_axioms(log, theorem)
    if expected_direct != 232 or f"N9 verified direct constants: {expected_direct}" not in log:
        raise ValueError("full root dependency audit missing")
    put(Path("receipts/result.json"),
        {"identity": ident, "theorem": theorem, "axioms": axioms, "exit": 0, "leaves": len(rows),
         "reductions": 84, "direct_proof_constants": expected_direct,
         "generated_root_source_sha256": original_hash, "audited_root_source_sha256": digest(Path("LeastNine.lean")),
         "root_olean_sha256": digest(MODULES / "LeastNine.olean"),
         "common_manifest_sha256": digest(COMMON / "index.json"),
         "original_source_credits": "Canonical upstream R1 source tree, original registration PR #2440.",
         "leaf_receipts": records})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="phase", required=True)
    sub.add_parser("common").add_argument("canonical", type=Path)
    leaf = sub.add_parser("leaf")
    leaf.add_argument("shard", type=int)
    leaf.add_argument("previous", type=Path)
    sub.add_parser("finish").add_argument("previous", type=Path)
    args = parser.parse_args()
    ident = identity()
    if args.phase == "common":
        common_build(args.canonical.resolve(), ident)
        return
    restore(COMMON, json.loads((COMMON / "index.json").read_text()), ident)
    rows = [r for r in source_rows() if r["path"].startswith("proofs/")]
    if len(rows) != 148:
        raise ValueError("unexpected leaf count")
    if args.phase == "leaf":
        leaf_shard(args.shard, ident, rows, args.previous)
    else:
        finish(ident, rows, args.previous)


if __name__ == "__main__":
    main()
