"""Read exact W113 source identities and topological prerequisites without running Lean."""
import argparse
import base64
import hashlib
import json
import lzma
from pathlib import Path
import re
import subprocess

WORKER = "research/math-fleet/workers/w113"


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def directives(source):
    """Strip nested block comments and whole-line comments before reading top-level directives."""
    cleaned = []
    depth = 0
    for line in source.splitlines():
        out = []
        i = 0
        while i < len(line):
            pair = line[i:i+2]
            if pair == "/-":
                depth += 1
                i += 2
            elif depth and pair == "-/":
                depth -= 1
                i += 2
            elif not depth and pair == "--":
                break
            else:
                if not depth:
                    out.append(line[i])
                i += 1
        cleaned.append("".join(out).strip())
    if depth:
        raise ValueError("unclosed Lean block comment")
    imports, theorems = [], []
    for line in cleaned:
        m = re.fullmatch(r"(?:(?:public|private|meta|all)\s+)*import\s+([\w. ]+)", line)
        if m:
            imports.extend(m[1].split())
        m = re.fullmatch(r"#print\s+axioms\s+([\w.]+)", line)
        if m:
            theorems.append(m[1])
    return imports, theorems


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def check_bytes(data, row):
    if (len(data), blob(data), sha256(data)) != (row["bytes"], row["git_blob"], row["sha256"]):
        raise ValueError("exact source differs: " + row["source"])


def audit(registry, worker_at, encoded_bridge, upstream_at=None, runtime=None):
    rows = registry["modules"]
    names = [r["module"] for r in rows]
    if len(names) != len(set(names)) or names[-1] != "RayOriginalMinimum":
        raise ValueError("duplicate module or misplaced final result")
    ext = set(registry["external_imports"])
    generated = set(registry["dynamic_pivots"]["modules"])
    if generated != {f"RayP{i:02}" for i in range(13)}:
        raise ValueError("incomplete original pivot domain")
    seen, imported_ext, seen_generated = set(), set(), set()
    for row in rows:
        name = row["module"]
        code = worker_at(row["source"])
        check_bytes(code, row)
        imports, targets = directives(code.decode("utf-8"))
        if row["source"].split("/")[-1] != name + ".lean" or imports != row["imports"] or targets != row["theorems"]:
            raise ValueError("source directive mismatch: " + name)
        pending = set(imports).difference(seen, ext, generated)
        if pending:
            raise ValueError("unavailable imports: " + str(sorted(pending)))
        ds = generated.intersection(imports)
        if ds and (name != registry["dynamic_pivots"]["before_module"] or ds != generated):
            raise ValueError("unexpected external pivot use")
        if ds and set(registry["dynamic_pivots"]["foundation"]).difference(seen):
            raise ValueError("dynamic pivot prerequisites unavailable at restoration point")
        seen_generated.update(ds)
        imported_ext.update(ext.intersection(imports))
        seen.add(name)
    if seen_generated != generated or imported_ext != ext:
        raise ValueError("unconsumed import")
    reverse_set = {registry["modules"][-1]["module"]}
    for row in reversed(rows):
        if row["module"] in reverse_set:
            reverse_set.update(x for x in row["imports"] if x in seen)
    if seen != reverse_set.union(registry["dynamic_pivots"]["foundation"]):
        raise ValueError("extraneous or missing source in the analytic/dynamic dependency closure")
    bridge = registry["registered_bridge"]
    check_bytes(encoded_bridge, bridge["encoded"])
    clear = lzma.decompress(base64.b64decode(encoded_bridge.strip(), validate=True))
    if len(clear) != bridge["source_bytes"] or sha256(clear) != registry["registered_source_sha256"]:
        raise ValueError("registered H1Bridge source differs")
    if directives(clear.decode())[0] != bridge["imports"]:
        raise ValueError("registered H1Bridge import list differs")
    if upstream_at is not None:
        for row in registry["original_upstream_modules"]:
            check_bytes(upstream_at(row["source"]), row)
    if runtime is not None:
        rr = registry["original_runtime"]
        facts = json.loads((runtime / "support/runtime.json").read_bytes())
        if (facts["upstream"], facts["formal"], facts["mathlib"]) != (rr["upstream_commit"], registry["formal"], registry["mathlib"]) or rr["lean_revision"] not in facts["lean"]:
            raise ValueError("unexpected original runtime")
        if sha_file(runtime / "formal/H1Bridge.lean") != registry["registered_source_sha256"] or sha_file(runtime / "formal/H1Bridge.olean") != registry["registered_object_sha256"]:
            raise ValueError("wrong original H1Bridge source or object in runtime")
        for row in registry["original_upstream_modules"]:
            obj = runtime / row["runtime_path"]
            if obj.stat().st_size != row["olean_bytes"] or sha_file(obj) != row["olean_sha256"]:
                raise ValueError("wrong upstream native object: " + row["module"])
    return {"source_commit": registry["source_commit"], "worker_tree": registry["worker_tree"],
            "static_sources": len(rows), "source_bytes": sum(r["bytes"] for r in rows),
            "printed_theorems": sum(len(r["theorems"]) for r in rows),
            "distinct_external_imports": len(ext), "dynamic_pivots": len(generated),
            "canonical_upstream_sources_checked": 4 if upstream_at is not None else 0,
            "original_native_objects_rehashed": 5 if runtime is not None else 0,
            "result": registry["result"], "scope": "source identity and import order"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("registry", type=Path)
    parser.add_argument("--repo", type=Path, required=True, help="math-work Git repo containing the immutable input commit")
    parser.add_argument("--upstream", type=Path, help="optional repository holding the original upstream commit")
    parser.add_argument("--runtime", type=Path, help="optional restored original runtime with formal/ and support/")
    args = parser.parse_args()
    registry = json.loads(args.registry.read_bytes())
    rev = registry["source_commit"]
    subtree = git(args.repo, "rev-parse", rev + ":" + WORKER).decode().strip()
    if subtree != registry["worker_tree"]:
        raise ValueError("wrong pinned W113 input tree")
    def read(path):
        return git(args.repo, "show", rev + ":" + WORKER + "/" + path)
    upstream = None
    if args.upstream:
        def upstream(path):
            return git(args.upstream, "show", registry["original_runtime"]["upstream_commit"] + ":" + path)
    out = audit(registry, read, read(registry["registered_bridge"]["encoded"]["source"]), upstream, args.runtime)
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
