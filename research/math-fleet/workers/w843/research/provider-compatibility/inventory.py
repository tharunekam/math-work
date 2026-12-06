"""Inventory the immutable provider import graph for both Jacobsthal estimates."""
from collections import Counter
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess
import sys

PROVIDER = "adc7f1241b42e322a6451854ab7e4b4c146bf78a"
ROOTS = {
    "quadratic": "OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound",
    "iterated_log": "OAI.NumberTheory.Jacobsthal.Conclusions.IteratedLogBound",
}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def blob_id(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def strip_comments(source):
    """Remove nested Lean block and line comments, keeping header line boundaries."""
    result = []
    i = depth = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            result.append(" ")
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        else:
            char = source[i]
            result.append(char if not depth or char == "\n" else " ")
            i += 1
    return "".join(result)


def header_imports(data):
    names = []
    for raw in strip_comments(data.decode("utf-8-sig")).splitlines():
        line = raw.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)", line)
        if match is None:
            break
        for word in match[1].split():
            if word in {"all", "public", "meta"}:
                continue
            if not re.fullmatch(r"(?:[\w']+|«[^»]+»)(?:\.(?:[\w']+|«[^»]+»))*", word):
                raise ValueError("unrecognized import token " + word)
            names.append(word)
    return list(dict.fromkeys(names))


def inventory(repo):
    if git(repo, "rev-parse", "HEAD").decode().strip() != PROVIDER:
        raise ValueError("provider checkout differs")
    entries = {}
    for row in git(repo, "ls-tree", "-rz", "HEAD:lean").split(b"\0"):
        if not row:
            continue
        info, raw_path = row.split(b"\t", 1)
        path = raw_path.decode()
        if path.endswith(".lean"):
            name = path[:-5].replace("/", ".")
            if name in entries:
                raise ValueError("ambiguous provider module path " + name)
            entries[name] = (path, info.split()[2].decode())
    modules = {}
    active = set()
    order = []

    def visit(name):
        if name in modules:
            return
        if name in active:
            raise ValueError("import cycle at " + name)
        active.add(name)
        path, blob = entries[name]
        file = repo / "lean" / path
        data = file.read_bytes() if file.is_file() else git(repo, "cat-file", "blob", blob)
        if blob_id(data) != blob:
            raise ValueError("original source bytes differ for " + name)
        imports = header_imports(data)
        for dep in imports:
            if dep in entries:
                visit(dep)
        modules[name] = {
            "path": "lean/" + path, "git_blob": blob,
            "sha256": sha256(data).hexdigest(), "bytes": len(data),
            "imports": imports, "provider_dependencies": [d for d in imports if d in entries],
            "external_imports": [d for d in imports if d not in entries],
        }
        order.append(name)
        active.remove(name)

    families = {}
    for label, root in ROOTS.items():
        visit(root)
        reached = set()

        def mark(name):
            if name in reached:
                return
            reached.add(name)
            for dep in modules[name]["provider_dependencies"]:
                mark(dep)

        mark(root)
        ext = sorted({dep for n in reached for dep in modules[n]["external_imports"]})
        families[label] = {
            "root": root, "provider_modules": len(reached), "provider_bytes": sum(modules[n]["bytes"] for n in reached),
            "external_imports": ext, "external_prefix_counts": dict(Counter(d.split(".")[0] for d in ext)),
            "modules": sorted(reached),
        }
    return {"provider": PROVIDER, "method": "Source-header import closure with each Git blob independently verified",
            "roots": families, "topological_order": order, "modules": modules}


def main():
    repo, output = map(Path, sys.argv[1:])
    graph = inventory(repo.resolve())
    output.parent.mkdir(exist_ok=True, parents=True)
    output.write_text(json.dumps(graph, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    summary = {}
    for label, row in graph["roots"].items():
        summary[label] = {k: v for k, v in row.items() if k not in {"modules", "external_imports"}}
    summary["external_nonstandard"] = sorted({
        dep for row in graph["roots"].values() for dep in row["external_imports"]
        if dep.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"}
    })
    summary["source_graph_sha256"] = sha256(output.read_bytes()).hexdigest()
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
