"""Partition the registered C00 context at declaration boundaries and authenticate its consumers."""
import argparse
import hashlib
import json
import re
from pathlib import Path


CONTEXT = "H1C00Contexts"
SOURCE = "4b11e881e4a95f54ed073324d9a00d1e00ca8988b22f2bf37ba951849f24b0a5"
CERTIFICATE = "40f04251c39dbb46dd39094dd7149817dbe5c2533c3c5381b82d919db3cb8df1"
BASE = b"import H1Bridge\n"
HEADER = (b"\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
          b"namespace W113Vega13.C00\nopen QuadraticCertificate FlatCases\n")
ROOT = b"def t0 := roots 0 true\n"
END = b"end W113Vega13.C00\n\n"
FORM = re.compile(rb"def l(\d+) : Linear 13 := !\[((?:-?1,){12}-?1)\]\n")
EDGE = re.compile(rb"def t(\d+) := AffineClosure\.(positive|negative) t(\d+) l(\d+)\n")
PART_SIZE = 96


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def part_name(index):
    return f"H1C00ContextPart{index:03d}"


def imports(names):
    return "".join(f"import {name}\n" for name in names).encode()


def maximal(indices, reaches):
    indirect = {parent for i in indices for parent in reaches[i]}
    return sorted(set(indices) - indirect)


def partition(source_dir, consumers_dir=None):
    consumers_dir = consumers_dir or source_dir
    registration = json.loads((source_dir / "manifest.json").read_bytes())
    require(registration["original_sha256"] == CERTIFICATE and registration["namespace"] == "W113Vega13.C00",
            "wrong original certificate")
    require(registration["context"] == CONTEXT and registration["file_sha256"][CONTEXT + ".lean"] == SOURCE,
            "wrong registered context")
    original = (source_dir / (CONTEXT + ".lean")).read_bytes()
    require(sha(original) == SOURCE and original.startswith(BASE + HEADER + ROOT) and original.endswith(END),
            "context is not the registered file")
    lines = original[len(BASE + HEADER + ROOT):-len(END)].splitlines(keepends=True)
    require(len(lines) == 3 * 9427, "incomplete refinement tree")
    owners = {0: 0}
    expanded = set()
    reaches, depths, parts, sections = [], [], [], {}
    for start in range(0, len(lines), PART_SIZE * 3):
        i = len(parts)
        needed = set()
        group = lines[start:start + PART_SIZE * 3]
        for offset in range(0, len(group), 3):
            form = FORM.fullmatch(group[offset])
            require(form, f"unexpected separating form at declaration {start + offset}")
            parent = int(form[1])
            require(parent in owners and parent not in expanded, f"unknown or repeated split at node {parent}")
            if owners[parent] != i:
                needed.add(owners[parent])
            expanded.add(parent)
            for side, line in zip((b"positive", b"negative"), group[offset+1:offset+3], strict=True):
                edge = EDGE.fullmatch(line)
                require(edge and edge[2] == side and int(edge[3]) == parent == int(edge[4]), "wrong child dependency")
                child = int(edge[1])
                require(child not in owners, "child declared twice")
                owners[child] = i
        direct = maximal(needed, reaches)
        reaches.append(set(direct).union(*(reaches[j] for j in direct)))
        depths.append(1 + max((depths[j] for j in direct), default=0))
        name = part_name(i)
        imported = [part_name(j) for j in direct] or ["H1Bridge"]
        body = (ROOT if i == 0 else b"") + b"".join(group)
        sections[name] = imports(imported) + HEADER + body + END
        parts.append({"module": name, "imports": imported, "declarations": len(group) + (i == 0),
                      "body_sha256": sha(body), "source_sha256": sha(sections[name])})
    require(set(owners) == set(range(18855)) and len(expanded) == 9427, "incomplete node set")
    roots = maximal(range(len(parts)), reaches)
    require(set(roots).union(*(reaches[j] for j in roots)) == set(range(len(parts))), "unreachable part")
    sections[CONTEXT] = imports([part_name(j) for j in roots])
    terminals = set(owners) - expanded
    consumers = set()
    for name, row in registration["modules"].items():
        source = (consumers_dir / (name + ".lean")).read_bytes()
        require(sha(source) == registration["file_sha256"][name + ".lean"] and
                source.startswith(imports([CONTEXT])), f"changed consumer {name}")
        referenced = set(map(int, re.findall(rb"\bt([0-9]+)\b", source)))
        require(referenced == set(row["leaves"]) and not referenced & consumers, f"incorrect leaf set in {name}")
        consumers.update(referenced)
    entry = (consumers_dir / (registration["entry"] + ".lean")).read_bytes()
    require(sha(entry) == registration["file_sha256"][registration["entry"] + ".lean"] and
            set(re.findall(rb"(?m)^import (\w+)$",entry)) == {s.encode() for s in registration["modules"]},
            "changed root composition")
    require(consumers == terminals and len(consumers) == registration["leaves"] == 9428, "leaf coverage")
    report = {"certificate_sha256": CERTIFICATE, "context_sha256": SOURCE, "context_module": CONTEXT,
              "context_bytes": len(original), "terminal_imports": [part_name(j) for j in roots],
              "terminal_sha256": sha(sections[CONTEXT]), "nodes": len(owners), "separating_forms": len(expanded),
              "leaf_consumer_modules": len(registration["modules"]), "leaves": len(consumers),
              "max_imported_part_depth": max(depths), "parts": parts}
    verify_layout(sections, report, original)
    return sections, report


def verify_layout(sections, report, original):
    require(sha(original) == SOURCE and report["context_sha256"] == SOURCE, "wrong reconstruction anchor")
    seen = {"H1Bridge"}
    bodies = []
    for part in report["parts"]:
        name = part["module"]
        require(name not in seen and set(part["imports"]) <= seen, "invalid import order")
        seen.add(name)
        src = sections[name]
        header = imports(part["imports"]) + HEADER
        require(sha(src) == part["source_sha256"] and src.startswith(header) and src.endswith(END),
                f"changed module or dependencies: {name}")
        body = src[len(header):-len(END)]
        require(sha(body) == part["body_sha256"] and body.count(b"\n") == part["declarations"],
                f"changed declarations: {name}")
        bodies.append(body)
    require(BASE + HEADER + b"".join(bodies) + END == original, "declarations did not reconstruct registered bytes")
    require(sections[CONTEXT] == imports(report["terminal_imports"]) and sha(sections[CONTEXT]) == report["terminal_sha256"],
            "incorrect aggregate imports")


def materialize(source_dir, destination, check_only=False):
    sections, report = partition(source_dir, destination if check_only and
                                 (destination / "H1Cell00.lean").exists() else source_dir)
    if not check_only:
        destination.mkdir(parents=True, exist_ok=True)
        for name, data in sections.items():
            (destination / (name + ".lean")).write_bytes(data)
        (destination / "context-split.json").write_text(json.dumps(report, indent=2) + "\n")
    require(json.loads((destination / "context-split.json").read_bytes()) == report, "changed split manifest")
    for name, data in sections.items():
        require((destination / (name + ".lean")).read_bytes() == data, f"changed output {name}")
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("registered_modules", type=Path)
    cli.add_argument("destination", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    result = materialize(args.registered_modules, args.destination, args.verify)
    print(json.dumps({**{k:v for k,v in result.items() if k not in ("parts","terminal_imports")},
                      "part_count": len(result["parts"]), "terminal_import_count": len(result["terminal_imports"]),
                      "max_declarations": max(p["declarations"] for p in result["parts"])}))
