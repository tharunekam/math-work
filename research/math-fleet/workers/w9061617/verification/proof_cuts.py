"""Replay W9061617's declaration and source-byte audit from W843's two archives.

Run python proof_cuts.py full-sources.zip object-analysis.zip. Both archives live
under research/math-fleet/workers/w843/verification at 0b5f68aaeff06978d7cfd58ebc235d9aaaed727c.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import sys
from zipfile import ZipFile

def nonspace_counts(text):
    depth = 0
    quoted = escaped = False
    sizes = []
    for line in text.splitlines(keepends=True):
        n = i = 0
        while i < len(line):
            char = line[i]
            token = line[i:i+2]
            if depth:
                if token in ("/-", "-/"):
                    depth += 1 if token == "/-" else -1
                    i += 2
                    continue
            elif quoted:
                if escaped:
                    escaped = False
                elif char == "\\":
                    escaped = True
                elif char == '"':
                    quoted = False
                if not char.isspace():
                    n += len(char.encode())
            elif token == "--":
                break
            elif token == "/-":
                depth = 1
                i += 2
                continue
            else:
                if char == '"':
                    quoted = True
                if not char.isspace():
                    n += len(char.encode())
            i += 1
        sizes.append(n)
    assert depth == 0 and not quoted
    return sizes

def measure(report, cuts, line_cost, dependencies):
    eligible = set(report["kept_names"])
    todo = [report["root"]]
    seen = set()
    while todo:
        name = todo.pop()
        if name in cuts or name in seen or name not in eligible:
            continue
        seen.add(name)
        todo.extend(dependencies[name])
    selected = defaultdict(set)
    for name in seen:
        span = report["resolved_spans"].get(name)
        if span:
            start, _, end, _ = span["span"]
            selected[span["module"]].update(range(start - 1, end))
    raw = stripped = 0
    for mod, lines in selected.items():
        a, b = line_cost[mod]
        raw += sum(a[i] for i in lines)
        stripped += sum(b[i] for i in lines)
    return {"symbols": len(seen), "source_bytes": raw, "nonspace_noncomment_bytes": stripped}

def main():
    source_file, object_file = map(Path, sys.argv[1:])
    assert sha256(source_file.read_bytes()).hexdigest() == "0e9265de9bd3d4e91ae9e00b7a43b789e40bf489f590f064047bb701025b6633"
    line_cost = {}
    with ZipFile(source_file) as source:
        for f in source.namelist():
            if f.endswith(".lean"):
                content = source.read(f).decode()
                mod = f[:-5].replace("/", ".")
                line_cost[mod] = ([len(s.encode()) for s in content.splitlines(keepends=True)],
                                  nonspace_counts(content))
    with ZipFile(object_file) as archive:
        dependencies = defaultdict(set)
        for row in json.loads(archive.read("analysis/declarations.json")):
            dependencies[row["name"]].update(row["dependencies"])
        cuts = ["Fleet687.ClassicalPairs.titchmarsh_log_sums", "Fleet687.ClassicalPairs.normalized_log_sum",
                "Fleet687.ClassicalPairs.all_scales", "É.w843_critical_33_200", "É.w843_density_exact",
                "Fleet687.ClassicalPairs.first_pair", "Fleet687.ClassicalPairs.complementary_pair"]
        result = {}
        for kind in ["gap", "mass"]:
            report = json.loads(archive.read(f"analysis/closure-{kind}.json"))
            baseline = measure(report, set(), line_cost, dependencies)
            assert baseline["source_bytes"] == report["raw_declaration_line_bytes"]
            assert baseline["symbols"] == report["visited"]
            result[kind] = {"baseline": baseline, "cuts": {}}
            for term in cuts:
                assert term in report["kept_names"]
                result[kind]["cuts"][term] = measure(report, {term}, line_cost, dependencies)
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
