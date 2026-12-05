"""Reproduce the published MO 361229 mathematical replacement scenarios from the native receipt."""
from argparse import ArgumentParser
from pathlib import Path
from zipfile import ZipFile
import json
import runpy


def scenario_rows(value, path=()):
    if not isinstance(value, dict):
        return
    if "roots" in value and "cutNames" in value:
        yield ".".join(path), value
        return
    for name, child in value.items():
        yield from scenario_rows(child, (*path, name))


def retained_constants(graph, roots, replacements):
    pending = list(roots)
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited or name in replacements or name not in graph:
            continue
        visited.add(name)
        pending.extend(graph[name]["dependencies"])
    return visited


def measured_ranges(sources, intervals, retained, strip_comments):
    result = {}
    for module, source in sources.items():
        starts = [0]
        for line in source.splitlines(keepends=True):
            starts.append(starts[-1] + len(line))
        keep = sorted(
            (starts[a - 1] + b, starts[c - 1] + d)
            for (a, b, c, d), names in intervals[module].items()
            if names & retained
        )
        if not keep:
            continue
        merged = []
        for begin, end in keep:
            if not (0 <= begin <= end <= len(source)):
                raise ValueError((module, begin, end))
            if merged and begin <= merged[-1][1]:
                merged[-1][1] = max(merged[-1][1], end)
            else:
                merged.append([begin, end])
        texts = (strip_comments(source[a:b]) for a, b in merged)
        thin = conventional = 0
        for text in texts:
            thin += len("".join(text.split()).encode())
            conventional += len(text.encode())
        result[module] = {"thin": thin, "conventional": conventional}
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("scenarios", nargs="+", type=Path)
    args = parser.parse_args()
    helper = runpy.run_path(str(Path(__file__).with_name("prune_affine_source.py")))
    with ZipFile(args.receipt) as receipt:
        graph, sources = helper["extract"](receipt)
    verified = 0
    for filename in args.scenarios:
        for label, row in scenario_rows(json.loads(filename.read_bytes())):
            retained = retained_constants(graph, row["roots"], set(row["cutNames"]))
            intervals, missing = helper["group_ranges"](graph, retained)
            by_module = measured_ranges(sources, intervals, retained, helper["without_comments"])
            calculated = {
                "constants": len(retained),
                "missed": sorted(missing),
                "modules": by_module,
                "thin": sum(m["thin"] for m in by_module.values()),
                "conventional": sum(m["conventional"] for m in by_module.values()),
            }
            for key, expected in calculated.items():
                actual = sorted(row[key]) if key == "missed" else row[key]
                if actual != expected:
                    raise ValueError((filename.name, label, key, actual, expected))
            print(f"{label}: {calculated['constants']} constants, "
                  f"{calculated['thin']} nonlayout bytes, {calculated['conventional']} conventional bytes")
            verified += 1
    if not verified:
        raise ValueError("No scenario rows were supplied")
    print(f"Reproduced {verified} mathematical replacement scenarios")


if __name__ == "__main__":
    main()
