"""Compare three Erdős 1052 dispatcher traces with witeg4's original exact-rational search.

Run from the math-work checkout, or select it with --repo. Pass the original
even_abundance.py as the positional argument. Successful runs print the receipt.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


ROWS = (18493, 24317, 14629)
MATH_WORK = "fe86e0939c69e5fdb460e2fc42db420736a0ea14"
ORIGINAL_COMMIT = "034fdec6eba2c93598a0d676314e1681242430b4"
ORIGINAL_PATH = "research/erdos1052-cross-suppliers/even_abundance.py"
ORIGINAL_BLOB = "f9c4fa64c56c241d6fecfe2a2e1f8d183879c9a8"
TRACE_PATH = "verification/erdos1052/witeg-forest/direct-dispatch/trace.py"
REFERENCE_PATH = "verification/erdos1052/witeg-six-holes/replay.json"
NATIVE_PATH = "verification/erdos1052/witeg-forest/922-rows/rows.txt"
TRACE_BLOB = "d989caf5aac88db25d00a48f4330f352b8f9d6f1"
REFERENCE_SHA256 = "00320688e86106c9bf246c087ca6a625a72f3d36c7fd45788f55ef4eca33f58e"
NATIVE_SHA256 = "8ead218ec9f803cc43d7b646996745276c904550c8562924b0d5da64063aecdc"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    raw = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def state(lower, tags, numerator, denominator):
    return (lower, tuple(tags), numerator, denominator)


def observe_original(run, source, base):
    # The checked Git blob fixes these statements. Only frames of its recursive
    # search are observed. At entry L is the original bound, before the jump.
    lines = source.read_text().splitlines()
    decisions = {
        lines.index("            tally['lower']+=1;return") + 1: "lower",
        lines.index("            tally['upper']+=1;return") + 1: "upper",
        lines.index("        pool=prod(tags);pairs=candidates(L,tags)") + 1: "children",
    }
    nodes, edges = Counter(), Counter()
    stack = []

    def trace(frame, event, _arg):
        if frame.f_code.co_name != "visit" or frame.f_code.co_filename != str(source):
            return None
        if event == "call":
            args = frame.f_locals
            ratio = args["ratio"]
            key = state(args["L"], args["tags"], ratio.numerator, ratio.denominator)
            if stack:
                edges[(stack[-1], key)] += 1
            stack.append(key)
        elif event == "line" and frame.f_lineno in decisions:
            nodes[(stack[-1], decisions[frame.f_lineno])] += 1
        elif event == "return":
            stack.pop()
        return trace

    old_trace = sys.gettrace()
    sys.settrace(trace)
    try:
        counts = dict(run(base, Z=2**53, limit=10000, lookahead=6, residue_bound=False))
    finally:
        sys.settrace(old_trace)
    require(not stack, "The original recursive traversal did not return to its root")
    return nodes, edges, counts


def compare(base, trace_path, original_path, run, row, native):
    proposed = json.loads(trace_path.read_bytes())
    nodes = proposed["nodes"]
    keys = [state(n["low"], n["tags"], *n["ratio"]) for n in nodes]
    proposed_nodes = Counter((keys[i], n["kind"]) for i, n in enumerate(nodes))
    proposed_edges = Counter(
        (keys[i], keys[child]) for i, n in enumerate(nodes) for child in n.get("children", [])
    )
    actual_nodes, actual_edges, counts = observe_original(run, original_path, base)
    require(actual_nodes == proposed_nodes, f"State or pruning decision differs for {base}")
    require(actual_edges == proposed_edges, f"Child edge differs for {base}")
    require(row["group"] == 0, f"Base {base} is outside the ordinary-mode catalogue")
    require(counts == {k: row[k] for k in ("visited", "lower", "upper")}, f"Catalogue count differs for {base}")
    require([counts["visited"], counts["lower"], counts["upper"], 0] == native, f"Native counts differ for {base}")
    require(sum(actual_nodes.values()) == len(nodes), f"Decision count differs for {base}")
    require(sum(actual_edges.values()) == len(nodes) - 1, f"Tree edge count differs for {base}")
    return {
        "base": base, "visited": counts["visited"], "lower": counts["lower"], "upper": counts["upper"],
        "internal": len(nodes) - counts["lower"] - counts["upper"], "unresolved": 0,
        "matching_child_edges": sum(actual_edges.values()), "all_state_decisions_match": True,
        "all_child_edges_match": True, "slab_tables": len(proposed["slabs"]),
        "capacity_tables": len(proposed["caps"]), "trace_sha256": sha256(trace_path),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="witeg4's original even_abundance.py")
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="math-work checkout (default: current directory)")
    args = parser.parse_args()
    original = args.original.resolve()
    repo = args.repo.resolve()
    tracer, reference, native_output = (repo / p for p in (TRACE_PATH, REFERENCE_PATH, NATIVE_PATH))
    require(git_blob(original) == ORIGINAL_BLOB, "The supplied original source has a different Git blob")
    require(git_blob(tracer) == TRACE_BLOB, "The trace generator has a different Git blob")
    require(sha256(reference) == REFERENCE_SHA256, "The reference catalogue digest differs")
    require(sha256(native_output) == NATIVE_SHA256, "The archived native counts digest differs")
    run = runpy.run_path(str(original))["run"]
    catalog = {row["w"]: row for row in json.loads(reference.read_bytes())["rows"]}
    native = {}
    for line in native_output.read_text().splitlines():
        base, *counts = map(int, line.split())
        native[base] = counts
    with TemporaryDirectory() as tmp:
        results = []
        for base in ROWS:
            trace_path = Path(tmp) / f"trace-{base}.json"
            subprocess.run([sys.executable, str(tracer), str(base), str(trace_path)], check=True, stdout=subprocess.DEVNULL)
            results.append(compare(base, trace_path, original, run, catalog[base], native[base]))
    receipt = {
        "session": "sess-20261209-0448-be24",
        "scope": "Numerical agreement for three ordinary dispatcher trees at exponent 53.",
        "math_work": {
            "commit": MATH_WORK, "trace": {"path": TRACE_PATH, "git_blob": TRACE_BLOB},
            "catalog": {"path": REFERENCE_PATH, "sha256": REFERENCE_SHA256},
            "native_rows": {"path": NATIVE_PATH, "sha256": NATIVE_SHA256},
        },
        "original": {
            "repository": "witeg4/open-math-agents", "commit": ORIGINAL_COMMIT,
            "path": ORIGINAL_PATH, "git_blob": ORIGINAL_BLOB,
            "parameters": {"Z": 2**53, "limit": 10000, "lookahead": 6, "residue_bound": False},
        },
        "reproduction": {
            "working_directory": "A math-work checkout containing the three input files listed above.",
            "retrieve_original": f"curl -fL https://raw.githubusercontent.com/witeg4/open-math-agents/{ORIGINAL_COMMIT}/{ORIGINAL_PATH} -o /tmp/even_abundance.py",
            "run": 'python3 "$NUMERICAL_DIR/replay.py" /tmp/even_abundance.py',
            "NUMERICAL_DIR": "Directory containing this replay.py and its result.json.",
            "trace_commands_in_temporary_directory": [
                f"python3 {TRACE_PATH} {w} $TEMPDIR/trace-{w}.json" for w in ROWS
            ],
            "replay_script_sha256": sha256(Path(__file__)),
        },
        "rows": results,
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
