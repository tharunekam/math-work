"""Bounded metadata-only transformation of the accepted L8 runtime."""
import ast
import json

BASE = "hosted-lean-pattern-symbolic-prefix-v2"
PACKET = "hosted-lean-pattern-post12-v1"
SOURCE = "c3333-pattern-post12-diagnostic-v1"
KIND = "hosted_pattern_post12"
NAMES = ["PatternBoundsSliceReview", "PatternTransposeSliceReview",
         "PatternNoFixedSliceReview", "PatternFlagsSliceReview"]
SHORT = [["pattern_bounds", "pattern_inside"], ["pattern_transpose"], ["pattern_no_fixed"],
         ["representativeFlags_eq"]]
HASHES = ["2bb50f2dfdc9450197e2878316be2f18dcea328007c0995db2742d6cbc6ba898",
          "c1fcf43bfa5de58d359f69226133fa6f34b3b4238549093d189ae49d9b05676a",
          "6e62bd64e8a8ea991b5a12fded56e037caa3e848e96d6b7440a460d58ad593e5",
          "54343b5e17d7eb1f771c1ada2dbf73d1f3d385fff5cac8d689bdac79d3b26d7a"]
LIMITS = [
    "The four independent Pattern slices reproduce five declarations in diagnostic namespaces. Each imports the previously checked L8 module. This request contributes zero full Pattern theorem credit.",
    "Full bridge V8 failed with a cgroup OOM kill. The saved output contains eleven complete progress markers and a truncated twelfth. It identifies no individual cause. The four slice processes have separate 180-second caps.",
    "The three dependencies and all four slices must compile and all 73 allowed-axiom reports must pass. Partial audit rows remain diagnostics.",
    "The complete original-namespace Pattern module still requires 26 reports and the full bridge request still requires 191. The official target remains open.",
]


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("Unexpected runtime baseline for " + old[:65])
    return text.replace(old, new)


def driver(original, modules):
    values = {
        "MODULE_HASHES": {m["name"]: m["sha256"] for m in modules},
        "MODULE_IMPORTS": {m["name"]: m["imports"] for m in modules},
        "MODULE_SECONDS": dict(zip([m["name"] for m in modules], [480, 300, 180, 180, 180, 180, 180], strict=True)),
        "PACKET_KIND": KIND, "PACKET_REVISION": 1, "THEOREM_COUNT": 73,
        "NEW_THEOREM_COUNT": 5, "DEPENDENCY_THEOREM_COUNT": 68,
    }
    text = original
    for node in ast.parse(original).body:
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in values:
                old = ast.get_source_segment(original, node)
                text = replace_once(text, old + "\n", name + " = " + json.dumps(values.pop(name), indent=4) + "\n")
    if values:
        raise ValueError("Baseline is missing module configuration")
    text = replace_once(text, "the isolated Pattern symbolic lookup prefix v2 request",
                        "the isolated Pattern post-12 diagnostic v1 request")
    text = replace_once(text, "exactly 68 distinct helper theorems", "exactly 73 distinct helper theorems")
    start = text.index('"limitations": [') + len('"limitations": ')
    stop = text.index("]}", start) + 1
    return text[:start] + json.dumps(LIMITS, indent=4) + text[stop:]


def workflow(original):
    text = original.replace(BASE, PACKET)
    anchor = next(line for line in text.splitlines(keepends=True) if "/derived/PatternPrefixLReview.lean" in line)
    return replace_once(text, anchor, anchor + "".join(anchor.replace("PatternPrefixLReview", n) for n in NAMES))
