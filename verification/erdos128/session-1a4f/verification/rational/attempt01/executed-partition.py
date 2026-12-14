"""Replay only finished D0 conditional leaves, preserving every seed region.

This is a progress checker, never a Lean or whole-problem proof verdict.
The original exact leaf algebra is byte-for-byte unchanged. Its traversal is
extended only to skip explicitly validated OPEN nodes. A complete packet must
still pass the unmodified original check.py before any full rational claim.
"""
from __future__ import annotations

import argparse
import ast
import collections
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path
import sys
import types

HERE = Path(__file__).resolve().parent
CHECKER_SHA256 = "7886d71fc63f22ffa362ef4e2d4b7b68960c57791c5562d4ed886474143f41ff"
VERIFY_SHA256 = "999f143e0da191a362ced91f11a8b7e061bd3021fb5f05aefcd4da1b455fb9cd"
SEED_SHA256 = "d3afdb10d42d63e2cf24b5387697ef7cf86dfcceb37f1a32577a4c2f4506b1e4"
ORIENTATION = [[8, 9], [8, 11], [8, 12]]
OPEN_REASONS = {"needs_refinement", "budget", "unverified_infeasibility", "not_selected"}
N = 14


def need(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate JSON object key")
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def fraction(value):
    need(isinstance(value, str), "rational values must be strings")
    return F(value)


def integer(value):
    return type(value) is int


def dual_shape(dual):
    need(isinstance(dual, list), "dual list")
    for term in dual:
        need(isinstance(term, list) and len(term) == 2 and integer(term[0]), "dual term")
        fraction(term[1])


def leaf_shape(proof):
    need(isinstance(proof, list) and len(proof) == 2, "rational leaf structure")
    terms, halves = proof
    need(isinstance(terms, list) and isinstance(halves, list), "leaf component lists")
    for term in terms:
        need(isinstance(term, list) and len(term) == 3, "product term structure")
        need(integer(term[0]) and integer(term[1]), "product indices")
        fraction(term[2])
    for half in halves:
        need(isinstance(half, list) and len(half) == 5, "half structure")
        need(integer(half[0]) and integer(half[1]), "half indices")
        fraction(half[2])
        dual_shape(half[3])
        dual_shape(half[4])


def split_shape(node):
    need(len(node) == 5, "split must retain both complementary children")
    normal = node[1]
    need(isinstance(normal, list) and len(normal) == N and all(integer(x) for x in normal),
         "split normal")
    fraction(node[2])


def source_regions(seed):
    regions = []

    def walk(node, path, rows):
        if node[0] == "r":
            regions.append((path, rows))
            return
        need(node[0] == "b", "invalid immutable seed")
        split_shape(node)
        walk(node[3], path + "0", rows + [(node[1], node[2])])
        walk(node[4], path + "1", rows + [([-x for x in node[1]], str(-F(node[2])))])

    walk(seed["tree"], "", [])
    need(len(regions) == 172, "seed does not contain every original region")
    return regions


def assemble_cache(cache, seed, alpha):
    regions = source_regions(seed)
    results = {}
    files = []
    for source in sorted(cache.glob("region-*.json")):
        raw = source.read_bytes()
        record = decode(raw)
        need(set(record) == {"index", "path", "alpha", "rows", "result"}, "region fields")
        index = record["index"]
        need(integer(index) and 0 <= index < len(regions), "region index")
        need(source.name == f"region-{index:03}.json", "region filename index")
        path, rows = regions[index]
        need(record["path"] == path and path not in results, "region path identity")
        need(fraction(record["alpha"]) == F(alpha), "region alpha identity")
        need(isinstance(record["rows"], list) and len(record["rows"]) == len(rows), "region row count")
        for supplied, expected in zip(record["rows"], rows):
            need(isinstance(supplied, list) and len(supplied) == 2, "region row structure")
            need(supplied[0] == expected[0] and all(integer(x) for x in supplied[0]), "region normal identity")
            need(fraction(supplied[1]) == F(expected[1]), "region threshold identity")
        results[path] = record["result"]
        files.append({"file": source.name, "sha256": hashlib.sha256(raw).hexdigest(), "path": path})

    def splice(node, path):
        if node[0] == "r":
            return results.get(path, ["open", "not_selected", path])
        return ["b", node[1], node[2], splice(node[3], path + "0"), splice(node[4], path + "1")]

    return {"alpha": alpha, "orientation": ORIENTATION, "tree": splice(seed["tree"], "")}, files


def validate_partition(packet, seed, alpha):
    need(isinstance(packet, dict) and set(packet) == {"alpha", "orientation", "tree"}, "packet fields")
    need(fraction(packet["alpha"]) == F(alpha), "packet alpha")
    need(packet["orientation"] == ORIENTATION, "packet orientation")
    need(all(integer(x) for row in packet["orientation"] for x in row), "orientation integers")
    accepted_paths, open_nodes = [], []
    inherited_regions = []
    counts = collections.Counter()

    def extension(node, path):
        need(isinstance(node, list) and node, "nonempty tree node")
        tag = node[0]
        if tag == "r":
            need(len(node) == 2, "leaf fields")
            leaf_shape(node[1])
            accepted_paths.append(path)
            counts["finished_leaves"] += 1
        elif tag == "open":
            need(len(node) == 3 and node[1] in OPEN_REASONS and node[2] == path, "explicit open region identity")
            open_nodes.append({"path": path, "reason": node[1]})
            counts["open_leaves"] += 1
        elif tag == "b":
            split_shape(node)
            counts["refinement_branches"] += 1
            extension(node[3], path + "0")
            extension(node[4], path + "1")
        else:
            raise ValueError("unknown node tag")

    def preserve(node, old, path):
        need(isinstance(node, list) and node, "nonempty inherited node")
        if old[0] == "r":
            inherited_regions.append(path)
            extension(node, path)
            return
        need(node[0] == "b", "an inherited branch/region was silently dropped")
        split_shape(node)
        need(node[1] == old[1] and fraction(node[2]) == F(old[2]), "inherited partition changed")
        counts["inherited_branches"] += 1
        preserve(node[3], old[3], path + "0")
        preserve(node[4], old[4], path + "1")

    preserve(packet["tree"], seed["tree"], "")
    need(len(inherited_regions) == 172 and counts["inherited_branches"] == 171, "original partition coverage")
    need(counts["finished_leaves"] + counts["open_leaves"] ==
         counts["inherited_branches"] + counts["refinement_branches"] + 1, "full binary coverage")
    return accepted_paths, open_nodes, counts


def load_exact_leaf_checker(checker, alpha):
    raw = checker.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == CHECKER_SHA256, "original checker hash changed")
    need(hashlib.sha256((checker.parent / "verify.py").read_bytes()).hexdigest() == VERIFY_SHA256,
         "original graph source hash changed")
    tree = ast.parse(raw, filename=str(checker))
    outer = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == "verify")
    visitor = next(node for node in outer.body if isinstance(node, ast.FunctionDef) and node.name == "visit")
    conditional = visitor.body[0]
    need(isinstance(conditional, ast.If) and len(conditional.orelse) == 1, "original traversal shape")
    branch = conditional.orelse[0]
    need(isinstance(branch, ast.If) and len(branch.orelse) == 1 and
         isinstance(branch.orelse[0], ast.Raise), "original rejection shape")
    addition = ast.parse('if node[0] == "open":\n    pass\n').body[0]
    addition.orelse = branch.orelse
    branch.orelse = [addition]
    ast.fix_missing_locations(tree)
    module = types.ModuleType("d0_original_checker_with_explicit_open_traversal")
    old_args = sys.argv
    old_verify = sys.modules.pop("verify", None)
    sys.path.insert(0, str(checker.parent))
    sys.argv = [str(checker), "--certificate", "unused.json", "--mask", "16383",
                "--heavy", "0,1,2,3,4,5,6,7", "--alpha", alpha,
                "--order", "8,9", "--order", "8,11", "--order", "8,12"]
    try:
        exec(compile(tree, str(checker), "exec"), module.__dict__)
    finally:
        sys.argv = old_args
        sys.path.pop(0)
        sys.modules.pop("verify", None)
        if old_verify is not None:
            sys.modules["verify"] = old_verify
    module.check_domain()
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--certificate", type=Path)
    source.add_argument("--cache", type=Path)
    parser.add_argument("--checker", type=Path, default=HERE / "check.py")
    parser.add_argument("--seed", type=Path, default=HERE / "alpha-7-18.json.gz")
    parser.add_argument("--alpha", choices=("2/5", "7/18"), default="2/5")
    parser.add_argument("--assembled", type=Path)
    args = parser.parse_args()
    seed_raw = gzip.decompress(args.seed.read_bytes())
    need(hashlib.sha256(seed_raw).hexdigest() == SEED_SHA256, "immutable seed hash changed")
    seed = decode(seed_raw)
    need(seed["alpha"] == "7/18" and seed["orientation"] == ORIENTATION, "seed domain")
    if args.cache:
        packet, source_files = assemble_cache(args.cache, seed, args.alpha)
        raw = json.dumps(packet, separators=(",", ":")).encode()
    else:
        raw = args.certificate.read_bytes()
        packet = decode(raw)
        source_files = [{"file": str(args.certificate), "sha256": hashlib.sha256(raw).hexdigest()}]
    accepted, opened, counts = validate_partition(packet, seed, args.alpha)
    checker = load_exact_leaf_checker(args.checker, args.alpha)
    stats = checker.verify(packet)
    need(len(stats) == len(accepted), "conditional replay/partition count mismatch")
    if args.assembled:
        args.assembled.write_bytes(raw)
    print(json.dumps({
        "status": "CONDITIONAL_LEAVES_REPLAYED_ONLY",
        "whole_problem_proved": False,
        "lean_checked": False,
        "eligible_for_unmodified_full_rational_check": not opened,
        "alpha": args.alpha,
        "checker_source_sha256": CHECKER_SHA256,
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "seed_sha256": SEED_SHA256,
        "packet_sha256": hashlib.sha256(raw).hexdigest(),
        "traversal_change": "Skip only strictly validated explicit open nodes; original leaf algebra unchanged.",
        "counts": dict(counts),
        "conditional_leaves": [dict(path=path, **stat) for path, stat in zip(accepted, stats)],
        "open_regions": opened,
        "source_files": source_files,
    }, indent=2))


if __name__ == "__main__":
    main()
