#!/usr/bin/env python3
"""Parse emitted Lean tables and tree wiring independently of both emitters.

This narrowly recognizes the emitted data grammar and rejects discrepancies.
It is a structural audit, not a substitute for parsing/typechecking in Lean.
"""
from fractions import Fraction as Q
import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ROOT = "E128Session1a4f.Numeric"


def matrix(text):
    assert re.fullmatch(r"[\s,\[\]0-9tab-]+", text)
    return json.loads(text.replace("tab", ""))


def strip_parens(text):
    text = text.strip()
    while text.startswith("("):
        depth = 0
        for i, char in enumerate(text):
            depth += int(char == "(") - int(char == ")")
            if depth == 0:
                break
        if i != len(text) - 1:
            break
        text = text[1:-1].strip()
    return text


def integer(text):
    text = strip_parens(text)
    if text.startswith("-"):
        return -integer(text[1:])
    assert text.isdecimal()
    return int(text)


def parenthesized(text):
    text = text.strip()
    assert text.startswith("(")
    depth = 0
    for i, char in enumerate(text):
        depth += int(char == "(") - int(char == ")")
        if depth == 0:
            return text[1:i], text[i + 1:].strip()
    raise ValueError("unbalanced parentheses")


def normalized(a, b):
    q = Q(b)
    d = q.denominator // math.gcd(q.denominator, 40)
    beta = 40 * d * q
    assert beta.denominator == 1
    return [d * x for x in a], int(beta)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manifest", type=Path, required=True)
    p.add_argument("--integers", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    manifest_raw = args.manifest.read_bytes()
    manifest = json.loads(manifest_raw)
    packet_raw = (REPO / manifest["packet"]["source"]).read_bytes()
    assert hashlib.sha256(packet_raw).hexdigest() == manifest["packet"]["sha256"]
    packet = json.loads(packet_raw)
    assert packet["alpha"] == "2/5" and packet["orientation"] == [[8, 9], [8, 11], [8, 12]]
    sources = {}
    for entry in manifest["modules"]:
        raw = (REPO / entry["source"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        sources[entry["module"]] = raw.decode()
    common = sources[ROOT + ".Common"]
    assert "def graph : Graph := { adj := adjacency, symm := by decide +kernel, diag := by decide +kernel }" in common
    adj = matrix(re.search(r"def adjacency : IMat := (tab \[.*\])", common).group(1))
    sys.path.insert(0, str(HERE.parent / "inputs"))
    from verify import vega_edges
    edges = vega_edges()
    assert adj == [[int(tuple(sorted((i, j))) in edges) for j in range(14)] for i in range(14)]
    base_match = re.search(r"def baseSystem : LinearSystem 22 := \{\s*row := (tab \[.*\])\s+beta := (tab \[.*\]) \}", common)
    base_a, base_b = matrix(base_match.group(1)), matrix(base_match.group(2))
    from mirror import MASKS
    assert base_a == [[-(m >> i & 1) for i in range(14)] for m in MASKS] + [
        [int(i < 8) for i in range(14)]] + [[int(i == 8) - int(i == j) for i in range(14)] for j in [9, 11, 12]]
    assert base_b == [-16] * 18 + [20, 0, 0, 0]
    base = list(zip(base_a, base_b))
    modules = {}

    for namespace, text in sources.items():
        if namespace.endswith(".Common"):
            continue
        assert "namespace " + namespace + "\n" in text
        normal = {m.group(1): matrix(m.group(2)) for m in re.finditer(
            r"^def (normal\d+) : IVec := (tab \[[^\n]+\])$", text, re.M)}
        beta = {m.group(1): int(m.group(2)) for m in re.finditer(
            r"^def (beta\d+) : ℤ := (-?\d+)$", text, re.M)}
        systems = {m.group(1): (int(m.group(2)), m.group(3)) for m in re.finditer(
            r"^def (rootSystem|geSystem\d+|leSystem\d+) : LinearSystem (\d+) := ([^\n]+)$", text, re.M)}
        trees = {m.group(1): (int(m.group(2)), m.group(3)) for m in re.finditer(
            r"^def (tree\d*|tree) : ProofTree (\d+) := ([^\n]+)$", text, re.M)}
        checks = {m.group(1): (m.group(2), m.group(3), m.group(4)) for m in re.finditer(
            r"^theorem (checked\d*|tree_checked) : CheckTree (\w+) graph (\w+) := ([^\n]+)$", text, re.M)}
        duals = {}
        for m in re.finditer(r"^def (leaf\d+_(?:low|high)\d+) : Dual (\d+) := \{ den := (\d+), massCoeff := (-?\d+), terms := (\d+), row := (tab \[[^\n]*?\]), coeff := (tab \[[^\n]*?\]) \}$", text, re.M):
            name, r, den, mass, terms, row, coeff = m.groups()
            row, coeff = matrix(row), matrix(coeff)
            assert len(row) == len(coeff) == int(terms)
            duals[name] = (int(r), dict(den=int(den), massCoeff=int(mass), row=row, coeff=coeff))
        leaves = {}
        for m in re.finditer(r"^def (leaf\d+_data) : Leaf (\d+) := \{\s*den := (\d+)\s*productCount := (\d+)\s*products := tab (\[[^\n]*\])\s*squareCount := 0\s*squares := tab \(\[\] : List SquareTerm\)\s*halfCount := (\d+)\s*halves := tab (\[[^\n]*\]) \}$", text, re.M):
            name, r, den, pc, products, hc, halves = m.groups()
            pp = json.loads(products.replace("⟨", "[").replace("⟩", "]"))
            assert len(pp) == int(pc) and all(len(x) == 3 for x in pp)
            hh = []
            half_matches = list(re.finditer(r"⟨⟨(\d+), (\d+)⟩, (\d+), (leaf\d+_low\d+), (leaf\d+_high\d+)⟩", halves))
            assert len(half_matches) == int(hc)
            assert re.sub(r"[\s,\[\]]", "", re.sub(r"⟨⟨(\d+), (\d+)⟩, (\d+), (leaf\d+_low\d+), (leaf\d+_high\d+)⟩", "", halves)) == ""
            for hm in half_matches:
                mask, pivot, weight, lo, hi = hm.groups()
                assert duals[lo][0] == duals[hi][0] == int(r)
                hh.append(dict(mask=int(mask), pivot=int(pivot), weight=int(weight),
                               low=duals[lo][1], high=duals[hi][1]))
            leaves[name] = (int(r), dict(den=int(den), products=[dict(left=i, right=j, weight=w) for i, j, w in pp],
                                        squares=[], halves=hh))
        assert len(leaves) == text.count(" : Leaf ")
        assert len(duals) == text.count(" : Dual ")
        modules[namespace] = dict(normal=normal, beta=beta, systems=systems, trees=trees, checks=checks, leaves=leaves)

    def qualified(namespace, name):
        if "." in name:
            return ROOT + "." + name
        return namespace + "." + name

    def resolve_system(namespace, name):
        if name == "baseSystem":
            return base
        module = modules[namespace]
        r, body = module["systems"][name]
        if name == "rootSystem":
            def parse(expression):
                expression = strip_parens(expression)
                if expression == "baseSystem":
                    return base
                level = 0
                cut = None
                for i, ch in enumerate(expression):
                    if level == 0 and expression[i:].startswith(".append"):
                        cut = i
                        break
                    level += int(ch == "(") - int(ch == ")")
                assert cut is not None
                prefix = parse(expression[:cut])
                a, rest = parenthesized(expression[cut + len(".append"):])
                b, rest = parenthesized(rest)
                assert not rest
                a = strip_parens(a)
                if a.startswith("fun i => -"):
                    match = re.fullmatch(r"fun i => -\((tab \[[^\n]+\])\) i", a)
                    normal = [-x for x in matrix(match.group(1))]
                else:
                    normal = matrix(a)
                return prefix + [(normal, integer(b))]
            result = parse(body)
        else:
            ge = re.fullmatch(r"(\w+)\.append (normal\d+) (beta\d+)", body)
            le = re.fullmatch(r"(\w+)\.append \(fun i => -(normal\d+) i\) \(-(beta\d+)\)", body)
            assert ge or le
            match = ge or le
            parent, a, b = match.groups()
            sign = 1 if ge else -1
            result = resolve_system(namespace, parent) + [([sign * x for x in module["normal"][a]], sign * module["beta"][b])]
        assert len(result) == r
        return result

    stream = gzip.open(args.integers, "rt")
    visited = set()
    totals = dict(leaves=0, splits=0, products=0, halves=0)

    def proof(name, source_node, path, expected_rows):
        namespace, local = name.rsplit(".", 1)
        module = modules[namespace]
        system, tree_name, body = module["checks"][local]
        assert resolve_system(namespace, system) == expected_rows
        r, tree_body = module["trees"][tree_name]
        while re.fullmatch(r"tree\d+", tree_body):
            r2, tree_body = module["trees"][tree_body]
            assert r == r2
        assert r == len(expected_rows)
        if re.fullmatch(r"checked\d+", body):
            return proof(namespace + "." + body, source_node, path, expected_rows)
        if source_node[0] == "r":
            assert body == "by decide +kernel"
            match = re.fullmatch(r"\.leaf (leaf\d+_data)", tree_body)
            assert match
            key = (namespace, match.group(1))
            assert key not in visited
            visited.add(key)
            rr, actual = module["leaves"][match.group(1)]
            assert rr == r
            integer_data = json.loads(next(stream))
            assert integer_data["path"] == path
            assert actual == integer_data["integer_leaf"]
            assert expected_rows == [(x["row"], x["beta"]) for x in integer_data["integer_rows"]]
            totals["leaves"] += 1
            totals["products"] += len(actual["products"])
            totals["halves"] += len(actual["halves"])
            return
        assert source_node[0] == "b"
        match = re.fullmatch(r"\.split (normal\d+) (beta\d+) ([\w.]+) ([\w.]+)", tree_body)
        assert match
        a_name, b_name, ge_tree, le_tree = match.groups()
        a, b = module["normal"][a_name], module["beta"][b_name]
        assert (a, b) == normalized(source_node[1], source_node[2])
        children = re.fullmatch(r"⟨([\w.]+), ([\w.]+)⟩", body)
        assert children
        for bit, child_check, child_tree in zip([0, 1], children.groups(), [ge_tree, le_tree]):
            full_child = qualified(namespace, child_check)
            cn, cl = full_child.rsplit(".", 1)
            child_checked_tree = modules[cn]["checks"][cl][1]
            assert qualified(cn, child_checked_tree) == qualified(namespace, child_tree)
            signed = (a, b) if bit == 0 else ([-x for x in a], -b)
            proof(full_child, source_node[3 + bit], path + str(bit), expected_rows + [signed])
        totals["splits"] += 1

    proof(ROOT + ".Full.tree_checked", packet["tree"], "", base)
    assert not stream.read()
    assert len(visited) == sum(len(m["leaves"]) for m in modules.values())
    assert totals["leaves"] == manifest["statistics"]["leaves"]
    assert totals["splits"] == totals["leaves"] - 1
    result = dict(status="passed", scope="Independent Lean-source data and exact binary-tree wiring audit; Lean kernel gates remain separate",
                  manifest_sha256=hashlib.sha256(manifest_raw).hexdigest(),
                  packet_sha256=hashlib.sha256(packet_raw).hexdigest(),
                  integer_stream_sha256=hashlib.sha256(args.integers.read_bytes()).hexdigest(),
                  audit_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  modules=len(sources), graph_entries=196, base_rows=22, **totals)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
