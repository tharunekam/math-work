#!/usr/bin/env python3
"""Extract one real Row6 subtree and emit state-indexed, compositional Lean checks.

The parser grammar follows the read-only inspect_certificate.py analysis. This
generator independently finds the selected AST inside its named source ancestor
and derives its incoming state. It does not execute or assume any checker guard.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

TOKEN = re.compile(r"\.[UKATO]|c5e2_s\d+|\d+|[\[\](),]")


def parse(text):
    tokens = TOKEN.findall(text)
    pos = 0

    def get():
        nonlocal pos
        value = tokens[pos]
        pos += 1
        return value

    def numbers():
        assert get() == "["
        result = []
        while tokens[pos] != "]":
            result.append(int(get()))
            if tokens[pos] == ",":
                get()
        get()
        return tuple(result)

    def node():
        token = get()
        if token == "(":
            result = node()
            assert get() == ")"
            return result
        if token.startswith("c5e2_s"):
            return ("ref", token)
        if token in (".U", ".T"):
            return (token[1:],)
        if token == ".O":
            return ("O", int(get()))
        if token == ".A":
            return ("A", int(get()), numbers(), node())
        if token == ".K":
            return ("K", numbers(), int(get()), int(get()), node(), node())
        raise ValueError(token)

    result = node()
    assert pos == len(tokens)
    return result


def state_dict(state):
    roots, c, n, d, lower = state
    return dict(roots=list(roots), capacity=c, numerator=n, denominator=d, lower=lower)


def states_for_children(tree, state, z, e):
    roots, c, n, d, lower = state
    if tree[0] == "A":
        return [(tree[3], (roots, c, n, d, tree[1]), "advance")]
    if tree[0] == "K":
        _, selected, used, _exponent, left, right = tree
        next_roots = tuple(r for r in roots if r not in selected)
        if (z ** e + 1) % lower != 0:
            next_roots += (lower,)
        return [
            (left, (next_roots, max(0, c - used), n * (lower + 1), d * lower, lower + 1), "left"),
            (right, (roots, c, n, d, lower + 1), "right"),
        ]
    return []


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def lean_state(state):
    roots, c, n, d, lower = state
    return f"{lean_list(roots)} {c} {n} {d} {lower}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    source, output = args.source_dir.resolve(), args.output_dir.resolve()
    selection = json.loads(args.selection.read_text())
    example = selection["examples"][0]
    z, e, target_N = (selection["params"][field] for field in ("z", "e", "N"))
    assert (z, e, target_N) == (5, 2, 2 ** 43)
    selected = parse(example["cert_lean"])
    ancestor_name = example["named_ancestor"]
    assert ancestor_name == "c5e2_s858"
    ancestor_path = source / "Row6Cert52_v.lean"
    matches = [line for line in ancestor_path.read_text().splitlines()
               if line.startswith(f"def {ancestor_name} : Cert := ")]
    assert len(matches) == 1
    ancestor = parse(matches[0].split(":=", 1)[1])
    whole = (source / "Row6Cert52.lean").read_text()
    assert "def Pc5e2 : Params := ⟨5, 2, 2 ^ 43⟩" in whole
    assert "def cert_c5e2 : Cert := (.A 3 [] c5e2_s858)" in whole

    located = []
    stack = [(ancestor, ((), e, z ** e + 1, z ** e, 3), [])]
    while stack:
        tree, state, path = stack.pop()
        if tree == selected:
            located.append((state, path))
        for child, child_state, edge in states_for_children(tree, state, z, e):
            stack.append((child, child_state, path + [edge]))
    assert len(located) == 1
    initial_state, source_path = located[0]
    assert state_dict(initial_state) == example["check_state"]
    assert source_path == ["right", "advance", "advance"]

    nodes = []

    def visit(tree, state, path):
        children = [visit(child, child_state, path + [edge])
                    for child, child_state, edge in states_for_children(tree, state, z, e)]
        name = f"cert_{len(nodes):03d}"
        nodes.append(dict(name=name, tree=tree, state=state, children=children, path=path))
        return name

    root = visit(selected, initial_state, [])
    assert len(nodes) == example["expanded_size"] == 12
    node_by_name = {row["name"]: row for row in nodes}
    output.mkdir(parents=True, exist_ok=True)
    for name in ("ThmAChecker.lean", "Row6Checker.lean"):
        shutil.copyfile(source / name, output / name)

    data = ["import Row6Checker", "", "namespace Row6.CompositionPilot", "",
            f"def pilotParams : Params := ⟨{z}, {e}, {target_N}⟩", ""]
    for row in nodes:
        tree, children = row["tree"], row["children"]
        if tree[0] in ("U", "T"):
            body = "." + tree[0]
        elif tree[0] == "O":
            body = f".O {tree[1]}"
        elif tree[0] == "A":
            body = f".A {tree[1]} {lean_list(tree[2])} {children[0]}"
        elif tree[0] == "K":
            body = f".K {lean_list(tree[1])} {tree[2]} {tree[3]} {children[0]} {children[1]}"
        else:
            raise ValueError("Selected pilot unexpectedly references an external definition")
        data += [f"def {row['name']} : Cert := {body}", ""]
    data += ["end Row6.CompositionPilot", ""]
    (output / "Row6PilotData.lean").write_text("\n".join(data))

    def theorem(row):
        name, tree, state, children = row["name"], row["tree"], row["state"], row["children"]
        lines = [f"theorem {name}_ok : check pilotParams {name} {lean_state(state)} = true := by"]
        if tree[0] in ("U", "T", "O"):
            lines.append("  decide +kernel")
        else:
            # Rewrite only this node. Child certificate definitions are not in
            # the rewrite list; imported child theorems remain opaque constants.
            lines.append(f"  rw [{name}]")
            if tree[0] == "A":
                lines.append("  apply advance_of_child")
            else:
                lines.append("  apply branch_of_children")
            lines.append("  · decide +kernel")
            for child in children:
                lines.append(f"  · change check pilotParams {child} {lean_state(node_by_name[child]['state'])} = true")
                lines.append(f"    exact {child}_ok")
        return lines + [""]

    child_checks = ["import Row6PilotData", "import Row6Compose", "",
                    "set_option maxRecDepth 4096", "set_option maxHeartbeats 1000000", "",
                    "namespace Row6.CompositionPilot", ""]
    for row in nodes[:-1]:
        child_checks += theorem(row)
    child_checks += ["end Row6.CompositionPilot", ""]
    child_checks += [f"#print axioms Row6.CompositionPilot.{row['name']}_ok" for row in nodes[:-1]]
    child_checks += [""]
    (output / "Row6PilotChildren.lean").write_text("\n".join(child_checks))
    parent = ["import Row6PilotChildren", "", "set_option maxRecDepth 4096",
              "set_option maxHeartbeats 1000000", "", "namespace Row6.CompositionPilot", ""]
    parent += theorem(nodes[-1])
    parent += ["end Row6.CompositionPilot", "", f"#print axioms Row6.CompositionPilot.{root}_ok",
               f"#print Row6.CompositionPilot.{root}_ok", ""]
    (output / "Row6PilotParent.lean").write_text("\n".join(parent))
    provenance = {
        "scope": "Exact twelve-node nested subtree only; no proof of the named ancestor, full certificate, soundness theorem, or root problem",
        "source_record": selection["record"], "selection_sha256": hashlib.sha256(args.selection.read_bytes()).hexdigest(),
        "params": selection["params"], "named_ancestor": ancestor_name,
        "path_within_named_ancestor": source_path,
        "incoming_state_independently_derived": state_dict(initial_state),
        "subtree_AST_matches_original_source": True, "expanded_node_count": len(nodes),
        "source_hashes": {name: hashlib.sha256((source / name).read_bytes()).hexdigest()
                          for name in ("ThmAChecker.lean", "Row6Checker.lean", "Row6Cert52_v.lean", "Row6Cert52.lean")},
        "nodes": [{"name": row["name"], "constructor": row["tree"][0], "state": state_dict(row["state"]),
                   "children": row["children"], "path_within_pilot": row["path"]} for row in nodes],
        "top_theorem": f"Row6.CompositionPilot.{root}_ok",
        "parent_uses_opaque_child_theorems": [f"Row6.CompositionPilot.{child}_ok" for child in nodes[-1]["children"]],
        "states_are_concrete_literals": True, "guards_checked_by_generator": False,
    }
    (output / "pilot.provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(json.dumps({"root": root, "nodes": len(nodes), "source_path": source_path,
                      "incoming_state": state_dict(initial_state)}, indent=2))


if __name__ == "__main__":
    main()
