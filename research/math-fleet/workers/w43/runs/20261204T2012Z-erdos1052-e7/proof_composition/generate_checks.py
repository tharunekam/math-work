#!/usr/bin/env python3
"""Generate bounded batches of opaque-child Row6 checker proofs.

Input is a postorder JSON certificate with a concrete state for every node.
Python validates the state transitions; Lean proves every guard and composes
the exact original Boolean checker. This program does not prove soundness of
the checker or any mathematical target. Default generation is capped at 64 nodes.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path


def nat(value):
    if isinstance(value, bool):
        raise ValueError("Boolean is not a natural-number input")
    if not isinstance(value, (int, str)) or (isinstance(value, str) and not value.isdecimal()):
        raise ValueError("Natural numbers must be integers or decimal strings")
    result = int(value)
    if result < 0:
        raise ValueError("Negative natural-number input")
    return result


def state(raw):
    return (tuple(nat(x) for x in raw["roots"]),
            *(nat(raw[k]) for k in ("capacity", "numerator", "denominator", "lower")))


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def lean_state(value):
    return f"{lean_list(value[0])} " + " ".join(map(str, value[1:]))


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("input", type=Path)
    args.add_argument("output", type=Path)
    args.add_argument("--batch-size", type=int, default=4)
    args.add_argument("--max-nodes", type=int, default=64)
    options = args.parse_args()
    if not (1 <= options.batch_size <= 64 and 1 <= options.max_nodes <= 4096):
        args.error("Require batch-size 1..64 and max-nodes 1..4096")
    raw = options.input.read_bytes()
    document = json.loads(raw)
    if document["schema"] != "row6-state-tree-v1":
        raise ValueError("Unsupported schema")
    parameters = tuple(nat(document["params"][k]) for k in ("z", "e", "N"))
    z, e, target_N = parameters
    nodes = document["nodes"]
    if not nodes or len(nodes) > options.max_nodes:
        raise ValueError("Node budget exceeded or empty certificate")
    normalized = []
    for i, node in enumerate(nodes):
        if nat(node["id"]) != i:
            raise ValueError("Nodes must have consecutive postorder IDs")
        constructor = node["constructor"]
        current_state = state(node["state"])
        children = tuple(nat(j) for j in node.get("children", []))
        if any(j >= i for j in children):
            raise ValueError("Child IDs must precede their parent")
        roots, capacity, numerator, denominator, lower = current_state
        if constructor in ("U", "T", "O"):
            if children:
                raise ValueError("Terminal node has children")
            arguments = () if constructor != "O" else (nat(node["divisor"]),)
        elif constructor == "A":
            if len(children) != 1:
                raise ValueError("Advance node needs one child")
            upper = nat(node["upper"])
            witnesses = tuple(nat(w) for w in node["witnesses"])
            arguments = (upper, witnesses)
            if normalized[children[0]]["state"] != (roots, capacity, numerator, denominator, upper):
                raise ValueError("Advance child state does not match original checker")
        elif constructor == "K":
            if len(children) != 2:
                raise ValueError("Branch node needs two children")
            selected = tuple(nat(s) for s in node["selected"])
            used, power_two = nat(node["used"]), nat(node["power_two"])
            arguments = (selected, used, power_two)
            next_roots = tuple(r for r in roots if r not in selected)
            seed = z ** e + 1
            remainder = seed % lower if lower else seed  # Nat.mod at zero.
            if remainder != 0:
                next_roots += (lower,)
            left_state = (next_roots, max(0, capacity - used), numerator * (lower + 1),
                          denominator * lower, lower + 1)
            right_state = (roots, capacity, numerator, denominator, lower + 1)
            if normalized[children[0]]["state"] != left_state or normalized[children[1]]["state"] != right_state:
                raise ValueError("Branch child state does not match original checker")
        else:
            raise ValueError("Unknown constructor")
        normalized.append(dict(id=i, constructor=constructor, state=current_state,
                               children=children, arguments=arguments))
    root = nat(document["root"])
    if root != len(nodes) - 1 or normalized[root]["state"] != state(document["entry_state"]):
        raise ValueError("Last node must be the declared root at the declared entry state")
    reached = set()
    stack = [root]
    while stack:
        current = stack.pop()
        if current in reached:
            continue
        reached.add(current)
        stack.extend(normalized[current]["children"])
    if len(reached) != len(nodes):
        raise ValueError("Input contains nodes outside the selected root tree")

    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    input_sha = hashlib.sha256(raw).hexdigest()
    manifest_path = output / "generation.json"
    if manifest_path.exists():
        old = json.loads(manifest_path.read_text())
        if old["input_sha256"] != input_sha or old["batch_size"] != options.batch_size:
            raise ValueError("Output belongs to another input or batch size; choose a fresh directory")
    modules = []
    for first in range(0, len(nodes), options.batch_size):
        number = len(modules)
        module = f"Row6Generated{number:04d}"
        previous = modules[-1] if modules else "Row6ProofComposition"
        lines = [f"import {previous}", "", "set_option maxRecDepth 4096",
                 "set_option maxHeartbeats 1000000", "", "namespace Row6.Generated",
                 "open Row6.ProofComposition", ""]
        if not modules:
            lines += [f"def parameters : Params := ⟨{z}, {e}, {target_N}⟩", ""]
        for row in normalized[first:first + options.batch_size]:
            i, kind, arguments, children = row["id"], row["constructor"], row["arguments"], row["children"]
            name = f"node_{i:06d}"
            if kind in ("U", "T"):
                body = f".{kind}"
            elif kind == "O":
                body = f".O {arguments[0]}"
            elif kind == "A":
                body = f".A {arguments[0]} {lean_list(arguments[1])} node_{children[0]:06d}"
            else:
                body = f".K {lean_list(arguments[0])} {arguments[1]} {arguments[2]} " + " ".join(f"node_{j:06d}" for j in children)
            lines += [f"def {name} : Cert := {body}", "",
                      f"theorem {name}_ok : check parameters {name} {lean_state(row['state'])} = true := by"]
            if kind in ("U", "T", "O"):
                lines.append("  decide +kernel")
            else:
                lines += [f"  rw [{name}]", f"  apply {'advance_of_child' if kind == 'A' else 'branch_of_children'}",
                          "  · decide +kernel"]
                for child in children:
                    lines += [f"  · change check parameters node_{child:06d} {lean_state(normalized[child]['state'])} = true",
                              f"    exact node_{child:06d}_ok"]
            lines += [""]
        lines += ["end Row6.Generated", ""]
        for row in normalized[first:first + options.batch_size]:
            lines.append(f"#print axioms Row6.Generated.node_{row['id']:06d}_ok")
        (output / (module + ".lean")).write_text("\n".join(lines) + "\n")
        modules.append(module)
    final_module = "Row6GeneratedRoot"
    final = [f"import {modules[-1]}", "", "namespace Row6.Generated", "",
             f"theorem root_check : check parameters node_{root:06d} {lean_state(normalized[root]['state'])} = true :=",
             f"  node_{root:06d}_ok", "", "end Row6.Generated", "",
             "#print axioms Row6.Generated.root_check", f"#print Row6.Generated.node_{root:06d}_ok", ""]
    (output / (final_module + ".lean")).write_text("\n".join(final))
    modules.append(final_module)
    manifest = {
        "input_sha256": input_sha, "generator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "schema": document["schema"], "params": dict(zip(("z", "e", "N"), map(str, parameters))),
        "node_count": len(nodes), "node_budget": options.max_nodes, "batch_size": options.batch_size,
        "modules": modules, "module_hashes": {m: hashlib.sha256((output / (m + ".lean")).read_bytes()).hexdigest() for m in modules},
        "states_checked_against_original_transition_equations": True,
        "all_root_nodes_reachable": True, "guards_checked_by_python": False,
        "lean_compilation_performed": False, "root_mathematical_target_proved": False,
        "source_provenance": document.get("source_provenance", {}),
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"nodes": len(nodes), "modules": modules, "input_sha256": input_sha}, indent=2))


if __name__ == "__main__":
    main()
