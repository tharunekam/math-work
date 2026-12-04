"""Extract two occurrence-indexed templates and 20 substitutions from frozen ledgers."""
import argparse
import hashlib
import json
from collections import defaultdict
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEDGER = HERE.parent / "c3333-counter-network-review"
NETWORK_SHA = "80a511b974a30bb6f86a1878036af2cc8e10c41104609c75ebc881ec2701b0ad"
GATES_SHA = "5d3f7906d3111ef4c16cb5a087dbdf523626833ee9c5a5b75b0dd6233cdc187f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pinned(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"source hash mismatch: {path}")
    return raw


def compact(value):
    return json.dumps(value, separators=(",", ":"))


def local_topology(net, gates):
    bound = net["initial_max_id"]
    positions = defaultdict(list)
    for i, literal in enumerate(net["initial_signed_literals"]):
        positions[literal].append(-i - 1)
    graph = []
    for offset, gate in enumerate(gates):
        require(gate["network_index"] == net["network_index"], "gate owner")
        require(gate["gate_index"] == net["gate_index_range_zero_based"][0] + offset, "gate order")
        before = bound + 2 * offset
        require([gate["allocator_before"], gate["sum_output"], gate["carry_output"],
                 gate["allocator_after"]] == [before, before+1, before+2, before+2], "allocator")
        refs = []
        for literal in gate["inputs"]:
            # Negative references address occurrences, even when their DIMACS literals coincide.
            if abs(literal) <= bound:
                refs.append(positions[literal].pop())
            else:
                require(bound < literal <= before, "forward or signed auxiliary")
                refs.append(literal - bound)
        graph.append([gate["input_level"], *refs])
    require(not any(positions.values()), "unused boundary occurrence")
    return {"arity": net["input_occurrences"], "gates": graph,
            "outputs": [v - bound for v in net["output_bits_low_to_high"]]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, default=LEDGER)
    parser.add_argument("--output-dir", type=Path, help="write a new copy; default compares with packet")
    args = parser.parse_args()
    nets = json.loads(pinned(args.ledger / "networks.json", NETWORK_SHA))
    gates = [json.loads(line) for line in pinned(args.ledger / "gates.jsonl", GATES_SHA).splitlines()]
    require(len(nets) == 21 and len(gates) == 1054, "ledger size")
    templates, slots = {}, []
    for net in nets[1:]:
        family = "area" if net["axis"] is None else "axis"
        start, stop = net["gate_index_range_zero_based"]
        graph = local_topology(net, gates[start:stop])
        require(templates.setdefault(family, graph) == graph, f"nonshared topology: {net['label']}")
        first, last_gate = net["gate_clause_rows_inclusive"]
        tail = net["area_mod5_rows_inclusive"] if family == "area" else net["exact_unit_rows_inclusive"]
        require(tail[0] == last_gate + 1, "nonadjacent suffix")
        require(net["exact_target"] == (None if family == "area" else 25), "exact target")
        if family == "area":
            require(net["area_forbidden_values"] == [v for v in range(128) if v % 5 != 1], "residue")
            terminal = {"modulus": 5, "residue": 1}
        else:
            terminal = {"sum": 25, "units": [u for [u] in net["exact_units"]]}
        slots.append({"label": net["label"], "template": family, "boundary": net["initial_signed_literals"],
                      "allocation": [net["initial_max_id"] + 1, net["final_max_id"]],
                      "rows": [first, last_gate, tail[1]], "outputs": net["output_bits_low_to_high"],
                      "terminal": terminal})
    artifacts = {"templates.json": json.dumps(templates, indent=2) + "\n",
                 "slots.jsonl": "".join(compact(slot) + "\n" for slot in slots)}
    for name, content in artifacts.items():
        if args.output_dir is None:
            require((HERE / name).read_bytes() == content.encode(), f"certificate drift: {name}")
        else:
            args.output_dir.mkdir(parents=True, exist_ok=True)
            (args.output_dir / name).write_bytes(content.encode())
    print("Two identical-within-family graphs extracted across all 20 frozen slots.")


if __name__ == "__main__":
    main()
