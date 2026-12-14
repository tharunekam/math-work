"""Independent exact matrix verification of the oriented D2 sparse-half search.

Session sess-20261214-0605-46fb. Standard library only; no solver import.
Original graph/certificate method: W9061604 and collaborators, math-work
cab699ae1168696a0bef6ff3be234429737df6b2. The matrix proof architecture follows
session82f0's independent_square_review.py, SHA256
9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af.
This implementation independently constructs D2 and binds its oriented domain.
An exact rational pass is separate from Lean acceptance and symmetry removal.
"""
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as Q
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import time


OWNED = Path(__file__).resolve().parent
SESSION = "sess-20261214-0605-46fb"
LABELS = tuple(range(13)) + (14,)
N = 14
HEAVY = tuple(range(8))
ALPHA = Q(2, 5)
ORIENTATION = [[0, 5]]
ONE = (Q(1),) * N
ZERO = (Q(0),) * N
EYE = tuple(tuple(Q(i == j) for j in range(N)) for i in range(N))
SOURCE_HASHES = {
    "recursive_complete.py": "54db52632c46cde49c7cc4cd5e729f005141def4f8e9fa8ec4dd9228dcfccd30",
    "recursive_sos.py": "795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
    "complete_candidates.py": "c6f49ee0a0f6f31ecacd137bc56384a8d1e5f1e03a157d5febb0a8fb38862189",
    "rlt_search.py": "a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
    "verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
}
NODE_NAME = re.compile(r"(node|leaf)-(\d+)\.json\Z")


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def reject_constant(value):
    raise VerificationError("nonfinite JSON number: " + value)


def read_json(raw):
    try:
        return json.loads(raw, object_pairs_hook=no_duplicate_keys,
                          parse_constant=reject_constant)
    except (UnicodeError, json.JSONDecodeError) as exc:
        raise VerificationError("invalid JSON: " + str(exc)) from exc


def rational(text):
    require(type(text) is str, "rational value must be a string")
    try:
        value = Q(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise VerificationError("invalid rational: " + text) from exc
    require(str(value) == text, "noncanonical rational: " + text)
    return value


def integer(value, message):
    require(type(value) is int, message)
    return value


def graph_edges():
    """Triangular three-color Andrasfai incidence plus Vega attachments.

    This differs from the solver's modular-distance construction. The deleted
    original vertices are y_g=13 and y=15.
    """
    edges = set()

    def add(a, b):
        if a in LABELS and b in LABELS:
            edges.add(tuple(sorted((a, b))))

    colors = ((0, 1, 2), (3, 4, 5), (6, 7))
    xs, ys = (8, 12, 10), (11, 9, 13)
    for j in range(3):
        for k in range(3):
            if j <= k:
                add(j, 3 + k)
    for k in range(3):
        for ell in range(2):
            if k <= ell:
                add(3 + k, 6 + ell)
    for ell in range(2):
        for j in range(3):
            if ell < j:
                add(6 + ell, j)
    for color in range(3):
        for v in colors[color]:
            add(v, xs[color])
            add(v, ys[color])
        for other in range(3):
            if color != other:
                add(xs[color], ys[other])
        add(14, xs[color])
        add(15, ys[color])
    add(14, 15)
    require(len(edges) == 33, "internal D2 edge count")
    return tuple(sorted(edges))


ORIGINAL_EDGES = graph_edges()
EDGES = tuple((LABELS.index(a), LABELS.index(b)) for a, b in ORIGINAL_EDGES)
EDGE_MASKS = tuple((1 << a) | (1 << b) for a, b in EDGES)


def independent(mask):
    return all(mask & edge != edge for edge in EDGE_MASKS)


MAXIMAL = tuple(mask for mask in range(1 << N) if independent(mask)
                and all(mask >> i & 1 or not independent(mask | (1 << i))
                        for i in range(N)))
require(MAXIMAL == (1038, 1052, 1336, 2360, 2416, 2528, 4544, 4615, 4739,
                    4801, 5127, 5376, 8206, 8220, 8711, 8835, 8897, 10296,
                    10352, 10464, 10944), "internal independent-set census")
DOMAIN = {"vertices": list(LABELS), "edges": [list(e) for e in ORIGINAL_EDGES],
          "heavy": list(HEAVY), "alpha": "2/5", "orientation": ORIENTATION}
BINDING = digest(canonical({"domain": DOMAIN, "sources": SOURCE_HASHES}).encode())
require(BINDING == "6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944",
        "internal source/domain binding")


def bits(mask):
    return tuple(Q((mask >> i) & 1) for i in range(N))


def base_rows():
    rows = [(tuple(-x for x in bits(mask)), -ALPHA) for mask in MAXIMAL]
    rows.append((tuple(Q(v in HEAVY) for v in LABELS), Q(1, 2)))
    rows.append((tuple(Q(v == 0) - Q(v == 5) for v in LABELS), Q(0)))
    return rows


def source_snapshots():
    bindings = []
    for name, expected in sorted(SOURCE_HASHES.items()):
        path = OWNED / "source-snapshot" / name
        raw = path.read_bytes()
        require(digest(raw) == expected, "pinned source snapshot changed: " + name)
        bindings.append({"name": name, "sha256": expected, "bytes": len(raw)})
    return bindings


def check_binding(packet, sources_required):
    require(type(packet) is dict, "packet must be an object")
    require(canonical(packet.get("domain")) == canonical(DOMAIN), "D2 domain mismatch")
    require(packet.get("binding") == BINDING, "source/domain binding mismatch")
    require(packet.get("alpha") == "2/5", "alpha mismatch")
    if sources_required or "sources" in packet:
        require(canonical(packet.get("sources")) == canonical(SOURCE_HASHES),
                "source hashes mismatch")


def split_row(value):
    require(type(value) is list and len(value) == 2, "bad split row")
    normal, rhs = value
    require(type(normal) is list and len(normal) == N, "wrong normal dimension")
    require(all(type(x) is int for x in normal), "normal entries must be integers")
    require(any(normal), "zero split normal is not supported")
    return tuple(normal), rational(rhs)


def signed_path(value):
    require(type(value) is list, "path must be a list")
    return tuple(split_row(row) for row in value)


def encoded_path(path):
    return [[list(a), str(b)] for a, b in path]


def lower_bound(rows, target, dual):
    require(type(dual) is list, "capacity dual must be a list")
    coefficients = [Q(0)] * N
    value = Q(0)
    used = set()
    for term in dual:
        require(type(term) is list and len(term) == 2, "malformed capacity dual term")
        k, text = term
        integer(k, "dual index must be an integer")
        require(0 <= k <= len(rows) and k not in used, "invalid/duplicate dual index")
        used.add(k)
        q = rational(text)
        if k == 0:
            row, rhs = ONE, Q(1)
        else:
            require(q >= 0, "negative facet multiplier in capacity dual")
            row, rhs = rows[k - 1]
        value += q * rhs
        for i in range(N):
            coefficients[i] += q * row[i]
    require(all(coefficients[i] <= target[i] for i in range(N)),
            "capacity dual has a negative coordinate slack")
    return value


def subtract_product(matrix, coefficient, a, b):
    """Subtract coefficient*(a*b^T+b*a^T)/2 by exact sparse updates."""
    left = [(i, x) for i, x in enumerate(a) if x]
    right = [(j, y) for j, y in enumerate(b) if y]
    half = coefficient / 2
    for i, x in left:
        for j, y in right:
            amount = half * x * y
            matrix[i][j] -= amount
            matrix[j][i] -= amount


def check_leaf(node, rows, path):
    require(type(node) is list and len(node) == 2 and node[0] in ("r", "q"),
            "invalid leaf constructor")
    payload = node[1]
    require(type(payload) is list and len(payload) == (2 if node[0] == "r" else 3),
            "invalid leaf payload")
    products, halves = payload[:2]
    squares = [] if node[0] == "r" else payload[2]
    require(all(type(x) is list for x in (products, halves, squares)),
            "leaf terms must be lists")
    normals = EYE + tuple(tuple(Q(x) - rhs for x in row) for row, rhs in rows)
    residual = [[Q(1, 25) for _ in range(N)] for _ in range(N)]
    for term in products:
        require(type(term) is list and len(term) == 3, "bad product term")
        i, j, text = term
        integer(i, "product index must be integer")
        integer(j, "product index must be integer")
        require(0 <= i <= j < len(normals), "product index outside cell facets")
        q = rational(text)
        require(q >= 0, "negative product multiplier")
        subtract_product(residual, q, normals[i], normals[j])
    for term in squares:
        require(type(term) is list and len(term) == 2, "bad square term")
        normal, text = term
        require(type(normal) is list and len(normal) == N, "wrong square dimension")
        require(all(type(x) is int for x in normal), "square normal must contain integers")
        q = rational(text)
        require(q >= 0, "negative square multiplier")
        vector = tuple(map(Q, normal))
        subtract_product(residual, q, vector, vector)
    weight = Q(0)
    capacity_slacks = []
    for half in halves:
        require(type(half) is list and len(half) == 5, "bad half term")
        mask, pivot, text, lo, hi = half
        integer(mask, "half mask must be integer")
        integer(pivot, "half pivot must be integer")
        require(0 <= mask < (1 << N), "half mask out of range")
        require(0 <= pivot < N and not (mask >> pivot & 1), "invalid half pivot")
        q = rational(text)
        require(q > 0, "half mixture weight must be positive")
        selected = bits(mask)
        low = lower_bound(rows, tuple(-x for x in selected), lo)
        high = lower_bound(rows, tuple(x + EYE[pivot][i] for i, x in enumerate(selected)), hi)
        require(low >= -Q(1, 2) and high >= Q(1, 2), "half capacity not proved")
        capacity_slacks.extend((low + Q(1, 2), high - Q(1, 2)))
        forms = [EYE[i] if selected[i] else ZERO for i in range(N)]
        forms[pivot] = tuple(Q(1, 2) - x for x in selected)
        require(tuple(sum(form[i] for form in forms) for i in range(N)) ==
                (Q(1, 2),) * N, "half mass identity failed")
        # Both ordered copies of every undirected edge are counted.
        for i, j in EDGES:
            subtract_product(residual, 2 * q, forms[i], forms[j])
        weight += q
    require(weight == 1, "half mixture weights do not sum to one")
    require(all(residual[i][j] == residual[j][i] for i in range(N) for j in range(N)),
            "matrix lost symmetry")
    require(all(x >= 0 for row in residual for x in row), "negative residual matrix entry")
    return {"path_sha256": digest(canonical(encoded_path(path)).encode()),
            "depth": len(path), "leaf_tag": node[0], "products": len(products),
            "halves": len(halves), "squares": len(squares),
            "matrix_entries_checked": N * N,
            "minimum_residual": str(min(x for row in residual for x in row)),
            "minimum_capacity_slack": str(min(capacity_slacks))}


def check_tree(tree, rows, path, leaves):
    require(type(tree) is list and tree, "tree must be a nonempty list")
    if tree[0] != "b":
        leaves.append(check_leaf(tree, rows, path))
        return 0
    require(len(tree) == 5, "branch must have two children")
    a, b = split_row([tree[1], tree[2]])
    positive = (a, b)
    negative = (tuple(-x for x in a), -b)
    left = check_tree(tree[3], rows + [positive], path + (positive,), leaves)
    right = check_tree(tree[4], rows + [negative], path + (negative,), leaves)
    return 1 + left + right


def report_base():
    return {"session_id": SESSION, "kind": "D2_INDEPENDENT_EXACT_FRACTION_MATRIX_REVIEW",
            "domain": DOMAIN, "binding": BINDING, "source_bindings": source_snapshots(),
            "reviewer_sha256": digest(Path(__file__).read_bytes()),
            "maximal_independent_masks": list(MAXIMAL), "undirected_edges": len(EDGES),
            "numeric_solver_acceptance_used": False, "lean_kernel_verdict": False,
            "unoriented_D2_donor_proved": False, "registered_root_proved": False,
            "orientation_discharge_required": True,
            "checked_at_utc": datetime.now(timezone.utc).isoformat()}


def totals(leaves):
    return {"leaves": len(leaves), "products": sum(x["products"] for x in leaves),
            "halves": sum(x["halves"] for x in leaves),
            "capacity_duals": 2 * sum(x["halves"] for x in leaves),
            "squares": sum(x["squares"] for x in leaves),
            "matrix_entries_checked": N * N * len(leaves),
            "leaf_tags": dict(Counter(x["leaf_tag"] for x in leaves)),
            "maximum_checked_depth": max((x["depth"] for x in leaves), default=0)}


def verify_records(records, skipped=None):
    by_path = {}
    identifiers = set()
    for name, record in records:
        check_binding(record, True)
        path = signed_path(record.get("path"))
        depth = integer(record.get("depth"), "depth must be integer")
        node_id = integer(record.get("node"), "node ID must be integer")
        require(depth == len(path) and node_id > 0, "depth/node ID mismatch")
        match = NODE_NAME.fullmatch(name)
        require(match is not None and int(match[2]) == node_id, "record filename/node ID mismatch")
        require(node_id not in identifiers, "duplicate node ID")
        identifiers.add(node_id)
        require(path not in by_path, "duplicate signed path")
        require(("tree" in record) != ("split" in record), "record must have exactly one closure/split")
        require((match[1] == "leaf") == ("tree" in record), "record filename constructor mismatch")
        if "split" in record:
            split_row(record["split"])
        by_path[path] = (name, record)
    require(() in by_path, "root record is missing")
    leaves, frontier, visited = [], [], set()

    def visit(path):
        item = by_path.get(path)
        if item is None:
            frontier.append(encoded_path(path))
            return 0
        require(path not in visited, "same cache node reached twice")
        visited.add(path)
        name, record = item
        if "tree" in record:
            before = len(leaves)
            count = check_tree(record["tree"], base_rows() + list(path), path, leaves)
            for result in leaves[before:]:
                result["record"] = name
            return count
        a, b = split_row(record["split"])
        return 1 + visit(path + ((a, b),)) + visit(path + ((tuple(-x for x in a), -b),))

    splits = visit(())
    require(visited == set(by_path), "orphan/unreachable cache record")
    complete = not frontier and not skipped
    report = report_base()
    report.update(status="complete_oriented_domain_exact_pass" if complete else
                  "partial_exact_pass_with_open_frontier",
                  oriented_domain_covered=complete, cache_records=len(records),
                  split_nodes=splits, open_frontier=frontier, open_frontier_count=len(frontier),
                  skipped_snapshot_inputs=skipped or [], totals=totals(leaves), leaf_details=leaves)
    return report


def verify_packet(packet):
    check_binding(packet, False)
    require(set(packet) in ({"alpha", "orientation", "tree", "domain", "binding"},
                            {"alpha", "orientation", "tree", "domain", "binding", "sources"}),
            "unexpected full-packet fields or conditional assumptions")
    require(canonical(packet["orientation"]) == canonical(ORIENTATION), "orientation mismatch")
    leaves = []
    splits = check_tree(packet["tree"], base_rows(), (), leaves)
    report = report_base()
    report.update(status="complete_oriented_domain_exact_pass", oriented_domain_covered=True,
                  split_nodes=splits, open_frontier=[], open_frontier_count=0,
                  totals=totals(leaves), leaf_details=leaves)
    return report


def owned_output(path):
    require(path.resolve().is_relative_to(OWNED), "output must remain inside the owned verifier directory")
    return path


def freeze(nodes, destination, max_node=None):
    owned_output(destination)
    require(not destination.exists(), "snapshot destination must be new")
    destination.mkdir(parents=True)
    entries, skipped = [], []
    paths = sorted(p for p in nodes.iterdir() if NODE_NAME.fullmatch(p.name))
    for path in paths:
        if max_node is not None and int(NODE_NAME.fullmatch(path.name)[2]) > max_node:
            continue
        try:
            before = path.stat()
            raw = path.read_bytes()
            record = read_json(raw)
            after = path.stat()
            require((before.st_size, before.st_mtime_ns) == (after.st_size, after.st_mtime_ns)
                    and raw == path.read_bytes(), "record changed during capture")
            check_binding(record, True)
        except (OSError, ValueError) as exc:
            skipped.append({"name": path.name, "reason": str(exc)})
            continue
        (destination / path.name).write_bytes(raw)
        entries.append({"name": path.name, "bytes": len(raw), "sha256": digest(raw),
                        "original_path": str(path.resolve())})
    manifest = {"schema": "D2_IMMUTABLE_CACHE_SNAPSHOT_V1", "session_id": SESSION,
                "binding": BINDING, "domain": DOMAIN, "sources": SOURCE_HASHES,
                "alpha": "2/5", "captured_at_utc": datetime.now(timezone.utc).isoformat(),
                "maximum_node_filter": max_node, "files": entries, "skipped": skipped,
                "coverage_claim": False}
    target = destination / "snapshot.json"
    target.write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    return {"snapshot": str(target), "sha256": digest(target.read_bytes()),
            "files": len(entries), "skipped": len(skipped), "coverage_claim": False}


def verify_snapshot(path):
    raw = path.read_bytes()
    manifest = read_json(raw)
    require(manifest.get("schema") == "D2_IMMUTABLE_CACHE_SNAPSHOT_V1", "snapshot schema mismatch")
    check_binding(manifest, True)
    require(type(manifest.get("files")) is list and type(manifest.get("skipped")) is list,
            "malformed snapshot inventory")
    records, names = [], set()
    for item in manifest["files"]:
        require(type(item) is dict and type(item.get("name")) is str, "bad snapshot item")
        name = item["name"]
        require(NODE_NAME.fullmatch(name) is not None and name not in names, "invalid/duplicate snapshot filename")
        names.add(name)
        data = (path.parent / name).read_bytes()
        require(type(item.get("bytes")) is int and len(data) == item["bytes"] and
                digest(data) == item.get("sha256"), "snapshot file hash mismatch: " + name)
        records.append((name, read_json(data)))
    report = verify_records(records, manifest["skipped"])
    report.update(snapshot_sha256=digest(raw), snapshot_files=manifest["files"])
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    capture = sub.add_parser("snapshot", help="copy stable complete node JSON into a new owned directory")
    capture.add_argument("--nodes", type=Path, required=True)
    capture.add_argument("--output-directory", type=Path, required=True)
    capture.add_argument("--max-node", type=int)
    check = sub.add_parser("check", help="replay a frozen partial cache or full certificate exactly")
    inputs = check.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--snapshot", type=Path)
    inputs.add_argument("--packet", type=Path)
    check.add_argument("--expected-sha256", help="mandatory for a full packet; optional snapshot hash")
    check.add_argument("--output", type=Path, required=True)
    check.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    source_snapshots()
    if args.command == "snapshot":
        print(json.dumps(freeze(args.nodes, args.output_directory, args.max_node), sort_keys=True))
        return 0
    owned_output(args.output)
    require(not args.output.exists(), "refusing to overwrite an existing receipt")
    started = time.perf_counter()
    path = args.packet or args.snapshot
    data = path.read_bytes()
    if args.packet:
        require(args.expected_sha256 is not None, "full packet requires an expected SHA256")
    if args.expected_sha256:
        require(digest(data) == args.expected_sha256, "input SHA256 mismatch")
    report = verify_packet(read_json(data)) if args.packet else verify_snapshot(args.snapshot)
    report.update(input_path=str(path.resolve()), input_sha256=digest(data),
                  elapsed_seconds=time.perf_counter() - started,
                  python_version=sys.version, command=sys.argv)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "oriented_domain_covered", "totals",
                                             "open_frontier_count", "elapsed_seconds")}, sort_keys=True))
    print(json.dumps({"receipt": str(args.output), "sha256": digest(args.output.read_bytes())}))
    return 0 if not args.require_complete or report["oriented_domain_covered"] else 2


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (VerificationError, OSError, KeyError, TypeError, RecursionError) as exc:
        print(json.dumps({"status": "verification_failed", "reason": str(exc)}), file=sys.stderr)
        raise SystemExit(1)
