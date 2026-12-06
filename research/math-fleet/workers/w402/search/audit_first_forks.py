"""Measure the first genuine geometric split in each verified distance certificate."""
import gzip
import hashlib
import json
from pathlib import Path
import sys


PINS = [
    "0bdbc7e24551252037741b60d0e27a64cc27cc6c",
    "6bb0badad9c863d52fbf74521e9911a0ea5fb33b",
    "d48652c7b4bd2df30b78fdc08fd227b066785e21",
    "f220eaa4c98b2d61786470051ce90ed3be9e570e",
    "ff9daa90ebd9957fc679c3ae477b883f8dab675d",
    "9169a9ee06870284df1903a0210a64566295001c",
    "29b1af92b3fd4dcfb3089f56122feb795040b752",
    "b96f696db599a856348f8cb3362044953faeeabc",
]


def analyze(path, distance, expected_blob):
    raw = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if blob != expected_blob:
        raise ValueError("compressed source differs: " + str(path))
    obj = json.loads(gzip.decompress(raw))
    rows = obj["rows"]
    if obj["distance"] != distance or obj["bound"] != 21 or obj["root"] != len(rows)-1:
        raise ValueError("certificate root or hypotheses differ")
    edges = []
    for index, row in enumerate(rows):
        children = {}
        for label, action in enumerate(row[4]):
            child = action if type(action) is int else action.get("row") if isinstance(action, dict) else None
            if child is not None:
                if not 0 <= child < index:
                    raise ValueError("nondecreasing subproblem")
                children[label] = child
        edges.append(children)

    def reachable(index):
        seen = set()
        stack = [index]
        while stack:
            node = stack.pop()
            if node not in seen:
                seen.add(node)
                stack.extend(edges[node].values())
        return seen

    current = obj["root"]
    if len(reachable(current)) != len(rows):
        raise ValueError("the archived root omits a row")
    forced = []
    while len(edges[current]) == 1:
        (label, child), = edges[current].items()
        forced.append([current, rows[current][0], rows[current][2], label, child])
        current = child
    children = list(edges[current].items())
    if len(children) != 2:
        raise ValueError("expected the first two open graph extensions")
    left = reachable(children[0][1])
    right = reachable(children[1][1])
    if len(left | right) + len(forced) + 1 != len(rows):
        raise ValueError("first split does not cover every remaining row")
    return {"distance": distance, "rows": len(rows), "source_git_blob": blob, "forced": forced,
            "split_row": current, "order": rows[current][0], "pivot": rows[current][2],
            "named_edges": rows[current][1], "children": [
                {"neighbor": label, "row": child, "reachable_rows": len(scope)}
                for (label, child), scope in zip(children, [left, right])],
            "intersection_rows": len(left & right), "union_rows": len(left | right)}


if __name__ == "__main__":
    root = Path(sys.argv[1])
    data = [analyze(root / f"search/certificates/near-distance{d}.json.gz", d, pin)
            for d, pin in enumerate(PINS, 2)]
    print(json.dumps(data, indent=2))
