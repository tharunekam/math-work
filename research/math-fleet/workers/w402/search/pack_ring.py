"""Encode an audited marked-ring certificate with row-local mixed-radix witnesses."""
import argparse
import gzip
import json
from pathlib import Path

from audit_geodesic import inspect_certificate
from compact_advice import Bits, edge, expand_path, path_number
from render_blocks import JOIN, lean_list
from stream_certificate import CheckedRows, Reader, verify_archive

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"


def digits(value):
    result = []
    while value:
        result.append(ALPHABET[value % 64])
        value //= 64
    return "".join(reversed(result)) or "A"


def encode_row(idx, row, local=False):
    n, links, pivot, seen, actions = row
    graph = {edge(u, v) for u, v in links}
    f = Bits()
    f.put(n, 5)
    f.put(pivot, 5)
    f.put(len(seen), 2)
    for v in seen:
        f.put(v, 5)
    graph_mask = sum(1 << (u * (u - 1) // 2 + v) for u, v in graph)
    f.put(graph_mask, n * (n - 1) // 2)

    def ring_payload(p, j):
        if p[0] != pivot:
            p = p[::-1]
        if p[0] != pivot or p[-1] != j:
            raise ValueError("the cycle is not closed by this branch edge")
        rank = path_number(graph, p)
        assert expand_path(graph, pivot, j, n, len(p), rank) == p
        assert rank.bit_length() < 64
        f.variable(rank)

    for j, a in enumerate(actions):
        if j == pivot or j in seen:
            continue
        if isinstance(a, list):
            f.put({4: 0, 8: 1, 16: 2}[len(a)], 3)
            ring_payload(a, j)
        elif isinstance(a, int):
            f.put(3, 3)
            f.variable(idx - 1 - a)
        elif "row" in a:
            f.put(4, 3)
            f.variable(idx - 1 - a["row"])
            labels = a["labels"]
            f.put(len(labels), 5)
            changed = [t for t, v in enumerate(labels) if t != v]
            f.put(sum(1 << t for t in changed), len(labels))
            for t in changed:
                f.put(labels[t], 5)
        elif "crowd" in a:
            f.put(5, 3)
            f.put(a["crowd"][0], 1)
        elif "full_neighbor" in a:
            assert local
            f.put(7, 3)
            f.put(a["full_neighbor"][1], 5)
        elif "route" in a:
            assert local
            host = graph | {edge(pivot, j)}
            path = []
            for v in a["route"]:
                if v in path:
                    path = path[:path.index(v)+1]
                else:
                    path.append(v)
            assert path[0] == 0 and path[-1] == 1 and len(path) >= 2
            rank = path_number(host, path)
            assert expand_path(host, 0, 1, max(n,j+1), len(path), rank) == path
            f.put(6, 3)
            f.put(len(path), 5)
            f.variable(rank)
        elif "advance" in a:
            f.put(6, 3)
            f.put(len(a["advance"]), 5)
            ring_payload(a["advance"], j)
        elif "adjacent_marks" in a:
            f.put(7, 3)
        else:
            raise ValueError(f"unknown witness {a}")
    return digits(f.value)


def decode_row(idx, text, bound, local=False):
    word = 0
    for c in text:
        word = 64 * word + ALPHABET.index(c)

    def read(width):
        nonlocal word
        x = word % (1 << width)
        word >>= width
        return x

    def variable():
        width = 0
        while not read(1):
            width += 1
            if width > 64:
                raise ValueError("unterminated variable field")
        return (1 << width) + read(width) - 1

    n, pivot, count = read(5), read(5), read(2)
    seen = [read(5) for _ in range(count)]
    graph = {(u, v) for u in range(n) for v in range(u) if read(1)}
    acts = []
    for j in range(n + (n < bound)):
        if j == pivot or j in seen:
            acts.append(None)
            continue
        tag = read(3)
        if tag < 3:
            act = expand_path(graph, pivot, j, n, (4, 8, 16)[tag], variable())
        elif tag == 3:
            act = idx - 1 - variable()
        elif tag == 4:
            ref, k = idx - 1 - variable(), read(5)
            mask = read(k)
            act = {"row":ref,"labels":[read(5) if (mask >> i) & 1 else i for i in range(k)]}
        elif tag == 5:
            mark = read(1)
            host = graph | {edge(pivot, j)}
            neighbors = [v for v in range(max(n, j+1)) if edge(mark, v) in host][:3]
            act = {"crowd": [mark, *neighbors]}
        elif tag == 6 and local:
            host = graph | {edge(pivot,j)}
            act = {"route": expand_path(host, 0, 1, max(n,j+1), read(5), variable())}
        elif tag == 7 and local:
            host = graph | {edge(pivot,j)}
            center = read(5)
            mark = 0 if edge(0,center) in host else 1
            chosen = [v for v in range(max(n,j+1)) if edge(center,v) in host][:4]
            act = {"full_neighbor":[mark,center,*chosen]}
        elif tag == 6:
            length = read(5)
            act = {"advance": expand_path(graph, pivot, j, n, length, variable())}
        else:
            act = {"adjacent_marks": True}
        acts.append(act)
    if word:
        raise ValueError("unused row bits")
    return [n, sorted(graph), pivot, seen, acts]


def read_payload(path, local=False):
    """Recheck every decoded row without retaining the nested witness lists."""
    original = verify_archive(path)
    original.pop("sha256")
    payload = []
    with gzip.open(path,"rt",encoding="ascii") as source:
        reader = Reader(source)
        def decoded():
            for i, row in enumerate(reader):
                text = encode_row(i,row,local)
                payload.append(text)
                yield decode_row(i,text,reader.header["bound"],local)
        rows = CheckedRows(decoded())
        try:
            reopened = inspect_certificate({**reader.header,"rows":rows})
        finally:
            rows.metadata.cache_clear()
    if reopened != original:
        raise ValueError("the decoded proof has a different scope or witness inventory")
    return reader.header,payload


def render(data):
    original = inspect_certificate(data)
    n, arc, bound, rows = data["longest"], data["arc"], data["bound"], data["rows"]
    payload = [encode_row(i, r) for i, r in enumerate(rows)]
    reopened = [decode_row(i, text, bound) for i, text in enumerate(payload)]
    assert inspect_certificate({**data,"rows":reopened}) == original
    return render_payload(data,payload)


def render_payload(data,payload):
    n, arc, bound = data["longest"], data["arc"], data["bound"]
    rows = payload
    namespace = f"Ring{n}Arc{arc}"
    out = ["import PackedRing", "", f"namespace W402.{namespace}", "", "open SimpleGraph", ""]
    width = 32
    banks = (len(rows) + width - 1) // width
    for i in range(banks):
        entries = [f'  "{v}"' for v in payload[width*i:width*(i+1)]]
        out.extend([f"private def bank{i} : Array String := #[", ",\n".join(entries) + "]", ""])

    def choose(lo, hi):
        if hi == lo + 1:
            return f"bank{lo}"
        mid = (lo + hi) // 2
        return f"(if k < {mid} then {choose(lo, mid)} else {choose(mid, hi)})"

    out.extend(["private def entry (i : ℕ) : SearchRow × List RingWitness :=",
                *([f"  let k := i / {width}"] if banks > 1 else []),
                f'  let text := {choose(0, banks)}[i%{width}]?.getD ""',
                f"  decodeRingCell {bound} i text", "", "private def db (i : ℕ) : SearchRow := (entry i).1",
                "private def witness (i j : ℕ) : RingWitness := (entry i).2[j]?.getD .none",
                f"private def guard (i j k : ℕ) (E : EdgeList) : Bool := ringOK {n} k E (witness i j)",
                "", JOIN, ""])
    counter = 0

    def verify(lo, hi):
        nonlocal counter
        name = f"block{counter}"
        counter += 1
        if hi - lo <= 16:
            out.extend(["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in"])
            value = "by decide +kernel"
        else:
            mid = (lo + hi) // 2
            left, right = verify(lo, mid), verify(mid, hi)
            value = (f"join (P := fun i => guardedRowValid db guard {bound} i = true) "
                     f"(offset := {lo}) (left := {mid-lo}) (right := {hi-mid}) {left} {right}")
        out.extend([f"private theorem {name} : ∀ j : Fin {hi-lo}, "
                    f"guardedRowValid db guard {bound} ({lo}+j.val) = true :=", "  " + value, ""])
        return name

    checked = verify(0, len(rows))
    root = data["root"]
    size = n or 2
    if isinstance(root, int):
        labels = list(range(size))
    else:
        labels, root = root["labels"], root["row"]
    out.extend([f"private theorem allRows (i : Fin {len(rows)}) : guardedRowValid db guard {bound} i = true := by",
                f"  simpa using {checked} i", "", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                "theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]",
                f"    {{a b : V}} (cap : Fintype.card V ≤ {bound}) (floor : ∀ v, 2 ≤ G.degree v)",
                "    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) (apart : ¬ G.Adj a b)",
                "    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)",
                f"    (maximal : ∀ m j, RingSeed G a b m j → m ≤ {n})"])
    if n:
        out.extend([f"    (seed : RingSeed G a b {n} {arc}) : Dyadic G :=",
                    f"  ring_search_conclude (total := {len(rows)}) (root := {root}) G cap floor ordinary apart atA atB",
                    f"    maximal seed.placed db witness {lean_list(labels)} (by decide) (by decide +kernel) allRows"])
    else:
        out.extend(["    (different : a ≠ b) : Dyadic G := by",
                    "  have seed : ∃ xs, Placement G a b xs 2 [] := ⟨[a,b],rfl,by simp [different],rfl,by simp⟩",
                    f"  exact ring_search_conclude (total := {len(rows)}) (root := {root}) G cap floor ordinary apart atA atB",
                    f"    maximal seed db witness {lean_list(labels)} (by decide) (by decide +kernel) allRows"])
    out.extend(["", f"end W402.{namespace}", ""])
    return "\n".join(out), sum(map(len, payload))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.input.suffix == ".gz":
        data,payload = read_payload(args.input)
        source,chars = render_payload(data,payload)
        count = len(payload)
    else:
        data = json.loads(args.input.read_bytes())
        source,chars = render(data)
        count = len(data["rows"])
    args.output.write_text(source)
    print(json.dumps({"rows":count, "payload_chars":chars, "source_bytes":len(source.encode())}))
