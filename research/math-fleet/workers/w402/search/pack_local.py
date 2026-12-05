"""Render one audited geodesic certificate under the cubic-neighbor hypothesis."""
import argparse
import json
from pathlib import Path

from pack_ring import read_payload
from render_blocks import JOIN, lean_list


def render(data,payload):
    assert data["near_cubic"]
    d, bound, rows = data["distance"],data["bound"],payload
    mask = data.get("ear_mask")
    namespace = f"LocalDistance{d}" if mask is None else f"EarDistance{d}Mask{mask}"
    out = ["import PackedLocal", "", f"namespace W402.{namespace}", "", "open SimpleGraph", ""]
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

    out.extend(["private def entry (i : ℕ) : SearchRow × List LocalWitness :=",
                f"  let k := i / {width}", f'  let text := {choose(0, banks)}[i%{width}]?.getD ""',
                f"  decodeLocalCell {bound} i text", "", "private def db (i : ℕ) : SearchRow := (entry i).1",
                "private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)",
                f"private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK {d} k E (witness i j)",
                "", JOIN, "",
                f"private abbrev Good (i : ℕ) := guardedRowValid db guard {bound} i = true",
                "private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)",
                "private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=",
                "  join (P := Good) (offset := a) (left := l) (right := r) hl hr", ""])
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
            value = f"append {left} {right}"
        out.extend([f"private theorem {name} : Segment {lo} {hi-lo} :=", "  " + value, ""])
        return name

    checked = verify(0, len(rows))
    root = data["root"]
    if isinstance(root,int):
        size = d+1 if mask is None else 2*(d+1)-mask.bit_count()
        labels = list(range(size))
    else:
        labels,root = root["labels"],root["row"]
    out.extend([f"private theorem allRows (i : Fin {len(rows)}) : guardedRowValid db guard {bound} i = true := by",
                f"  simpa using {checked} i", "", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                "theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]",
                "    {a b : V} (connected : G.Connected)",
                f"    (distance : G.dist a b = {d}) (cap : Fintype.card V ≤ {bound})",
                "    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)",
                "    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)",
                "    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=",
                f"  local_search_conclude (total := {len(rows)}) (root := {root}) G connected (by decide)",
                f"    distance cap floor ordinary atA atB near db witness {lean_list(labels)}",
                "    (by decide) (by decide +kernel) allRows", "", f"end W402.{namespace}", ""])
    text = "\n".join(out)
    if mask is not None:
        text = text.replace("import PackedLocal","import PackedLocal\nimport EarSeed")
        text = text.replace("{a b : V} (connected : G.Connected)","{a b : V}")
        text = text.replace("G.degree c = 3) : Dyadic G :=",
                            f"G.degree c = 3)\n    (seed : EarSeed G a b {d} {mask}) : Dyadic G :=")
        text = text.replace("local_search_conclude","ear_search_conclude").replace("G connected (by decide)","G")
        text = text.replace("atB near db witness","atB near seed db witness")
    return text, sum(map(len,payload))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    data,payload = read_payload(args.input,local=True)
    source,chars = render(data,payload)
    args.output.write_text(source)
    print(json.dumps({"rows":len(payload),"payload_chars":chars,"source_bytes":len(source.encode())}))
