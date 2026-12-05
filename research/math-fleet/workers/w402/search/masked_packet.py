"""Generate the adjacency-mask checker with exactly the existing positive certificate rows."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from natural_seven import module_body


RECORD = """structure DecodedGraph where
  order : ℕ
  edgeMask : ℕ
  pivot : ℕ
  seen : List ℕ
  neighborhoods : Array (List ℕ)
  residual : ℕ

"""


def helpers(worker):
    adjacency = module_body(worker, "MaskAdjacency").split("/-- Check a row with the binary relation", 1)[0].strip()
    return "\n\n".join([adjacency, *[module_body(worker, name) for name in ("MaskPrevious", "SparseCopies", "MaskRowCheck")]])


def database(distance):
    actions = "automaticActions" if distance == 4 else "ranklessActions"
    return f"""private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlocks[i/16]?.getD (0,0)
  subsetRowFields 21 (bases[i/32]?.getD 0) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  {actions} i r.pivot r.neighborhoods r.seen (r.order+(if r.order < 21 then 1 else 0)) 0 r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK {distance} k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

"""


def combine(names):
    if len(names) == 1:
        return names[0]
    split = len(names) // 2
    return f"(append {combine(names[:split])} {combine(names[split:])})"


def render_rows(section, distance):
    start = section.index("private def entry ")
    first_lemma = section.index("private theorem join ", start)
    section = section[:start] + database(distance) + section[first_lemma:]
    section = section.replace("private abbrev Good (i : ℕ) := guardedRowValid db guard 21 i = true",
                              f"private abbrev Good (i : ℕ) := maskedRow db mask witness {distance} 21 i = true")
    total = int(re.search(r"local_search_conclude \(total := (\d+)\)", section)[1])
    small = section.index("private theorem eightBlocks")
    first = section.index("set_option maxRecDepth", small)
    last = section.index("set_option maxRecDepth", section.index("private theorem allRows", first))
    larger = section[small:first].strip().replace("eightBlocks", "eightPages")
    larger = re.sub(r"\b(16|32|48|64|80|96|112|128)\b", lambda m:str(8*int(m[0])), larger)
    parts = [larger]
    names = []
    offset = 0
    while offset < total:
        length = 1024 if total-offset >= 1024 else 128 if total-offset >= 128 else total-offset
        name = f"page{len(names)}"
        proof = {1024:"by apply eightPages <;> apply eightBlocks <;> decide +kernel",
                 128:"by apply eightBlocks <;> decide +kernel"}.get(length, "by decide +kernel")
        parts.append(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                     f"private theorem {name} : Segment {offset} {length} :=\n  {proof}")
        names.append(name)
        offset += length
    parts.append(f"private theorem allRows (i : Fin {total}) : guardedRowValid db guard 21 i = true := by\n"
                 f"  apply maskedRow_sound db mask witness encoded {distance} 21 i\n"
                 f"  simpa using {combine(names)} i")
    return section[:first] + "\n\n".join(parts) + "\n\n" + section[last:]


def render(worker, source, distances, support):
    header = "def subsetRowFields (bound basis bits : ℕ) : ℕ × ℕ × ℕ × List ℕ × Array (List ℕ) × ℕ :="
    if source.count(header) != 1:
        raise ValueError("missing subset-row decoder")
    source = source.replace(header, RECORD + "def subsetRowFields (bound basis bits : ℕ) : DecodedGraph :=")
    source = source.replace("(n,mask,pivot,seen,old,rest/2^(5*slots))", "⟨n,mask,pivot,seen,old,rest/2^(5*slots)⟩")
    start = source.index("def decodeSubsetRow ")
    end = source.index("end Erdos64BoundedCycles\n", start)
    source = source[:start] + support + "\n\n" + source[end:]
    if "import Mathlib.Data.Nat.Choose.Basic" not in source:
        source = re.sub(r"^import Mathlib\..*$", lambda m:"import Mathlib.Data.Nat.Choose.Basic\n" + m[0],
                        source, count=1, flags=re.M)
    for d in distances:
        name = f"Erdos64BoundedCycles.LocalDistance{d}"
        first = source.index("namespace " + name + "\n")
        marker = "end " + name + "\n"
        last = source.index(marker, first) + len(marker)
        source = source[:first] + render_rows(source[first:last], d) + source[last:]
    return source


def build(worker, output):
    manifest = json.loads((worker / "checker/subset-packet.json").read_bytes())
    support = helpers(worker)
    checksums = {}
    for item in manifest["cases"]:
        raw = (worker / item["source"]).read_bytes()
        if hashlib.sha256(raw).hexdigest() != item["sha256"]:
            raise ValueError("source mismatch: " + item["path"])
        role = item["role"]
        if role.startswith("distance ") and role[-1].isdigit():
            raw = render(worker, raw.decode(), [int(role[-1])], support).encode()
        elif role == "distance six or greater":
            raw = render(worker, raw.decode(), range(6,10), support).encode()
        if len(raw) > 512*1024 or b'"' in raw:
            raise ValueError("invalid upstream source format: " + item["path"])
        destination = output / item["path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        checksums[item["path"]] = {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest()}
    return checksums


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.worker.resolve(),args.output.resolve()),indent=2,sort_keys=True))
