"""Build the exact submission from the canonical bridge and a compact numerical resolution witness."""
from pathlib import Path
import base64
from collections import Counter

here = Path(__file__).resolve().parent
target = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1"
target_type = "OMA.R_" + target.removesuffix(".H1").replace(".", "_") + ".H1"

def decode_records(src):
    raw = base64.b64decode(src.read_text(), validate=False)
    records = []
    start = 0
    while start < len(raw):
        p, w = raw[start:start+2]
        end = start+2+2*(p+w)
        if not p or end > len(raw):
            raise ValueError("Invalid packed record")
        words = [int.from_bytes(raw[i:i+2], "little") for i in range(start+2,end,2)]
        records.append((words[:p], words[p:]))
        start = end
    return records

def compress(records):
    counts = Counter(i for parents, _ in records for i in parents)
    dictionary = sorted(counts, key=lambda i: (-counts[i], i))[:2368]
    indices = {v:i for i,v in enumerate(dictionary)}
    blocks = []
    for parents, weakening in records:
        x = 1
        for i in reversed(parents):
            k = indices.get(i)
            if k is None:
                assert i < 32768
                x = x*131072 + 4*i + 1
            elif k < 64:
                x = x*512 + 8*k + 3
            elif k < 320:
                x = x*2048 + 8*(k-64) + 7
            else:
                x = x*4096 + 2*(k-320)
        for literal in reversed(weakening):
            assert 0 <= literal < 2048
            x = x*2048 + literal
        assert len(weakening) < 16
        blocks.append(hex(16*x+len(weakening)))
    words = [hex(sum(v << (16*j) for j,v in enumerate(dictionary)))]
    lines = ["namespace Fleet107\n", "def parentDictionary : Array Nat := #[\n"+",\n".join(words)+"]\n"]
    names = []
    for i in range(0,len(blocks),48):
        name = "stepBlock"+str(i//48)
        names.append(name)
        lines.append("def "+name+" : List Nat := [\n"+",\n".join(blocks[i:i+48])+"]\n")
    lines.append("def proofBlocks : List (List Nat) := [\n"+", ".join(names)+"]\n")
    lines.append("end Fleet107\n")
    return "\n".join(lines)

def strip_imports(path):
    return "".join(line for line in path.read_text().splitlines(keepends=True) if not line.startswith("import ")).lstrip()

def core_source():
    source = strip_imports(here/"Resolution.lean")
    def section(start,end):
        return source[source.index(start):source.index(end)]
    return (source[:source.index("def readClause")]
            +section("def Valid","theorem holds_read")
            +section("structure Step","def next")
            +section("def empty","theorem refute")+"end Fleet107\n")

def numeric_source():
    source=(here/"Numeric.lean.inc").read_text()
    return source[:source.index("def replayNumerals")]+"end Fleet107\n"

def main():
    records = decode_records(here.parent/"sat/h1-15-fixed-small.res.b64")
    assert len(records) == 5484
    data = compress(records)
    proof = (
        "set_option maxRecDepth 131072 in\n"
        "set_option maxHeartbeats 0 in\n"
        "private theorem frontier_empty :\n"
        "    Fleet107.treeResult Fleet107.parentDictionary Fleet107.proofBlocks Fleet107.base 25141 = Fleet107.empty := by\n"
        "  decide +kernel\n\n"
        f"theorem OMA.solution : {target_type} := by\n"
        "  apply Fleet107.target_of_invalid_base\n"
        "  intro v\n"
        "  exact Fleet107.unsat_of_tree _ _ _ _ frontier_empty\n"
    )
    parts = [(here/"Bridge.lean").read_text(),core_source(),strip_imports(here/"Base.lean"),numeric_source(),(here/"Tree.lean.inc").read_text(),data,proof]
    out = here.parent/"proofs"/(target+".lean")
    out.parent.mkdir(exist_ok=True)
    full = "\n".join(parts)
    assert len(full.encode()) <= 524288 and '"' not in full
    out.write_text(full)
    print(f"{len(records)} resolution rows, {len(full.encode())} submission bytes, {out.name}")

if __name__ == "__main__":
    main()
