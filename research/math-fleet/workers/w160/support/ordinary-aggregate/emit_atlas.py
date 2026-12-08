"""Emit a concrete index for all 991 checked ordinary cells, independent of the face-router build."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
OUT = Path("bundle")/"atlas"
TEN = Path("evidence/research/math-fleet/workers/w160/vega16/ten")
EXPECTED = {"polytope.json":"fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07",
            "triangulation.json":"b7d693f549af159b46e2eb4ae6bacf15313b8cc4a99ef73f549b92baa0e8f149"}


def emit():
    OUT.mkdir(parents=True, exist_ok=True)
    for file,digest in EXPECTED.items():
        assert hashlib.sha256((TEN/file).read_bytes()).hexdigest() == digest
    vertices = json.loads((TEN/"polytope.json").read_bytes())["vertices"]
    cells = json.loads((TEN/"triangulation.json").read_bytes())["simplices"]
    ordinary = json.loads(Path("bundle/plan.json").read_bytes())["roots"]
    assert len(ordinary)==len(set(ordinary))==991 and len(cells)==1006
    packed = [sum((v*256) << (14*j) for j,v in enumerate(w)) for w in vertices]
    def array(xs):
        return "#["+", ".join(map(str,xs))+"]"
    def save(module, lines):
        (OUT/(module+".lean")).write_text("\n".join(lines)+"\n")
    source = ["import TenCover", "namespace W160OrdinaryAtlas", "open W160TenCover", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
              "def mesh : Array (Array ℕ) := #["]
    source += [("  "+array(packed[v] for v in row)+("," if i+1<len(cells) else "")) for i,row in enumerate(cells)]
    source += ["]","","def ordinaryIDs : Array ℕ := "+array(ordinary),"",
               "def packet (k : Fin 991) : Array ℕ := mesh[ordinaryIDs[k.val]!]!","",
               "theorem same_cell {expected stored : Array ℕ} (h : Good stored)",
               "    (he : expected = stored) : Good expected := he.symm ▸ h","", "end W160OrdinaryAtlas"]
    save("OrdinaryDomain",source)
    chunks = []
    for start in range(0,991,20):
        group = ordinary[start:start+20]
        size = len(group)
        name = f"OrdinaryBlock{start:04d}"
        ns = "W160"+name
        lines = ["import OrdinaryDomain", *["import Root"+str(n) for n in group],
                 "", "namespace "+ns, "open W160TenCover W160OrdinaryAtlas",
                 "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
                 f"def offset (i : Fin {size}) : Fin 991 := ⟨{start} + i.val, by have := i.isLt; omega⟩",
                 "",f"theorem bound (i : Fin {size}) : Good (packet (offset i)) := by", "  fin_cases i"]
        lines.extend("  · exact same_cell W160TenRoot"+str(n)+".sparse_root (by decide +kernel)" for n in group)
        lines.extend(["", "end "+ns])
        save(name,lines)
        chunks.append((name,ns,start,size))
    lines = [*["import "+v[0] for v in chunks], "", "namespace W160OrdinaryAtlas","open W160TenCover",
             "set_option maxRecDepth 100000","set_option maxHeartbeats 0","",
             "theorem all_ordinary (k : Fin 991) : Good (packet k) := by","  have hk := k.isLt"]
    for i,(name,ns,start,size) in enumerate(chunks):
        last = i==len(chunks)-1
        scope = "  " if last else "    "
        if not last:
            lines.append(f"  by_cases h{i} : k.val < {start+size}")
        lines.extend([("  " if last else "  · ")+f"let j : Fin {size} := ⟨k.val - {start}, by omega⟩",
                      scope+f"have h : {ns}.offset j = k := Fin.ext (by change {start} + (k.val - {start}) = k.val; omega)",
                      scope+f"exact h ▸ {ns}.bound j"])
    lines.extend(["","end W160OrdinaryAtlas"])
    save("AllOrdinary",lines)
    return [n for n,*_ in chunks]


if __name__ == "__main__":
    emit()
