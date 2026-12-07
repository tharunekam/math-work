import argparse
from pathlib import Path
import sys
from assemble import compress, decode_records

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/"sat"))
from encode import encode

def narrow(engine,codec):
    imports = ["Init.Omega", "Init.Data.Bool", "Init.Classical", "Init.Data.Nat.Bitwise.Lemmas", "Init.Data.Array.Lemmas"]
    lean = "prelude\n"+"".join("import "+m+"\n" for m in imports)
    lean += "\n".join(line for line in engine.splitlines() if not line.startswith("import "))
    return lean+"\n"+codec+"\n"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernel", action="store_true")
    ap.add_argument("--prefix", type=int)
    ap.add_argument("--output", type=Path, default=here/"NativeNumeric.lean")
    opt = ap.parse_args()
    records = decode_records(here.parent/"sat/h1-15-fixed-small.res.b64")
    if opt.prefix: records = records[:opt.prefix]
    # The compression uses one dictionary for this specific test.
    data = compress(records)
    _, clauses = encode(15)
    clauses.append([1])
    packed=[]
    for row in clauses:
        packed.append(sum((2*abs(t)+int(t<0)) << (11*j) for j,t in enumerate(row)))
    groups=[]
    for i in range(0,len(packed),32):
        values=packed[i:i+32]
        word=sum(v << (33*j) for j,v in enumerate(values))
        groups.append(f"({len(values)}, {hex(word)})")
    source=narrow((here/"Resolution.lean").read_text(),(here/"Numeric.lean.inc").read_text())
    source+=data+"\nnamespace Fleet107.Calibration\nopen Fleet107\n"
    source+="""
def addTestLit (c : Clause) (t : Nat) : Clause :=
  if t = 0 then c else
    let bit := (1 : Nat) <<< (t / 2)
    if t % 2 = 0 then ⟨c.pos ||| bit,c.neg⟩ else ⟨c.pos,c.neg ||| bit⟩
def probeClause (w : Nat) : Clause :=
  addTestLit (addTestLit (addTestLit empty (w % 2048)) ((w >>> 11) % 2048)) ((w >>> 22) % 2048)
def probeSeq : Nat → Nat → List Clause
  | 0, _ => []
  | k+1, w => probeClause w :: probeSeq k (w >>> 33)
"""
    parts=[]
    for i in range(0,len(groups),32):
        name=f"initialGroup{i//32}"
        parts.append(name)
        source+=f"def {name} : List (Nat × Nat) := [\n"+",\n".join(groups[i:i+32])+"]\n"
    source+="def initial : Array Clause := (taut :: (["+", ".join(parts)+"].flatten.flatMap fun (n,v) => probeSeq n v)).toArray\n"
    last=len(clauses)+len(records)
    source+=f"def output := readClause (replayNumerals parentDictionary initial proofBlocks) {last}\n"
    source+="#eval (output.pos, output.neg)\n"
    if opt.kernel and not opt.prefix:
        source+="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nexample : output = empty := by decide +kernel\n"
    source+="end Fleet107.Calibration\n"
    opt.output.write_text(source)

if __name__ == "__main__":
    main()
