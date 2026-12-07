"""Generate a standalone kernel replay test from the checked DIMACS and packed resolution files."""
from pathlib import Path
import argparse
import base64

here = Path(__file__).resolve().parent

def chunks(rows, count):
    for start in range(0, len(rows), count):
        yield rows[start:start+count]

def packaged(rows, count):
    return ",\n".join('"' + base64.b64encode(b"".join(part)).decode() + '"' for part in chunks(rows, count))

def packed_steps(path):
    raw = base64.b64decode(path.read_text())
    rows = []
    offset = 0
    while offset < len(raw):
        parents, weakening = raw[offset:offset+2]
        end = offset + 2 + 2*(parents+weakening)
        if end > len(raw) or not parents:
            raise ValueError("Incomplete resolution record")
        rows.append(raw[offset:end])
        offset = end
    return rows

def literal(t):
    return (2*abs(t)+int(t<0)).to_bytes(2, "little")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--cert",type=Path, default=here.parent/"sat/h1-15-fixed.res.b64")
    ap.add_argument("--cnf",type=Path, default=here.parent/"sat/h1-15-fixed.cnf")
    ap.add_argument("--output",type=Path,default=here/"ReplayTest.lean")
    ap.add_argument("--eval-only",action="store_true")
    args=ap.parse_args()
    clauses=[]
    for line in args.cnf.read_text().splitlines():
        if line and line[0] not in "cp":
            words=list(map(int,line.split()))
            assert words[-1]==0 and len(words)<=4
            lits=words[:-1]
            clauses.append(bytes([len(lits)])+b"".join(literal(t) for t in lits))
    steps=packed_steps(args.cert)
    engine=(here/"Resolution.lean").read_text()+"\n"+(here/"Codec.lean.inc").read_text()
    defs="""
namespace Fleet107.Calibration
open Fleet107
def readBase : Nat → List Nat → List Clause
  | fuel+1, w::bs =>
    let (ws, rest) := readWords w bs
    ws.foldl addLiteral empty :: readBase fuel rest
  | _, _ => []
def baseBlock (s : String) := readBase 256 (unpack64 s.toList)
"""
    base="def initial : Array Clause := (taut :: ["+packaged(clauses,96)+"].flatMap baseBlock).toArray\n"
    proof="def blocks : List String := ["+packaged(steps,56)+"]\n"
    last=len(clauses)+len(steps)
    code=engine+defs+base+proof
    code+=f"#eval accepted initial blocks {last}\n"
    if not args.eval_only:
        code+=f"set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nexample : readClause (replayBlocks initial blocks) {last} = empty := by decide +kernel\n"
    args.output.write_text(code+"end Fleet107.Calibration\n")
    print(f"{len(clauses)} initial clauses, {len(steps)} resolution steps, final id {last}")

if __name__ == "__main__":
    main()
