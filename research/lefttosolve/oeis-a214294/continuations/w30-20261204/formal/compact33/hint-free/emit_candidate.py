"""Assemble an ordinary-kernel p00 branch candidate from the verified physical capsule."""
import argparse
import base64
import hashlib
from pathlib import Path
from index_trees import build

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compact_dir",type=Path,help="directory containing Compact33.lean and RegionalInputs.lean")
    ap.add_argument("physical_wire",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--mode",choices=("decode","prefix","terminal"),default="terminal")
    ap.add_argument("--rows",type=int,default=32)
    args=ap.parse_args()
    here=Path(__file__).resolve().parent
    parts=[]
    def append(path,stop=None):
        text=path.read_text()
        if stop:
            if stop not in text:raise ValueError(f"{path} has an unexpected control delimiter")
            text=text.split(stop,1)[0]
        parts.append("\n".join(line for line in text.splitlines() if not line.startswith("import ")).strip()+"\n")
    append(args.compact_dir/"Compact33.lean","/-! This kernel pilot replays actual p00")
    append(args.compact_dir/"RegionalInputs.lean")
    append(args.compact_dir/"PointCut.lean","\nnamespace Packing33Pilot\nprivate def target")
    append(args.compact_dir/"WatchedControl.lean","\nnamespace Packing33Pilot.Rup.Watched\n\nprivate def fromRows")
    append(args.compact_dir/"Capsule.lean","\nnamespace Packing33Pilot.P00.Capsule\nprivate def bytesControl")
    append(here/"PhysicalRules.lean")
    raw=args.physical_wire.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="56553b595e0cf301c6eea57c894fb355692badce3a9de809de2064e0c6160eea"
    _,wire,_=build(raw)
    assert hashlib.sha256(wire).hexdigest()=="e52cb87b7ba5db694c14db36fd6cd16ea71684b2a344c00fd8b410ed3ecd8cbb"
    chunks=[base64.b64encode(wire[i:i+384]).decode() for i in range(0,len(wire),384)]
    data="private def p00Payload : Array String := #[\n"+",\n".join('"'+s+'"' for s in chunks)+"\n]\n"
    config="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1400000000 in\n"
    if args.mode=="decode":
        proof=config+"theorem p00Decoded : metrics p00Payload = some (20454,33,10621,9596) := by\n  decide +kernel\n"
    elif args.mode=="prefix":
        assert 0<args.rows<=10621
        proof="""private def prefixChecks (db : Nat → Rup.Clause) : Nat → Nat → Rup.Watched.W → Bool
  | 0, _, _ => true
  | k+1, i, w =>
    let c := db i
    let (nextState,hints) := Rup.Watched.trial 8519 w c
    Rup.go db i hints (Rup.start c) && prefixChecks db k (i+1) (Rup.Watched.install 8519 nextState c)

private def p00Prefix (n : Nat) : Bool := Id.run do
  let some p := fromBase64 p00Payload >>= decode | return false
  let db := database p
  let m := (inputRows p).size
  return prefixChecks db n m (Rup.Watched.prefixState db m 8517)

"""+config+f"theorem p00PrefixChecked : p00Prefix {args.rows} = true := by\n  decide +kernel\n"
    else:
        proof=config+"""private theorem p00Checked : serializedChecked p00Payload = true := by
  decide +kernel

theorem noPackingP00 : ¬ ∃ x, compatible x ∧ Signature x ∧ (selectedHoles x).card≤14 :=
  exclude_of_serialized p00Payload p00Checked
"""
    out="import OMAStatements.S_oeis_a214294\n\n"+"\n".join(parts)+"\nnamespace Packing33Pilot.P00.Capsule\n\n"+data+"\n"+proof+"\nend Packing33Pilot.P00.Capsule\n"
    encoding=out.encode()
    assert len(encoding)<=524288
    args.output.write_bytes(encoding)
    print(f"{args.mode} {len(encoding)} bytes sha256 {hashlib.sha256(encoding).hexdigest()}")
if __name__=="__main__":main()
