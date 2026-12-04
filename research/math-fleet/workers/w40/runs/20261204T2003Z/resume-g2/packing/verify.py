"""Compile and run the exact generated Lean decoder and compare every symbol to the original trees."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from pack import CASES, HERE, wire

HARNESS = """
open W40Packed

private def decoded (src : ByteArray) (fuel : Nat) : Except String ByteArray := do
  let mut levels : List Nat := [0]
  let mut cursor : Cursor := {}
  let mut bytes := ByteArray.emptyWithCapacity (2 * fuel)
  for _ in [0:fuel] do
    let depth :: rest := levels | throw "early end"
    let some (v, after) := next src depth cursor | throw "invalid code"
    cursor := after
    bytes := (bytes.push v.toUInt8).push (v / 256).toUInt8
    levels := if v = 0 then rest else (depth + 1) :: (depth + 1) :: rest
  if !levels.isEmpty then throw "unconsumed nodes"
  if cursor.offset != src.size || cursor.word != 0 then throw "nonzero or unread trailing words"
  return bytes

def main (args : List String) : IO Unit := do
  let [dest] := args | throw (IO.userError "missing output directory")
  let cases := @@CASES@@
  for (name,src,fuel) in cases do
    match decoded src fuel with
    | .error e => throw (IO.userError e)
    | .ok bytes => IO.FS.writeBinFile (System.FilePath.mk dest / name) bytes
"""


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True)
    p.add_argument('--input',type=Path,default=HERE.parent.parent/'sat/dpll-probes')
    p.add_argument('--receipt',type=Path,default=HERE/'lean-roundtrip.json')
    a=p.parse_args()
    src=(HERE/'PackedTrees.lean').read_bytes()
    trees=[list(map(int,(a.input/k).read_bytes().split())) for k in CASES]
    cases='['+', '.join(f'("{n}", h{i}, {len(t)})' for i,(n,t) in enumerate(zip(CASES,trees),1))+']'
    cases=f'({cases} : List (String × ByteArray × Nat))'
    with TemporaryDirectory() as tmp:
        temp=Path(tmp)
        driver=temp/'DecodeAll.lean'
        driver.write_bytes(src+HARNESS.replace('@@CASES@@',cases).encode())
        start=monotonic()
        job=subprocess.run([a.lean,'--run',str(driver),tmp],capture_output=True,text=True)
        if job.returncode:
            raise SystemExit(job.stdout+job.stderr)
        elapsed=monotonic()-start
        outputs=[]
        for name,tree in zip(CASES,trees):
            actual=(temp/name).read_bytes()
            expected=b''.join(wire(v).to_bytes(2,'little') for v in tree)
            assert actual==expected, name
            outputs.append({'case':name,'decoded_bytes':len(actual),'sha256':sha256(actual).hexdigest()})
        receipt={'source_sha256':sha256(src).hexdigest(),'lean_version':subprocess.check_output(
            [a.lean,'--version'],text=True).strip(),'command':'lean --run DecodeAll.lean OUTPUT_DIR',
            'exit_status':job.returncode,'stdout':job.stdout,'stderr':job.stderr,
            'elapsed_seconds':round(elapsed,3),'outputs':outputs,
            'scope':'Exact compiled Lean decoder output matched the independent input bytes for every signed split and leaf. This tests data transport only.'}
        a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
        print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
