"""Encode signed trees in hexadecimal Lean naturals, then compile and compare every decoded token."""
import argparse
import json
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

HERE=Path(__file__).resolve().parent
NAMES=('h1-long.tree','h2-long.tree','h3-long.tree','h4.tree')


def digest(data):
    return sha256(data).hexdigest()


def wire(v):
    return 2*abs(v)+(v<0)


def pack(tree,width):
    words=[]
    buf=nbits=used=0
    pending=[0]
    max_depth=0
    for v in tree:
        depth=pending.pop()
        max_depth=max(max_depth,depth)
        bits=0
        size=1
        if v:
            size+=width
            bits=1+2*(wire(v)-2)
            pending.extend([depth+1]*2)
        buf |= bits << nbits
        nbits+=size
        used+=size
        if nbits>=512:
            words.append(buf & ((1<<512)-1))
            buf >>= 512
            nbits-=512
    assert not pending
    if nbits:
        words.append(buf)
    return words,used,max_depth+1


def emit(name,words):
    pages=[]
    ns=[]
    for i in range(0,len(words),16):
        n=f'{name}p{i//16}'
        pages.append('private def '+n+' : Array Nat := #['+','.join(hex(w) for w in words[i:i+16])+']')
        ns.append(n)
    return '\n'.join(pages+[f'def {name} : Tape := #['+','.join(ns)+']'])


HARNESS="""
open W40Numerals
private def allBytes (src : Tape) (fuel : Nat) (count : Nat) : Except String ByteArray := do
  let mut cursor : Cursor := {}
  let mut stack : List Nat := [0]
  let mut data := ByteArray.emptyWithCapacity (2*fuel)
  for _ in [0:fuel] do
    let d :: rest := stack | throw "early end"
    let some (v, t) := next src d cursor | throw "short tape"
    data := (data.push v.toUInt8).push (v/256).toUInt8
    cursor := t
    stack := if v = 0 then rest else (d+1) :: (d+1) :: rest
  if !stack.isEmpty || cursor.buffer != 0 || cursor.chunk != count then throw "bad tail"
  return data

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing directory")
  for (name,src,len,words) in (@@CASES@@ : List (String × Tape × Nat × Nat)) do
    match allBytes src len words with
    | .error e => throw (IO.userError e)
    | .ok b => IO.FS.writeBinFile (System.FilePath.mk dir / name) b
"""


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True)
    p.add_argument('--input',type=Path,default=HERE)
    p.add_argument('--output',type=Path,default=HERE)
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    trees=[list(map(int,(a.input/n).read_bytes().split())) for n in NAMES]
    width=max(wire(v)-2 for t in trees for v in t).bit_length()
    outputs=[pack(t,width) for t in trees]
    tables='\n\n'.join(emit(f'h{i}',w) for i,(w,_,_) in enumerate(outputs,1))
    source=(HERE/'NumeralDecoder.lean.in').read_text().replace('@@WIDTH@@',str(width)).replace('@@TABLES@@',tables)
    sourcefile=a.output/'NumeralTrees.lean'
    sourcefile.write_text(source)
    checks=[]
    specs=[]
    for i,(name,t,(words,used,fuel)) in enumerate(zip(NAMES,trees,outputs),1):
        specs.append(f'("{name}", h{i}, {len(t)}, {len(words)})')
        checks.append({'case':name,'tree_sha256':digest((a.input/name).read_bytes()),'tokens':len(t),
            'bits':used,'words':len(words),'fuel':fuel})
    with TemporaryDirectory() as tmp:
        temp=Path(tmp)
        extra=HARNESS.replace('@@CASES@@','['+', '.join(specs)+']')
        harness=temp/'AllNumerals.lean'
        harness.write_text(source+extra)
        start=monotonic()
        r=subprocess.run([a.lean,'-j1','--run',str(harness),tmp],text=True,capture_output=True)
        if r.returncode:raise SystemExit(r.stdout+r.stderr)
        for n,t,record in zip(NAMES,trees,checks):
            data=(temp/n).read_bytes()
            assert data==b''.join(wire(v).to_bytes(2,'little') for v in t)
            record['decoded_bytes']=len(data)
            record['decoded_sha256']=digest(data)
        elapsed=monotonic()-start
        k=temp/'KernelPrefix.lean'
        proofs=[]
        # The same kernel test checks 64 consecutive tokens per case, crossing the first 512-bit word.
        for i,t in enumerate(trees,1):
            xs=','.join(map(str,[wire(x) for x in t[:64]]))
            proofs.append(f'theorem prefix{i} : readPrefix W40Numerals.h{i} 64 {{}} = some [{xs}] := by decide +kernel\n#print axioms prefix{i}')
        to_check=source+"""
private def readPrefix (src : W40Numerals.Tape) : Nat → W40Numerals.Cursor → Option (List Nat)
  | 0, _ => some []
  | n+1, s => do
    let (v,t) ← W40Numerals.next src 0 s
    let tail ← readPrefix src n t
    return v :: tail
"""+'\n'.join(proofs)+'\n'
        k.write_text(to_check)
        start=monotonic()
        kernel=subprocess.run([a.lean,'-j1',str(k)],text=True,capture_output=True)
        if kernel.returncode:raise SystemExit(kernel.stdout+kernel.stderr)
        receipt={'source_sha256':digest(source.encode()),'source_bytes':len(source.encode()),
            'submission_headroom_bytes':524288-len(source.encode()),'decision_width_bits':width,
            'lean_version':subprocess.check_output([a.lean,'--version'],text=True).strip(),
            'roundtrip_command':'lean -j1 --run AllNumerals.lean OUTPUT_DIR','roundtrip_exit':r.returncode,
            'roundtrip_seconds':round(elapsed,3),'roundtrip_stdout':r.stdout,'roundtrip_stderr':r.stderr,
            'kernel_prefix_command':'lean -j1 KernelPrefix.lean','kernel_prefix_exit':kernel.returncode,
            'kernel_prefix_sha256':digest(to_check.encode()),'prefix_tokens_per_case':64,
            'kernel_prefix_seconds':round(monotonic()-start,3),'kernel_prefix_stdout':kernel.stdout,
            'kernel_prefix_stderr':kernel.stderr,'cases':checks}
        (a.output/'numeral-verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
        print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
