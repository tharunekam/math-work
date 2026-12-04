"""Build and exercise the certified radix-column interpreter on the four canonical cases."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'packed'))
from submission_source import make, body
from assemble import sources

def generate(out):
    out.mkdir(parents=True,exist_ok=True)
    sources(out)
    src = make(standalone=True,compute=True)
    head = src.index('namespace W40PackedBoard')
    tail = src.index('namespace W40Numerals',head)
    replacement = ''.join(body(out / (n+'.lean')) for n in ['Columns','RadixBoard','RadixRows','RadixCheck'])
    src = (src[:head]+replacement+src[tail:]).replace('W40PackedBoard','W40RadixBoard')
    src += '''
def main (args : List String) : IO UInt32 := do
  let [x] := args | return 2
  let result := match x.toNat? with
    | some 1 => run1
    | some 2 => run2
    | some 3 => run3
    | some 4 => run4
    | _ => false
  IO.println result
  return if result then 0 else 1
'''
    return src

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path)
    parser.add_argument('leanbin',type=Path)
    parser.add_argument('receipt',type=Path)
    parser.add_argument('--cases',nargs='+',type=int,default=[1,2,3,4], choices=range(1,5))
    args=parser.parse_args()
    dest=args.build.resolve()
    lean=args.leanbin.resolve()
    dest.mkdir(parents=True,exist_ok=True)
    src=generate(dest)
    (dest/'Bench.lean').write_text(src)
    receipt=dict(source_sha256=hashlib.sha256(src.encode()).hexdigest(), bytes=len(src.encode()), version=subprocess.check_output([lean/'lean','--version'],text=True).strip(),results=[])
    for command in [[lean/'lean','-j1','-DElab.async=false','-c','Bench.c','Bench.lean'],[lean/'leanc','-O2','Bench.c','-o','Bench']]+[[dest/'Bench',str(i)] for i in args.cases]:
        start=monotonic()
        p=subprocess.run(command,cwd=dest,env=os.environ,capture_output=True,text=True)
        receipt['results'].append(dict(command=list(map(str,command)),exit_code=p.returncode,elapsed_seconds=round(monotonic()-start,3),stdout=p.stdout,stderr=p.stderr))
        args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
        if p.returncode:sys.exit(p.returncode)

if __name__=='__main__':
    main()
