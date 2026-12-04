"""Round-trip every original wire and membership bit, with additional closed kernel examples."""
from pathlib import Path
import argparse
from hashlib import sha256
import json
import os
import subprocess
import time
from compact_wires import module
from encode import inputs

def run(command,directory):
    t=time.monotonic()
    p=subprocess.run(command,cwd=directory,env=dict(os.environ,LEAN_PATH=str(directory)+':'+os.environ.get('LEAN_PATH','')),capture_output=True,text=True)
    if p.returncode:raise RuntimeError(p.stdout+p.stderr)
    return dict(command=list(map(str,command)),exit=p.returncode,seconds=round(time.monotonic()-t,3),stdout=p.stdout,stderr=p.stderr)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('lean',type=Path);p.add_argument('directory',type=Path);p.add_argument('receipt',type=Path)
    args=p.parse_args();lean=args.lean.resolve();directory=args.directory.resolve(); directory.mkdir(parents=True,exist_ok=True)
    rows,_=inputs()
    source=module(rows)
    (directory/'CompactTable.lean').write_text(source)
    comp=run([lean,'-j1','-DElab.async=false','-o','CompactTable.olean','CompactTable.lean'],directory)
    driver='''import CompactTable
open W40CompactData
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "missing output")
  let stream ← IO.FS.Handle.mk file .write
  for i in [:count] do
    let mut mask := 0
    for j in [:4] do
      if member i j then mask := mask + 2^j
    stream.putStrLn (toString (wire i) ++ " " ++ toString mask)
'''
    (directory/'Read.lean').write_text(driver)
    result=run([lean,'-j1','--run','Read.lean','restored.txt'],directory)
    expected=''.join(str(w)+' '+str(m)+'\n' for (_,r,w),m in rows)
    actual=(directory/'restored.txt').read_text()
    assert actual==expected
    sample=[0,1,12,15,16,63,191,192,255,256,1023,1221,4921,8630,14475,len(rows)-1]
    lean_tests='import CompactTable\nopen W40CompactData\n'
    for i in sample:
        (_,_,w),m=rows[i]
        lean_tests+=f'theorem wire{i} : wire {i} = {w} := by decide +kernel\n#print axioms wire{i}\n'
    (directory/'Kernel.lean').write_text(lean_tests)
    tests=run([lean,'-j1','-DElab.async=false','Kernel.lean'],directory)
    out={'rows':len(rows),'bytes':len(source.encode()),'source_sha256':sha256(source.encode()).hexdigest(),'wire_and_mask_readback_sha256':sha256(actual.encode()).hexdigest(),'version':subprocess.check_output([lean,'--version'],text=True).strip(),'module':comp,'readback':result,'kernel_samples':tests}
    args.receipt.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
