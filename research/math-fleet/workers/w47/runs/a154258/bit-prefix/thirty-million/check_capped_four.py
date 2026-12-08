"""Check smaller windows of the original four-million prime mask using a 121397 shift budget."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from make_segments import prime_bytes

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--build',type=Path,required=True)
    ap.add_argument('--lean',type=Path,required=True)
    ap.add_argument('--lean-path',required=True)
    ap.add_argument('--receipts',type=Path,required=True)
    args=ap.parse_args()
    build=args.build.resolve()
    receipts=args.receipts.resolve()
    receipts.mkdir(exist_ok=True,parents=True)
    root=Path(__file__).resolve().parent
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    env=dict(os.environ,LEAN_PATH=args.lean_path)

    def compile(name,source,deps):
        path=build/(name+'.lean')
        out=build/(name+'.olean')
        path.write_bytes(source)
        digest=hashlib.sha256(source).hexdigest()
        evidence=receipts/(name+'.json')
        if out.exists() and evidence.exists():
            cached=json.loads(evidence.read_bytes())
            if (cached['source_sha256']==digest and cached['dependencies']==deps
                    and cached['lean']==version and cached['olean_sha256']==hashlib.sha256(out.read_bytes()).hexdigest()):
                return cached['olean_sha256']
        cmd=[str(args.lean),'-j1','-M1600','-DwarningAsError=true','-o',out.name,path.name]
        start=time.monotonic()
        process=subprocess.run(cmd,env=env,cwd=build,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(name,process.returncode,round(time.monotonic()-start,2),flush=True)
        if process.returncode:
            raise RuntimeError((name,process.returncode,process.stdout))
        audits=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",process.stdout)
        expected=set(re.findall(r'^#print axioms (\w+)',source.decode(),re.M))
        assert expected and expected=={name.split('.')[-1] for name,_ in audits}
        assert all(set(re.findall(r'[\w.]+',names))<={'propext','Quot.sound','Classical.choice'} for _,names in audits)
        result=dict(module=name,lean=version,source_sha256=digest,olean_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
                    command=cmd,lean_path=args.lean_path,exit_code=process.returncode,dependencies=deps,
                    stdout=process.stdout,seconds=round(time.monotonic()-start,3))
        evidence.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        return result['olean_sha256']

    deps={}
    for name in ['CroppedBitBasis','CappedFourRows','CappedFourWindow']:
        deps[name]=compile(name,(root/(name+'.lean')).read_bytes(),dict(deps))
    end=4_004_000
    prime=int.from_bytes(prime_bytes(end),'little')
    windows=[]
    for start in range(5,end+1,100_000):
        last=min(start+99_999,end)
        origin=max(0,start-121397)//8*8
        lo,hi=start-origin,last-origin
        flags=(prime>>origin)&((1<<(hi+1))-1)
        module=f'CappedSlice{start}'
        source=f'''module
prelude
public import CappedFourWindow
import Init.Tactics
public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits.Cert4004000 A154258.Bits.Cert4004000.Basis
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private def flags : Nat := 0x{flags:x}
private theorem mask_bytes : flags = (P >>> {origin}) &&& (2^({hi}+1)-1) := by decide +kernel
private theorem covered : coverTest flags {lo} {hi} cappedRows = true := by decide +kernel
theorem slice_{start} : CappedFourRange {start} {last} := by
  intro n low high
  exact from_four_window mask_bytes covered low high (by omega)
#print axioms slice_{start}
end A154258.SegmentedPrimeCover
'''
        digest=compile(module,source.encode(),{'CappedFourWindow':deps['CappedFourWindow']})
        windows.append((module,f'slice_{start}',last,digest))
    def combine(rows):
        if len(rows)==1:
            return rows[0][1]
        cut=len(rows)//2
        return f'(join_capped_four (b := {rows[cut-1][2]}) {combine(rows[:cut])} {combine(rows[cut:])})'
    source='module\nprelude\npublic import CappedFourWindow\n'
    source+=''.join('import '+w[0]+'\n' for w in windows)
    source+='\npublic section\nnamespace A154258.SegmentedPrimeCover\n'
    source+='theorem bounded_four_million : CappedFourRange 5 4004000 :=\n  '+combine(windows)+'\n'
    source+='#print axioms bounded_four_million\nend A154258.SegmentedPrimeCover\n'
    joined=compile('BoundedFourMillion',source.encode(),{w[0]:w[3] for w in windows})
    sound=compile('CappedFourSound',(root/'CappedFourSound.lean').read_bytes(),dict(deps))
    exact='''module
prelude
public import CappedFourSound
import BoundedFourMillion
public section
namespace A154258.SegmentedPrimeCover
theorem four_million_budget {n : Nat} (lo : 5 ≤ n) (hi : n ≤ 4004000) :
    CoreBounded 121397 n := bounded_from_capped_four (bounded_four_million n lo hi)
#print axioms four_million_budget
end A154258.SegmentedPrimeCover
'''
    compile('FourMillionBudget',exact.encode(),{'BoundedFourMillion':joined,'CappedFourSound':sound})

if __name__=='__main__':
    main()
