#!/usr/bin/env python3
"""Kernel-compare every archived base price with the actual program's configuration.

Use --row-dir for the directory containing HeaderFixed.olean and --archive for
the row-arithmetic.jsonl.gz archive. Each theorem quantifies over its terminal
list, since those values do not enter the fixed-price arithmetic.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip,json,os,shutil,subprocess,time
from itertools import islice

def main():
    ap=ArgumentParser(description=__doc__)
    for f in ('archive','row-dir','work'):ap.add_argument('--'+f,type=Path,required=True)
    ap.add_argument('--lean',default='lean');opt=ap.parse_args()
    work=opt.work.resolve();work.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(work),str(opt.row_dir.resolve()),env.get('LEAN_PATH','')])
    ln=shutil.which(opt.lean) or opt.lean;version=subprocess.check_output([ln,'--version'],env=env,text=True)
    if '4.33.1' not in version or '819816b2e0a3' not in version:raise ValueError('Unexpected Lean release.')
    src_sha=sha256(opt.archive.read_bytes()).hexdigest()
    recfile=work/'header-comparisons.json';receipt={'source_archive':src_sha,'lean':version,'chunks':[]}
    if recfile.exists():receipt=json.loads(recfile.read_text())
    if receipt['source_archive']!=src_sha:raise ValueError('Archive changed since previous pass.')
    old={r['name']:r for r in receipt['chunks'] if r['exit_code']==0}
    check='''module
prelude
public import HeaderFixed
@[expose] public section
namespace WitegRegisteredHeaders
open WitegPruneArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    prefix=['flock',env['WITEG_LEAN_LOCK']] if env.get('WITEG_LEAN_LOCK') else []
    def batches():
        with gzip.open(opt.archive,'rt') as src:
            while part := list(islice(src,10)):
                yield [json.loads(line) for line in part]
    for i,part in enumerate(batches()):
        name=f'HeaderSet{i:03d}';text=check
        for r in part:
            w=r['w'];e=r['Z_exp'];b=str(r['residue']).lower();n,d=r['baseTail']
            text+=f'''
/-- This checks the price independently of the terminal list. -/
theorem header_{w} (terminals : List Nat) :
    let h : Header := ⟨{w},{e},{b},terminals,⟨{n},{d}⟩⟩
    h.baseTail.eqv (runtimeFixedPrice h) = true ∧ (runtimeConfig h).valid = true := by
  change (⟨{n},{d}⟩ : Ratio).eqv (runtimeFixedPrice ⟨{w},{e},{b},[],⟨{n},{d}⟩⟩) = true ∧
    (runtimeConfig ⟨{w},{e},{b},[],⟨{n},{d}⟩⟩).valid = true
  decide +kernel
#print axioms header_{w}
'''
        text+='end WitegRegisteredHeaders\n';path=work/(name+'.lean');path.write_text(text);h=sha256(text.encode()).hexdigest()
        if name in old:
            if old[name]['source_sha256']!=h:raise ValueError(f'Changed source {name}')
            continue
        start=time.monotonic();proc=subprocess.run(prefix+[ln,'-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',path.name],cwd=work,env=env,capture_output=True,text=True)
        receipt['chunks'].append({'name':name,'bases':[r['w'] for r in part],'source_sha256':h,'seconds':round(time.monotonic()-start,3),'exit_code':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr});recfile.write_text(json.dumps(receipt,indent=2)+'\n')
        print(name,len(part),proc.returncode,proc.stdout[:120],flush=True);proc.check_returncode()
if __name__=='__main__':main()
