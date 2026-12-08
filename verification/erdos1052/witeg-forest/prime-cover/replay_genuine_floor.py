#!/usr/bin/env python3
"""Recheck recorded_le_genuine_floor against the original finite-abundance proofs.

The --row directory is the completed row produced by replay_row.py. --proofs
holds the canonical lemmas sources. --adapter names replay_realized_5849.py,
whose proof_adapter reconstructs the original finite-abundance module around
the computational declarations already defined by the row's Lookup.lean.
"""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json,os,shutil,subprocess

def main():
    ap=ArgumentParser(description=__doc__)
    for arg in ('row','proofs','adapter','work'):ap.add_argument('--'+arg,type=Path,required=True)
    ap.add_argument('--lean',default='lean');args=ap.parse_args()
    src=Path(__file__).resolve().parent;work=args.work.resolve();row=args.row.resolve()
    work.mkdir(parents=True,exist_ok=True)
    for name in ('WitegCapacityIndex','GenuineFloor','GenuineFloorOrder'):
        origin=(args.proofs if name=='WitegCapacityIndex' else src)/(name+'.lean')
        shutil.copyfile(origin,work/(name+'.lean'))
    sp=spec_from_file_location('row_adapter',args.adapter);adapter=module_from_spec(sp);sp.loader.exec_module(adapter)
    f='WitegFiniteAbundance';canonical=(args.proofs/(f+'.lean')).read_text()
    body,_=adapter.proof_adapter(f,canonical,(row/'Lookup.lean').read_text());(work/(f+'.lean')).write_text(body)
    f='WitegSixSlabFloor';canonical=(args.proofs/(f+'.lean')).read_text();(work/(f+'.lean')).write_text('prelude\nimport Init\n'+canonical)
    env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(work),str(row),env.get('LEAN_PATH','')])
    ln=shutil.which(args.lean) or args.lean;ver=subprocess.check_output([ln,'--version'],env=env,text=True)
    if '4.33.1' not in ver or '819816b2e0a3' not in ver:raise ValueError(f'Unexpected toolchain: {ver}')
    lock=env.get('WITEG_LEAN_LOCK');prefix=['flock',lock] if lock else []
    log=[]
    for name in ('WitegCapacityIndex','GenuineFloor','WitegFiniteAbundance','WitegSixSlabFloor','GenuineFloorOrder'):
        p=work/(name+'.lean');r=subprocess.run(prefix+[ln,'-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',p.name],cwd=work,env=env,capture_output=True,text=True)
        log.append({'name':name,'sha256':sha256(p.read_bytes()).hexdigest(),'returncode':r.returncode,'stdout':r.stdout,'stderr':r.stderr})
        (work/'genuine-floor-replay.json').write_text(json.dumps(log,indent=2)+'\n');print(name,r.returncode,r.stdout,r.stderr,flush=True);r.check_returncode()
    if 'WitegPrimePoolCover.recorded_le_genuine_floor' not in log[-1]['stdout']:raise ValueError('Missing final theorem')
if __name__=='__main__':main()
