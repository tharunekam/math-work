"""Regenerate six SAT statements and verify trimmed LRAT, geometry, and positive controls."""
from pathlib import Path
import hashlib
import json
import lzma
import shutil
import subprocess
from prior_model import corner,pair,exact_cover
from system_geometry import problem,prepare
from audit import check_encoding,check_local_controls,check_old_controls,check_global_controls
from vector_counts import counts

ROOT=Path(__file__).resolve().parent
def read(n):
    return json.loads((ROOT/n).read_bytes())
def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        for part in iter(lambda:stream.read(1048576),b''):
            h.update(part)
    return h.hexdigest()
def base(args):
    groups,caps=args
    return (*exact_cover(groups,caps),groups,caps)
def data_for(label):
    if label=='corner9-proof':
        return base((corner(9)[0],[1]))
    if label=='depth12-proof':
        return base(pair(12,12))
    if label=='catalog-proof':
        return problem(cert_pattern=True)
    return problem(region=label.split('-')[0])

if __name__=='__main__':
    assert __debug__, 'Run with assertions enabled'
    out=subprocess.run(['node','project-three.mjs','17'],cwd=ROOT,check=True,stdout=subprocess.PIPE)
    (ROOT/'models'/'corner-enumeration.log').write_bytes(out.stdout)
    table=read('projections-17.json')
    check_local_controls(read('local-controls.json'),table)
    check_old_controls(read('prior-controls.json'))
    check_global_controls(read('global-controls.json'))
    print('662 new local, two earlier edge, and two 241-tile whole-board controls verified.',flush=True)
    for name,ref in read('fixed-hashes.json').items():
        data=data_for(name)
        placements=check_encoding(name,data,table)
        cnf=prepare(name,data)
        assert digest(cnf)==ref['cnf_sha256'],name
        proof=cnf.with_suffix('.lrat')
        with lzma.open(ROOT/'proofs'/(name+'.lrat.xz'),'rb') as src,proof.open('wb') as dest:
            shutil.copyfileobj(src,dest)
        assert digest(proof)==ref['proof_sha256'],name
        result=subprocess.run(['node','check_lrat.mjs',str(cnf),str(proof)],cwd=ROOT,
                              check=True,stdout=subprocess.PIPE)
        verified=json.loads(result.stdout)
        assert verified['empty'] and verified['derived']==ref['retained']
        print(name,placements,'legal placements;',verified['derived'],'RUP steps to empty.',flush=True)
    numbers=counts()
    assert numbers[11][0]==[215,42,1906,263]
    assert numbers[12]==([207,40,1466,205],{0:92,1:60,2:36,3:19})
    print('15-hole vectors after the 12-hole lower bound:',numbers[12],flush=True)
