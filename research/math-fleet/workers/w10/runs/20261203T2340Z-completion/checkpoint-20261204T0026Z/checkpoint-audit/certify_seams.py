"""Independently replay exhaustive separator lists for each fixed top hole set, without using backbone assumptions."""
import json,sys,lzma,shutil,subprocess,tempfile,hashlib,time
from pathlib import Path
from seam33 import side_encoder
def dump_cnf(p,cls):
    n=max(abs(l) for c in cls for l in c)
    with p.open('w') as w:
        w.write(f'p cnf {n} {len(cls)}\n')
        for c in cls:w.write(' '.join(map(str,c))+' 0\n')
def run(case):
    rn=Path(__file__).resolve().parent
    path=rn.parent/'worker-w10/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937'
    sys.dont_write_bytecode=True;sys.path.insert(0,str(path));from trim import trim
    j=json.loads(Path(f'cap-seams-{case}.json').read_text());cl,tiles,hs,sg=side_encoder(True,5);keys=list(map(tuple,j['key_order']))
    for r,c in j['upper_holes']:cl.append([hs[r,c]])
    for profile in j['raw_profiles']:
        active=set(profile);cl.append([(-sg[k] if i in active else sg[k]) for i,k in enumerate(keys)])
    src=Path(f'seam-cap-cert-{case}.cnf');xz=Path(f'seam-cap-cert-{case}.lrat.xz')
    dump_cnf(src,cl)
    with tempfile.TemporaryDirectory(dir=rn) as tmp:
        raw=Path(tmp)/'raw.lrat';thin=Path(tmp)/'thin.lrat'
        cad='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
        r=subprocess.run([cad,'-q','--lrat','--no-binary',str(src),str(raw)],capture_output=True)
        assert r.returncode==20
        note=trim(raw,src,xz)
        with lzma.open(xz) as ih,thin.open('wb') as oh:shutil.copyfileobj(ih,oh)
        check=subprocess.run(['node',str(path/'check_lrat.mjs'),str(src),str(thin)],capture_output=True,text=True,check=True)
        note['independent_replay']=json.loads(check.stdout);note['case']=case;note['profiles']=len(j['raw_profiles'])
    Path(f'seam-cap-cert-{case}.receipt.json').write_text(json.dumps(note,indent=2))
    print('case',case,'profiles',note['profiles'],'independent',note['independent_replay']['empty'],flush=True)
if __name__=='__main__':
    for i in range(6):run(i)
