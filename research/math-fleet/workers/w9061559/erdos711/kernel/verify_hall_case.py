"""Rebuild the finite Hall obstruction from its witness, then run stock Lean and audit the outputs."""
import hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
cert=Path(sys.argv[2]).resolve()
dest=Path(sys.argv[3]).resolve()
data=json.loads(cert.read_bytes())
n=int(data['n']);case=f'Hall{n}'
def digest(b):return hashlib.sha256(b).hexdigest()
def run(cmd,cwd,env):
    r=subprocess.run([str(x) for x in cmd],cwd=cwd,env=env,capture_output=True,text=True)
    item={'command':[str(x) for x in cmd],'stdout':r.stdout,'stderr':r.stderr,'exit_code':r.returncode}
    if r.returncode:raise RuntimeError(item)
    return item
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    env={**os.environ,'LEAN_PATH':str(work)}
    version=run([lean,'--version'],work,env)
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version['stdout']
    run([sys.executable,root/'generate_hall_case.py',cert,work/f'{case}.lean'],work,env)
    if (root/f'{case}.lean').exists():assert (root/f'{case}.lean').read_bytes()==(work/f'{case}.lean').read_bytes()
    for module in ('HallCertificate','ProgressionCertificate'):shutil.copyfile(root/f'{module}.lean',work/f'{module}.lean')
    mods=['HallCertificate','ProgressionCertificate',case]
    report={'type':'standalone Lean kernel verification of a finite Erdos 711 lower bound','official_catalog_checker':False,'lean':version,'input_json_sha256':digest(cert.read_bytes()),'sources':{},'runs':[]}
    for module in mods:
        src=work/f'{module}.lean'
        b=src.read_bytes()
        assert not re.search(rb'\b(sorry|admit|axiom|unsafe)\b',b)
        report['sources'][src.name]=digest(b)
        report['runs'].append(run([lean,'-j1','-M700','-o',f'{module}.olean',src.name],work,env))
    audits=['WindowCertificate.noTupleOfCertificate','WindowCertificate.coverProgression',f'WindowCertificate.Case{n}.no_tuple',f'WindowCertificate.Case{n}.minimum_length_bound']
    (work/'Audit.lean').write_text(f'import {case}\n'+''.join('#print axioms '+decl+'\n' for decl in audits))
    audit=run([lean,'-j1','-M700','Audit.lean'],work,env)
    for decl in audits:
        line=next(x for x in audit['stdout'].splitlines() if "'"+decl+"'" in x)
        ax=re.search(r'depends on axioms: \[([^\]]*)\]',line)
        assert 'does not depend on any axioms' in line or ax and set(ax.group(1).split(', '))<={'propext','Classical.choice','Quot.sound'}
    report.update(audit=audit,n=n,m=str(data['offset']),failed_open_length=int(data['slots'])+1,minimum_open_length_at_least=int(data['slots'])+2,rows=len(data['rows']),positions=len(data['neighbor_positions']))
    dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('n','m','failed_open_length','minimum_open_length_at_least','rows','positions')}))
