"""Compile the auxiliary finite matching lemmas and audit every theorem."""
import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
src=Path(__file__).resolve().parent/'WindowResidues.lean'
names=['matching_iff_canLeave','matching_iff_tuple','canLeave_congr','match_iff_residueHit','large_modulus_not_dvd_other','all_windows_iff_cover']
lean=str(Path(sys.argv[1]).resolve())
def run(*args,**opts):
    r=subprocess.run(args,capture_output=True,text=True,**opts)
    return {'argv':list(args),'exit_code':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
with tempfile.TemporaryDirectory() as d:
    path=Path(d)
    data=src.read_bytes()
    (path/src.name).write_bytes(data)
    (path/'Audit.lean').write_text('import WindowResidues\n'+''.join('#print axioms WindowResidues.'+name+'\n' for name in names))
    env={**os.environ,'LEAN_PATH':str(path)}
    version=run(lean,'--version')
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version['stdout']
    compilation=run(lean,'-j1','-o','WindowResidues.olean',src.name,cwd=path,env=env)
    assert compilation['exit_code']==0,compilation
    audit=run(lean,'-j1','Audit.lean',cwd=path,env=env)
    assert audit['exit_code']==0 and not audit['stderr'],audit
    import re
    for n in names:
        line=next(x for x in audit['stdout'].splitlines() if "'WindowResidues."+n+"'" in x)
        ax=re.search(r'depends on axioms: \[([^\]]*)\]',line)
        assert 'does not depend on any axioms' in line or ax and set(ax.group(1).split(', '))<={'propext','Classical.choice','Quot.sound'}
    report={'kind':'standalone Lean 4 kernel verification of six finite matching lemmas','official_checker':False,'source':src.name,'source_sha256':hashlib.sha256(data).hexdigest(),'lean':version,'compilation':compilation,'axiom_audit':audit}
    (src.parent/'verified-core.json').write_text(json.dumps(report,indent=2)+'\n')
    print(audit['stdout'])
