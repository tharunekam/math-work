"""Compile exact source and audit each exported statement with the pinned Lean 4.33.1 kernel."""
import argparse,datetime,hashlib,json,os,re,shutil,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
exports={'DigitNorm':['decimal_identity','centered_identity'],'ElevenSquareSupport':['square_has_interior','no_binomial_square']}
def digest(b):return hashlib.sha256(b).hexdigest()
def gitblob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',required=True,type=Path);ap.add_argument('--output',required=True,type=Path);ap.add_argument('modules',nargs='+',choices=exports);a=ap.parse_args()
    lean=a.lean.resolve();v=subprocess.check_output([lean,'--version'],text=True).strip();assert 'version 4.33.1' in v
    report={'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':v,'executable_sha256':digest(lean.read_bytes()),'steps':[],'modules':{}}
    with tempfile.TemporaryDirectory(prefix='verify-',dir=D)as td:
        d=Path(td);env=dict(os.environ,LEAN_PATH=str(d))
        def go(cmd):
            start=time.monotonic();p=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True)
            row={'command':['lean',*cmd[1:]],'exit':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'elapsed_seconds':round(time.monotonic()-start,3)};report['steps'].append(row)
            assert p.returncode==0 and not p.stderr and all(s not in p.stdout for s in ('warning:','error:','sorryAx','admit')),row
            return p.stdout
        for mod in a.modules:
            src=(D/(mod+'.lean')).read_bytes();(d/(mod+'.lean')).write_bytes(src)
            go([lean,'-o',mod+'.olean',mod+'.lean'])
            names=['W9061561.'+mod+'.'+n for n in exports[mod]];guard=('prelude\nimport '+mod+'\n'+''.join('#print axioms '+n+'\n'for n in names)).encode();(d/'Guard.lean').write_bytes(guard)
            out=go([lean,'Guard.lean']);assert all(n in out for n in names)
            deps={s for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out)for s in map(str.strip,g.split(',')) if s}
            assert deps<={'propext','Quot.sound','Classical.choice'} and (out.count('depends on axioms:')+out.count('does not depend on any axioms')==len(names)),out
            report['modules'][mod]={'source_git_blob':gitblob(src),'source_sha256':digest(src),'source_bytes':len(src),'olean_sha256':digest((d/(mod+'.olean')).read_bytes()),'guard_source':guard.decode(),'guard_sha256':digest(guard),'exported_theorems':names,'observed_axioms':sorted(deps)}
    report['exit']=0;a.output.write_text(json.dumps(report,indent=2)+'\n');print(report['modules'],flush=True)
if __name__=='__main__':main()
