"""Run both registered donor checks on one clean submission-fork commit."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

PARENT = 'Erdos1052.erdos_1052.R2.H2.R1.H2.R4'
REDUCTION = PARENT + '.H2.R1'
FILES = ['reductions/' + REDUCTION + '.lean', 'proofs/' + REDUCTION + '.H1.lean']
FC = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
GUARDS = ['tools/check.sh', 'tools/lint.py', 'tools/oma_audit.lean', 'tools/oma_stage.lean',
          'tools/proof_checkout.py', 'data/catalog.json']
ANCESTRY = ['reductions/Erdos1052.erdos_1052.R2.lean',
            'reductions/Erdos1052.erdos_1052.R2.H2.R1.lean', 'reductions/' + PARENT + '.lean']

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

def configure(formal):
    path = formal / 'lakefile.toml'
    cfg = path.read_text()
    for library in ['OMAReductions', 'OMAStatements']:
        (formal / library).mkdir(exist_ok=True)
        if 'name = "' + library + '"' not in cfg:
            cfg += (f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n'
                    'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    path.write_text(cfg)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ['repo','formal','binding','out']:ap.add_argument('--'+name,type=Path,required=True)
    ap.add_argument('--prewarmed',action='store_true',help='require a genuine existing Lake build of the R4 ancestor')
    args = ap.parse_args()
    repo, formal, out = (x.resolve() for x in [args.repo,args.formal,args.out])
    out.mkdir(parents=True,exist_ok=True)
    binding=json.loads(args.binding.read_text())
    head,base=binding['head'],binding['base']
    assert git(repo,'rev-parse','HEAD').decode().strip()==head
    assert git(repo,'rev-parse',head+'^').decode().strip()==base
    expected={tuple(['A',x]) for x in FILES}
    actual={tuple(l.split('\t')) for l in git(repo,'diff','--name-status',base,head).decode().splitlines()}
    assert expected==actual,(expected,actual)
    assert git(formal,'rev-parse','HEAD').decode().strip()==FC
    assert git(formal/'.lake/packages/mathlib','rev-parse','HEAD').decode().strip()==MATHLIB
    assert json.loads((repo/'data/catalog.json').read_bytes())['meta']['upstreamCommit']==FC
    assert (formal/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
    ver=subprocess.check_output(['lean','--version'],text=True).strip()
    assert LEAN in ver
    env=dict(os.environ,OMA_FC=str(formal))
    # All required candidate and ancestor inputs are explicitly byte-checked against Git
    # below. The upstream default staging mode reads just this sparse worktree.
    env.pop('OMA_CHECK_GIT_SOURCE',None)
    for key in ['OMA_FC_TEMPLATE','OMA_FC_SHARED_SOURCES','LEAN_PATH']:env.pop(key,None)
    receipt=dict(session='sess-20261209-0345-5911',canonical_base=base,submission_head=head,
                 formal=FC,mathlib=MATHLIB,lean=ver,inputs={},commands=[],accepted=[])
    def save():
        (out/'stock-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    for p in GUARDS+ANCESTRY+FILES:
        data=git(repo,'show',head+':'+p)
        if p not in FILES:assert git(repo,'show',base+':'+p)==data,p
        disk=repo/p
        if not disk.exists():
            subprocess.run(['git','-C',str(repo),'restore','--ignore-skip-worktree-bits','--source=HEAD','--',p],check=True)
        assert disk.read_bytes()==data,p
        blob=git(repo,'rev-parse',head+':'+p).decode().strip()
        filehash=sha256(data).hexdigest()
        if p in FILES:assert filehash==binding['sha256'][p],p
        receipt['inputs'][p]=dict(git_blob=blob,bytes=len(data),sha256=filehash)
    save()
    def run(tag,cmd,cwd):
        start=datetime.now(timezone.utc).isoformat()
        t=time.monotonic()
        with (out/(tag+'.stdout')).open('wb') as stdout,(out/(tag+'.stderr')).open('wb') as stderr:
            rc=subprocess.call(cmd,cwd=cwd,env=env,stdout=stdout,stderr=stderr)
        receipt['commands'].append(dict(tag=tag,command=list(map(str,cmd)),cwd=str(cwd),start_utc=start,
                                        seconds=round(time.monotonic()-t,3),exit=rc))
        save()
        if rc:raise SystemExit(rc)
    configure(formal)
    module='OMAReductions.R_'+PARENT.replace('.','_')
    run('stage-parent',['lean','--run',str(repo/'tools/oma_stage.lean'),str(repo),module],formal)
    run('build-parent',['lake','build',*(['--no-build'] if args.prewarmed else []),module],formal)
    for path,kind in zip(FILES,['reduction','proof']):
        if kind == 'proof':
            # Only warm the new registered ancestor after its own stock acceptance.
            child_parent = 'OMAReductions.R_' + REDUCTION.replace('.', '_')
            run('stage-accepted-reduction', ['lean','--run',str(repo/'tools/oma_stage.lean'),str(repo),child_parent], formal)
            run('build-accepted-reduction', ['lake','build',child_parent], formal)
        verdict=out/(kind+'-verdict.json')
        run('check-'+kind,['bash','tools/check.sh',path,str(verdict)],repo)
        info=json.loads(verdict.read_bytes())
        expected_type = 'reduction' if kind == 'reduction' else 'step'
        expected_theorem = 'OMA.R_' + REDUCTION.replace('.', '_') + '.main' if kind == 'reduction' else 'OMA.solution'
        expected_target = 'OMA.R_' + (PARENT.replace('.', '_') + '.H2' if kind == 'reduction' else REDUCTION.replace('.', '_') + '.H1')
        assert info['verdict'] == 'accepted' and info['ok'], info
        assert (info['type'], info['theorem'], info['target']) == (expected_type, expected_theorem, expected_target), info
        assert 'warning:' not in info.get('log','').lower(),info
        receipt['accepted'].append(dict(path=path,theorem=info['theorem'],target=info['target'],
                                        verdict_sha256=sha256(verdict.read_bytes()).hexdigest()))
        save()

if __name__=='__main__':main()
