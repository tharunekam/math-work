"""Check the registered uniform dyadic reduction on an isolated one-file commit at the canonical base."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


T='opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R2'
P='reductions/opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R2.lean'
TARGET='OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H2'
THEOREM='OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R2.main'
PACKET=Path(__file__).resolve().parent
REQ=json.loads((PACKET/'request.json').read_bytes())
OUT=Path('results').resolve()
FORMAL='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(repo,*a):return subprocess.check_output(['git','-C',str(repo),*a]).decode().rstrip('\n')
def check(b,msg):
    if not b:raise ValueError(msg)
def save(name,o):(OUT/name).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n')
def capture(name,args,cwd):
    start=time.monotonic()
    with (OUT/(name+'.stdout')).open('wb') as out,(OUT/(name+'.stderr')).open('wb') as err:
        p=subprocess.run(args,cwd=cwd,stdout=out,stderr=err)
    save(name+'-command.json',{'argv':args,'exit':p.returncode,'seconds':round(time.monotonic()-start,3)})
    return p.returncode
def prepare():
    OUT.mkdir(exist_ok=True)
    check(git('evidence','rev-parse','HEAD')==os.environ['GITHUB_SHA'],'wrong evidence commit')
    base=REQ['base']
    check(git('checker','rev-parse','HEAD')==base,'wrong canonical base')
    check(not git('checker','ls-tree',base,'--',P),'proof already exists at the canonical base')
    data=(PACKET/P).read_bytes()
    check(REQ['path']==P and REQ['sha256']==sha(data) and REQ['bytes']==len(data),'incorrect source')
    check(REQ['checker_tools']=={p:git('checker','rev-parse',base+':'+p) for p in REQ['checker_tools']},'canonical tools changed')
    check(json.loads(Path('checker/data/catalog.json').read_bytes())['meta']['upstreamCommit']==FORMAL,'wrong formal catalog')
    dst=Path('checker')/P;dst.parent.mkdir(exist_ok=True);dst.write_bytes(data)
    git('checker','add','--sparse','--',P)
    git('checker','-c','user.name=tharunekam','-c','user.email=tharunekam@users.noreply.github.com','-c','commit.gpgSign=false',
        'commit','-qm','Reduce integer-density hardness to a uniform program on a dyadic sequence')
    commit=git('checker','rev-parse','HEAD')
    check(git('checker','show','-s','--format=%P',commit)==base,'single clean parent required')
    check(git('checker','diff','--no-renames','--name-status',base,commit)=='A\t'+P,'unexpected tree changes')
    blob=git('checker','rev-parse',commit+':'+P)
    check(blob==REQ['blob'],'wrong clean Git blob')
    (OUT/'submitted.lean').write_bytes(data);(OUT/'request.json').write_bytes((PACKET/'request.json').read_bytes())
    (OUT/'attribution.json').write_bytes((PACKET/'attribution.json').read_bytes())
    ref='refs/heads/verified/uniform-dyadic-r2'
    git('checker','update-ref',ref,commit,'0'*40)
    git('checker','bundle','create',str(OUT/'submission.bundle'),ref,'^'+base)
    git('checker','bundle','verify',str(OUT/'submission.bundle'))
    save('git.json',{'base':base,'commit':commit,'tree':git('checker','rev-parse',commit+'^{tree}'),'blob':blob,'path':P,
                     'evidence':os.environ['GITHUB_SHA'],'bundle_sha256':sha((OUT/'submission.bundle').read_bytes())})
def verify():
    check(git('formal','rev-parse','HEAD')==FORMAL,'incorrect formal checkout')
    manifest=Path('formal/lake-manifest.json').read_bytes()
    check(sha(manifest)=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9','bad formal manifest')
    pins={i['name']:i['rev'] for i in json.loads(manifest)['packages']}
    check(pins['mathlib']==MATHLIB and all(git(Path('formal/.lake/packages')/k,'rev-parse','HEAD')==v for k,v in pins.items()),'wrong dependencies')
    check('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in (OUT/'lean-version.txt').read_text(),'wrong Lean')
    save('versions.json',{'formal':FORMAL,'dependencies':pins})
    codes=[capture('checkout',['python3','-I','tools/proof_checkout.py',P],'checker'),
           capture('lint',['python3','-I','tools/lint.py',P,'data/catalog.json'],'checker'),
           capture('checker',['bash','tools/check.sh',P,str(OUT/'verdict.json')],'checker')]
    raw=(OUT/'verdict.json').read_bytes();v=json.loads(raw);lint=json.loads((OUT/'lint.stdout').read_bytes())
    print('Canonical verdict',v.get('verdict'),v.get('reason'),v.get('log',''),flush=True)
    # Preserve full *separate* elaborator diagnostics when the official verdict's log has truncated them.
    if codes[-1]!=0 and codes[1]==0:
        diagnost=Path('formal/W401Diagnostic.lean')
        diagnost.write_bytes((PACKET/P).read_bytes())
        capture('elaboration-diagnostic',['timeout','600','lake','env','lean','--json',diagnost.name],'formal')
    check(codes==[0,0,0],'official command failed: '+str(codes))
    for result in [v,lint]:
        expected={'ok':True,'file':P,'type':'reduction','problem':T,'polarity':'proof','theorem':THEOREM,'target':TARGET}
        check(all(result.get(k)==val for k,val in expected.items()),'incorrect target, theorem or verdict metadata')
    expected_lint=json.loads((PACKET/'lint.json').read_bytes())
    check(lint==expected_lint and v['hypotheses']==expected_lint['hypotheses'],'unexpected registered hypotheses')
    check(v['verdict']=='accepted' and 'kernel accepted' in v['reason'],'missing accepted kernel verdict')
    check(not re.search(r'(?m)^.*:\d+:\d+: warning:',v['log']),'Lean reported a warning')
    parts=re.split(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$',v['log']);check(len(parts)==2,'missing or repeated official audit marker')
    report=' '.join(parts[-1].split());m=re.fullmatch(re.escape("'"+THEOREM+"' depends on axioms: ")+r"\[([^\]]+)\]",report)
    if report=="'"+THEOREM+"' does not depend on any axioms":axs=[]
    else:
        check(m is not None,'invalid audited axiom line');axs=[p.strip() for p in m[1].split(',')]
    check(len(set(axs))==len(axs) and set(axs)<={'propext','Classical.choice','Quot.sound'},'nonstandard axioms')
    save('receipt.json',{'run':os.environ['GITHUB_RUN_ID'],'attempt':os.environ['GITHUB_RUN_ATTEMPT'],'checked':True,
                         'target':TARGET,'path':P,'axioms':axs,'verdict_sha256':sha(raw),'source_sha256':REQ['sha256']})
if __name__=='__main__':{'prepare':prepare,'verify':verify}[sys.argv[1]]()
