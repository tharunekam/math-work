"""Verify the two clean commits, using the official checker on each individual change."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

RESULTS = Path('results').resolve()
PACKET = Path('evidence/research/math-fleet/workers/w154/valuation53/official-h4r3').resolve()
REQUEST = PACKET / 'check/request.json'
TOOLS = ('tools/check.sh', 'tools/proof_checkout.py', 'tools/lint.py', 'tools/oma_stage.lean', 'data/catalog.json')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def git(repo, *args):
    return subprocess.check_output(['git','-C',str(repo),*args]).decode().rstrip('\n')


def digest(content):
    return hashlib.sha256(content).hexdigest()


def save(dest, doc):
    dest.write_text(json.dumps(doc,indent=2,ensure_ascii=False)+'\n')


def prepare(req):
    check(git('evidence','rev-parse','HEAD')==os.environ['GITHUB_SHA'],'wrong evidence')
    check(git('checker','rev-parse','HEAD')==req['base'],'wrong upstream base')
    check(json.loads(Path('checker/data/catalog.json').read_bytes())['meta']['upstreamCommit']==req['formal'],'wrong formal pin')
    check(req['checker_tools']=={k:git('checker','rev-parse',req['base']+':'+k) for k in TOOLS},'wrong official tools')
    archive = PACKET/'check/clean.bundle'
    check(digest(archive.read_bytes())==req['bundle_sha256'],'wrong bundle')
    git('checker','bundle','verify',str(archive))
    check(git('checker','bundle','list-heads',str(archive))==req['head']+' '+req['ref'],'wrong advertised branch')
    git('checker','fetch','--no-tags',str(archive),req['ref'])
    check(git('checker','rev-parse','FETCH_HEAD')==req['head'],'wrong restored head')
    evidence = PACKET.relative_to(Path('evidence').resolve()).as_posix()
    check(len(req['sources'])==2,'expected one reduction and one proof')
    rid=Path(req['sources'][0]['path']).stem
    check(re.fullmatch(r'Erdos1052\.erdos_1052(?:\.R[0-9]+\.H[1-4])+\.R3',rid),'invalid reduction id')
    expected=['reductions/'+rid+'.lean','proofs/'+rid+'.H1.lean']
    parent=req['base']
    for path,row in zip(expected,req['sources'],strict=True):
        rev=row['commit']
        data=(PACKET/path).read_bytes()
        check(row['path']==path and len(data)==row['bytes'] and digest(data)==row['sha256'],'wrong archived source')
        check(git('evidence','rev-parse','HEAD:'+evidence+'/'+path)==row['blob'],'evidence tree bytes differ')
        check(git('checker','rev-parse',rev+':'+path)==row['blob'],'clean tree bytes differ')
        check(git('checker','rev-parse',rev+'^{tree}')==row['tree'],'tree differs')
        check(git('checker','show','-s','--format=%P',rev)==parent==row['parent'],'wrong commit parent')
        check(git('checker','diff','--no-renames','--name-status',parent,rev)=='A\t'+path,'unexpected file changes')
        parent=rev
    check(parent==req['head'],'wrong final commit')
    RESULTS.mkdir(exist_ok=True)
    (RESULTS/'request.json').write_bytes(REQUEST.read_bytes())


def capture(dest,name,args):
    started=time.monotonic()
    with (dest/(name+'.stdout')).open('wb') as out, (dest/(name+'.stderr')).open('wb') as err:
        result=subprocess.run(args,cwd='checker',stdout=out,stderr=err,check=False)
    save(dest/(name+'-command.json'),{'argv':args,'exit':result.returncode,'elapsed_seconds':round(time.monotonic()-started,3)})
    return result.returncode


def axioms(log,theorem):
    tail=re.split(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$',log)
    check(len(tail)>1,'missing official audit marker')
    report=' '.join(tail[-1].split())
    if report==f"'{theorem}' does not depend on any axioms":
        return []
    prefix=re.escape("'"+theorem+"' depends on axioms: ")
    m=re.fullmatch(prefix+r'\[([^\]]+)\]',report)
    check(m,'wrong named axiom report')
    result=[s.strip() for s in m[1].split(',')]
    check(len(set(result))==len(result) and set(result)<=ALLOWED,'unapproved or duplicate axiom')
    return result


def verify(req):
    manifest=Path('formal/lake-manifest.json').read_bytes()
    check(git('formal','rev-parse','HEAD')==req['formal'],'wrong formal revision')
    check(digest(manifest)=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9','wrong package manifest')
    versions={x['name']:x['rev'] for x in json.loads(manifest)['packages']}
    for package,pin in versions.items():
        check(git(Path('formal/.lake/packages')/package,'rev-parse','HEAD')==pin,'wrong package '+package)
    lean=(RESULTS/'lean-version.txt').read_text().strip()
    check('version 4.33.1' in lean and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean,'wrong Lean')
    summary={'run':os.environ['GITHUB_RUN_ID'],'attempt':os.environ['GITHUB_RUN_ATTEMPT'],'evidence':os.environ['GITHUB_SHA'],
             'base':req['base'],'head':req['head'],'formal':req['formal'],'packages':versions,'lean':lean,'files':[],'all_passed':False}
    save(RESULTS/'summary.json',summary)
    for row in req['sources']:
        path=row['path'];directory=path.split('/')[0];dest=RESULTS/directory;dest.mkdir(exist_ok=True)
        result={**row,'accepted':False};summary['files'].append(result)
        try:
            git('checker','switch','--detach',row['commit'])
            git('checker','restore','--ignore-skip-worktree-bits','--source=HEAD','--worktree','--',path)
            content=(Path('checker')/path).read_bytes();(dest/'submitted.lean').write_bytes(content)
            check(content==(PACKET/path).read_bytes() and digest(content)==row['sha256'],'worktree submission differs')
            a=capture(dest,'checkout',['python3','-I','tools/proof_checkout.py',path]);b=capture(dest,'lint',['python3','-I','tools/lint.py',path,'data/catalog.json'])
            c=capture(dest,'checker',['bash','tools/check.sh',path,str(dest/'verdict.json')]);check([a,b,c]==[0,0,0],'canonical command failed')
            lint=json.loads((dest/'lint.stdout').read_bytes());raw=(dest/'verdict.json').read_bytes();verdict=json.loads(raw)
            targetId=Path(path).stem;parent=targetId.rsplit('.',1)[0];module=lambda s:'OMA.R_'+s.replace('.','_')
            if directory=='proofs': expected={'type':'step','problem':targetId,'polarity':'proof','theorem':'OMA.solution','target':module(parent)+'.H1'}
            else:
                stem,step=parent.rsplit('.',1)
                expected={'type':'reduction','theorem':module(targetId)+'.main','target':module(stem)+'.'+step}
            fixture=json.loads((PACKET/'check'/(directory+'-lint.json')).read_bytes())
            check(lint==fixture and all(verdict.get(k)==v for k,v in fixture.items()),'official lint differs from the pinned static replay')
            if directory=='reductions':
                check(len(lint.get('hypotheses',[]))==2,'expected two fitted hypotheses')
            for item in [lint,verdict]:
                check(item['ok'] is True and item['file']==path and all(item.get(k)==v for k,v in expected.items()),'wrong official statement')
            check(verdict['verdict']=='accepted' and 'kernel accepted' in verdict['reason'],'unaccepted verdict')
            check(not re.search(r'(?m)^.*:\d+:\d+: warning:',verdict['log']),'compiler emitted a warning')
            result.update(accepted=True,target=verdict['target'],theorem=verdict['theorem'],axioms=axioms(verdict['log'],verdict['theorem']),verdict_sha256=digest(raw))
        except (ValueError,KeyError,OSError,subprocess.SubprocessError) as error:
            result['accepted']=False;result['error']=str(error)
        save(RESULTS/'summary.json',summary)
        print(path,result['accepted'],result.get('error',''),flush=True)
        if not result['accepted']:
            for name in ('verdict.json','checker.stderr','checker.stdout','checkout.stderr','lint.stderr'):
                diagnostic=dest/name
                if diagnostic.is_file():
                    print(name,diagnostic.read_text(errors='replace')[-16000:],flush=True)
    summary['all_passed']=all(x['accepted'] for x in summary['files']);save(RESULTS/'summary.json',summary)
    check(summary['all_passed'],'one or more official checks failed')


if __name__=='__main__':
    req=json.loads(REQUEST.read_bytes());{'prepare':prepare,'verify':verify}[sys.argv[1]](req)
