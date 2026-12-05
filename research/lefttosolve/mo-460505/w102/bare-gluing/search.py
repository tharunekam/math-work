"""Check conditional gluing at the zero-host stage, with independent certificate replay."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time
from verify import source_table, replay, add, sub, neg, encode, demand

SOURCE='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
TARGETS=[6,10,22,26,41,65,90,98,111,112,129,135,149,150,154,160,184,185,211,219,229,241,
         248,249,250,257,265,266,271,291,293,294,295,296,297,302,323]
WORKER='research/lefttosolve/mo-460505/w102'
SCOPE=WORKER+'/bare-gluing'
WORKFLOW='.github/workflows/w102-rooted-gluing.yml'
REF='refs/heads/research/math-fleet/w102'
FILES=[SCOPE+'/'+n for n in ('search.py','detect.mjs','discover.mjs','verify.py')]+[WORKFLOW]
HERE=Path(__file__).resolve().parent
CONTROL={'rounds':[[{'first':[0,120,729],'second':[1823,1860,1741],'shared':[120,1860,1298],
                     'glue':[{'seed':[768,851,1092],'shared':[1860,1741,768]}]}]],
         'terminal':{'type':'closed-nine','basis':[1,1293],'triangle':[0,1,1293]}}


def binary(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()


def git(*args,env=None,data=None,check=True):
    return subprocess.run(['git',*args],stdout=subprocess.PIPE,env=env,input=data,check=check)


def rev(spec):
    return git('rev-parse','--verify',spec).stdout.decode().strip()


def latest(sources):
    git('fetch','--quiet','--no-tags','--depth=1','origin',REF)
    tip=rev('FETCH_HEAD')
    for path,blob in sources.items():
        demand(rev(tip+':'+path)==blob,'Changed scientific source '+path)
    return tip


def append_receipt(path,value,tmp,sources):
    body=binary(value);blob=git('hash-object','-w','--stdin',data=body).stdout.decode().strip()
    env={**os.environ,'GIT_INDEX_FILE':str(tmp/'receipt-index')}
    for i in range(8):
        tip=latest(sources)
        if git('ls-tree',tip,'--',path).stdout:
            old=json.loads(git('show',tip+':'+path).stdout)
            demand(old==value,'Conflicting existing immutable receipt')
            return tip
        git('read-tree',tip,env=env)
        git('update-index','--add','--cacheinfo','100644,'+blob+','+path,env=env)
        tree=git('write-tree',env=env).stdout.decode().strip()
        msg='mo-460505: conditional plane gluing '+Path(path).stem
        commit=git('commit-tree',tree,'-p',tip,'-m',msg).stdout.decode().strip()
        if git('push','--porcelain','origin',commit+':'+REF,check=False).returncode==0:return commit
        time.sleep(min(2**i,15))
    raise RuntimeError('Unable to publish immutable result after latest-tip retries')


def via_catalogue(driver,sample):
    base=driver['make_base'](sample)
    D={1:0,neg(1):0}
    for a,b,c in base['long_orbit_seeds']:
        x,y,z=map(encode,(a,b,c));total=add(x,add(y,z))
        for u,v in ((x,y),(y,z),(z,x)):
            d=sub(u,v)
            for side in (d,neg(d)):demand(D.setdefault(side,total)==total,'Inconsistent catalogue')
    return D


def main():
    demand(sys.flags.optimize==0 and not os.environ.get('PYTHONOPTIMIZE'),'Assertions disabled')
    demand(os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']==REF
           and rev('HEAD')==os.environ['GITHUB_SHA'],'Unexpected checkout')
    trigger=os.environ['GITHUB_SHA']
    sources={path:rev(trigger+':'+path) for path in FILES}
    key=sha256(binary(sources)).hexdigest()[:16]
    with tempfile.TemporaryDirectory(prefix='w102-bare-glue-') as td:
        tmp=Path(td);src=tmp/'source';src.mkdir()
        git('fetch','--quiet','--depth=1','--no-tags','origin',SOURCE)
        demand(rev('FETCH_HEAD')==SOURCE,'Catalogue commit mismatch')
        archive=tmp/'source.tar'
        git('archive','--output='+str(archive),SOURCE+':'+WORKER+'/constructions')
        subprocess.run(['tar','-xf',str(archive),'-C',str(src)],check=True)
        cases=json.loads((src/'host-existence-scan.json').read_bytes())['trials']
        demand(sorted(row['initial_survivor_index'] for row in cases if row['status']==0)
               ==sorted(TARGETS+[227]),'Changed zero-host domain')
        driver=runpy.run_path(str(src/'screen-one-bose-orbit.py'))
        # This is a fixed regression replay, never a search on the retired sample.
        demand(replay(source_table(src,227),CONTROL)=='closed-nine','Positive gluing control failed')
        negative=json.loads(json.dumps(CONTROL))
        negative['rounds'][0][0]['glue']=[]
        try:replay(source_table(src,227),negative)
        except ValueError:pass
        else:raise ValueError('The missing bridge must fail the negative control')
        print('Validated required bridge and independent positive/negative controls',flush=True)
        cohort=[]
        for idx in TARGETS:
            path=SCOPE+f'/results/{key}/sample-{idx:03d}.json'
            tip=latest(sources)
            if git('ls-tree',tip,'--',path).stdout:
                row=json.loads(git('show',tip+':'+path).stdout)
                demand(row['sample']==idx and row['source_blobs']==sources and row['catalogue_commit']==SOURCE,
                       'Resume identity mismatch')
                if row['status']=='EXCLUDED':
                    demand(replay(source_table(src,idx),row['certificate'])==row['obstruction'],'Bad prior certificate')
                cohort.append([idx,row['status'],path])
                continue
            D=source_table(src,idx)
            demand(D==via_catalogue(driver,idx),'Factorization and catalogue defect tables differ')
            pairs=sorted(D.items())
            row={'sample':idx,'hosts':[],'catalogue_commit':SOURCE,'trigger_commit':trigger,'source_blobs':sources,
                 'case_sha256':driver['fingerprint'](driver['make_base'](idx)['catalogue']),
                 'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],
                 'signed_table_sha256':sha256(binary(pairs)).hexdigest(),'assigned_signed_directions':len(D),
                 'ambient_completion_proved':False}
            print('Starting bare catalogue index',idx,flush=True)
            try:kind=replay(D,CONTROL)
            except ValueError:
                data=tmp/'input.json';data.write_bytes(binary({'sample':idx,'defects':pairs}))
                try:
                    res=subprocess.run(['node','--max-old-space-size=3072',str(HERE/'discover.mjs'),
                                        str(HERE/'detect.mjs'),str(data)],capture_output=True,check=True,timeout=75)
                except subprocess.TimeoutExpired:
                    row.update(status='UNRESOLVED',reason='75-second adaptive search bound')
                else:
                    proof=json.loads(res.stdout);demand(proof['sample']==idx,'Mismatched discovery output')
                    if 'terminal' in proof:
                        kind=replay(D,proof);row.update(status='EXCLUDED',obstruction=kind,certificate=proof)
                    else:
                        demand('unresolved' in proof,'Incomplete discovery answer')
                        row.update(status='UNRESOLVED',reason=proof['unresolved'],completed_rounds=proof['rounds'],metrics=proof['metrics'])
            else:
                row.update(status='EXCLUDED',obstruction=kind,certificate=CONTROL,route='fixed bridge transfer')
            commit=append_receipt(path,row,tmp,sources)
            print('Published',idx,row['status'],row.get('obstruction',row.get('reason')),commit,flush=True)
            cohort.append([idx,row['status'],path])
        summary={'catalogue_commit':SOURCE,'source_blobs':sources,'samples':cohort,'excluded':sum(r[1]=='EXCLUDED' for r in cohort),
                 'unresolved':sum(r[1]=='UNRESOLVED' for r in cohort),'known_excluded_controls':[227],
                 'ambient_completion_proved':False}
        commit=append_receipt(SCOPE+f'/results/{key}/summary.json',summary,tmp,sources)
        print('Completed 37 other bare samples at',commit,summary['excluded'],'exclusions',flush=True)


if __name__=='__main__':main()
