"""Execute one disjoint range in the W102 bare translated third-point search."""
from hashlib import sha256
from pathlib import Path
import argparse,json,os,subprocess,tempfile,time

W='research/lefttosolve/mo-460505/w102'
D=W+'/bare-gluing/deeper'
S=D+'/positive-323/point-sum-1446'
REF='refs/heads/research/math-fleet/w102'
ORIGINAL='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
WIDE='43632892ae860022331c6357198d9d4972ce89c4'
NEW='a59a3288ec8931a93ea0fbeabf2e2d16be932da9'
OLD='e0205d63d6b81813645f4f2a1efb661d6d45bb11'
THREE='2ba00adb23f9391ac9a403c47d413dee28c68ac0'
REQUEST=S+'/requests/residual-sums.json'
WORKFLOW='.github/workflows/w102-bare-point-sums.yml'
REGIONS=((512,704),(704,896),(896,1088),(1088,1280),(1280,1472),(1472,1664),(1664,1856),(1856,2048),(2048,2187))

def need(ok,why):
    if not ok:raise ValueError(why)

def git(*args,data=None,env=None,check=True):
    return subprocess.run(['git',*args],input=data,env=env,capture_output=True,check=check)

def rev(x):
    return git('rev-parse','--verify',x).stdout.decode().strip()

def tip(trigger):
    git('fetch','--quiet','--no-tags','--depth=1','origin',REF)
    now=rev('FETCH_HEAD')
    for path in (REQUEST,WORKFLOW,S+'/hosted.py',S+'/split-stripes.py',S+'/sum-geometry.py'):
        need(rev(now+':'+path)==rev(trigger+':'+path),'Code or immutable request changed: '+path)
    return now

def read(t,path):
    return git('show',t+':'+path).stdout if git('ls-tree',t,'--',path).stdout else None

def publish(trigger,path,body,temp):
    need(path.startswith(S+'/sums-') or path.startswith(S+'/conditional/geometry-'),'Unexpected output')
    blob=git('hash-object','-w','--stdin',data=body).stdout.decode().strip()
    env={**os.environ,'GIT_INDEX_FILE':str(temp/'index')}
    for attempt in range(15):
        now=tip(trigger);old=read(now,path)
        if old is not None:
            need(old==body,'Conflicting saved scientific result: '+path)
            return now
        git('read-tree',now,env=env)
        git('update-index','--add','--cacheinfo','100644,'+blob+','+path,env=env)
        tree=git('write-tree',env=env).stdout.decode().strip()
        commit=git('commit-tree',tree,'-p',now,'-m','mo-460505: classify bare 323 direction 1446 '+Path(path).stem).stdout.decode().strip()
        if git('push','--porcelain','origin',commit+':'+REF,check=False).returncode==0:return commit
        time.sleep(min(6,attempt+1))
    raise RuntimeError('W102 writers raced the scoped publication; rerun this lane')

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--lane',type=int,required=True,choices=range(9));a=p.parse_args()
    trigger=os.environ['GITHUB_SHA']
    need(os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']==REF and rev('HEAD')==trigger,'Wrong repository, branch, or checkout')
    manifest=json.loads(Path(REQUEST).read_bytes())
    need(manifest['sample']==323 and manifest['projective_direction']==1446 and manifest['canonical_source_commit']==ORIGINAL and
         manifest['proof_bank_commit']==NEW and manifest['local_half_open']==[0,512] and tuple(map(tuple,manifest['hosted_half_open']))==REGIONS and
         manifest['first_unclassified_hosted_sum']==512,'Wrong physical search order')
    with tempfile.TemporaryDirectory(prefix='w102-bare-sum-') as td:
        tmp=Path(td);src=tmp/'source';geometry=tmp/'geometry';out=tmp/'out'
        for folder in (src,geometry,out):folder.mkdir()
        for c in (ORIGINAL,WIDE,NEW,OLD,THREE):
            git('fetch','--quiet','--no-tags','--depth=1','origin',c);need(rev('FETCH_HEAD')==c,'Fetch of immutable source failed')
        archive=tmp/'source.tar';git('archive','--output='+str(archive),ORIGINAL+':'+W+'/constructions')
        subprocess.run(['tar','-xf',str(archive),'-C',str(src)],check=True)
        for name in ('discover.mjs','wide.mjs','verify_wide.py'):(geometry/name).write_bytes(git('show',WIDE+':'+D+'/'+name).stdout)
        bank=D+'/positive-323/template-bank/'
        for local,commit,remote in [('new.json',NEW,'case-1392-sparse.json'),('old.json',OLD,'minimized-deeper-bank.json'),('three.json',THREE,'three-certificate-bank.json')]:
            (tmp/local).write_bytes(git('show',commit+':'+bank+remote).stdout)
        lo,hi=REGIONS[a.lane]
        for first in range(lo,hi,64):
            end=min(first+64,hi);rawname=f'sums-{first:04}-{end:04}.json';resname=f'geometry-{first:04}-{end:04}.json'
            source=read(tip(trigger),S+'/'+rawname)
            if source is None:
                subprocess.run(['python3',S+'/split-stripes.py','--canonical',str(src),'--geometry',str(geometry),'--compile-from-pinned-source',
                                '--sparse-bank',str(tmp/'new.json'),'--output-directory',str(out),'--start',str(first),'--end',str(end)],check=True)
                source=(out/rawname).read_bytes()
                print('CANONICAL',first,end,publish(trigger,S+'/'+rawname,source,tmp),flush=True)
            else:(out/rawname).write_bytes(source)
            raw=json.loads(source)
            need(raw['canonical_source_commit']==ORIGINAL and raw['direction']==1446 and raw['sum_range_half_open']==[first,end] and
                 [r[0] for r in raw['rows']]==list(range(first,end)),'Invalid packed canonical range')
            path=S+'/conditional/'+resname;result=read(tip(trigger),path)
            if result is None:
                subprocess.run(['python3',S+'/sum-geometry.py','--canonical',str(src),'--geometry',str(geometry),
                                '--primary-bank',str(tmp/'new.json'),'--second-bank',str(tmp/'old.json'),'--original-bank',str(tmp/'three.json'),
                                '--input',str(out/rawname),'--output',str(tmp/resname)],check=True)
                result=(tmp/resname).read_bytes()
            doc=json.loads(result)
            need(doc['canonical_input_sha256']==sha256(source).hexdigest() and doc['only_sum'] is None and
                 [x['sum'] for x in doc['rows']]==[r[0]for r in raw['rows'] if r[2]=='survived'],'Conditional domain differs from actual positives')
            print('CONDITIONAL',first,end,publish(trigger,path,result,tmp),doc['geometry_outcomes'],flush=True)

if __name__=='__main__':main()
