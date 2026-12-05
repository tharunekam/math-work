"""Resumable pure-kernel runner for the 96-case proof of upper 46.

Use --stage bank once, --stage cubes with disjoint --first/--last ranges,
then --stage join in a build containing all compiled modules and hash receipts.
Each module verifies imported custom dependencies and externally supplied source hashes.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,time
from prepare46 import HERE,cubedata,generate,overall
AD=HERE.parent;WORKER=AD.parent
ALLOWED={'propext','Classical.choice','Quot.sound'}
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def execute(opts):
    b=opts.build.resolve();b.mkdir(parents=True,exist_ok=True);cache=b/'receipts';cache.mkdir(exist_ok=True)
    logs=b/'logs';logs.mkdir(exist_ok=True);sources=b/'generated';sources.mkdir(exist_ok=True)
    ver=subprocess.check_output([opts.lean,'--version'],text=True).strip()
    if 'version 4.33.1,' not in ver or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in ver:raise ValueError(ver)
    env=os.environ|{'LEAN_PATH':str(b)};m=json.loads((HERE/'source-manifest46.json').read_text())
    if digest(HERE/'classification46.zip')!=m['numeric_archive']:raise ValueError('numeric archive changed')
    def compile(p):
        p=p.resolve();n=p.stem;out=b/(n+'.olean');receipt=cache/(n+'.json');src=digest(p)
        imports=re.findall(r'^import ([^\n]+)',p.read_text(),re.M)
        deps={}
        for ns in imports:
            if ns in ['Std','Init']:continue
            r=cache/(ns+'.json')
            if not r.is_file():raise ValueError(f'{n} requires verified dependency {ns}')
            info=json.loads(r.read_text());actual=b/(ns+'.olean')
            if not actual.is_file() or digest(actual)!=info['olean']:raise ValueError(f'{n} requires the checked {ns}.olean')
            deps[ns]=info['key']
        key=hashlib.sha256(json.dumps([ver,src,deps],sort_keys=True).encode()).hexdigest()
        if receipt.is_file() and out.is_file():
            info=json.loads(receipt.read_text())
            if info['key']==key and digest(out)==info['olean']:return
        stage=b/(n+'.stage');stage.unlink(missing_ok=True);t=time.monotonic()
        with (logs/(n+'.log')).open('w') as stream:
            subprocess.run([opts.lean,'-j1','-o',str(stage),str(p)],cwd=p.parent,env=env,
                           stdout=stream,stderr=subprocess.STDOUT,check=True,timeout=1800)
        if not stage.is_file() or stage.stat().st_size==0:raise ValueError(f'missing {n}.olean')
        stage.replace(out);record={'source':src,'olean':digest(out),'key':key,'seconds':round(time.monotonic()-t,2)}
        temp=receipt.with_suffix('.tmp');temp.write_text(json.dumps(record)+'\n');temp.replace(receipt)
    def batch(paths):
        with ThreadPoolExecutor(max_workers=opts.workers) as pool:list(pool.map(compile,paths))
    if opts.stage in ('bank','all'):
        prior=json.loads((AD/'VERIFIED_51.json').read_text())
        for rel,sha in prior['sources'].items():
            if digest(AD/rel)!=sha:raise ValueError(rel)
        for n,sha in prior['prerequisites'].items():
            src=WORKER/n if (WORKER/n).is_file() else WORKER/'cert'/n
            if digest(src)!=sha:raise ValueError(n)
        for n in ['IntervalSearch','SpanBounds','Verified18','WindowBound90']:compile(WORKER/(n+'.lean'))
        compile(WORKER/'cert/PackingCheck.lean')
        batch([WORKER/'cert/Certified24.lean',WORKER/'cert/Certified30.lean'])
        for n in ['AffineCover','FastCover','VerifiedBank','ShardedCover']:compile(AD/(n+'.lean'))
        batch(sorted((AD/'Compact32').glob('Compact32Part*.lean')))
        compile(AD/'Compact32/Compact32.lean');compile(AD/'Dual32.lean')
        for n in ['Exception45','Classification46','ReplayBase46']:compile(HERE/(n+'.lean'))
    if opts.stage in ('cubes','all'):
        for i in range(opts.first,opts.last):
            hashes={}
            def write(n,s):
                p=sources/(n+'.lean');p.write_text(s);hashes[n]=digest(p)
            parts=generate(i,cubedata(i,HERE/'classification46.zip'),write)
            agg=hashlib.sha256(json.dumps(hashes,sort_keys=True,separators=(',',':')).encode()).hexdigest()
            if agg!=m['cubes'][str(i)]['aggregate_sha256']:raise ValueError(f'cube {i} source mismatch')
            batch([sources/(n+'.lean') for n in parts]);compile(sources/f'R46Cube{i:02d}.lean')
            print(f'cube {i}/95 completed',flush=True)
    if opts.stage in ('join','all'):
        final=sources/'VerifiedUpper46.lean';final.write_text(overall())
        if digest(final)!=m['final_sha256']:raise ValueError('final theorem source mismatch')
        compile(final);log=(logs/'VerifiedUpper46.log').read_text()
        name='FourTermInterval.AffineCover.Classification46.unconditional46'
        hits=re.findall("'"+re.escape(name)+r"' depends on axioms:\s*\[([^]]*)\]",log)
        if len(hits)!=1:raise ValueError('missing final axiom audit')
        axioms={x.strip() for x in hits[0].split(',') if x.strip()}
        if not axioms<=ALLOWED:raise ValueError(axioms)
        report={'theorem':name,'compiler':ver,'axioms':sorted(axioms),'worktree_sha':os.environ.get('GITHUB_SHA'),
          'archive_sha256':m['numeric_archive'],'final_source_sha256':m['final_sha256'],
          'modules':m['parts'],'cubes':96,'final_olean_sha256':digest(b/'VerifiedUpper46.olean')}
        (b/'verified46.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--build',type=Path,required=True);p.add_argument('--stage',choices=['bank','cubes','join','all'],default='all')
 p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=96);p.add_argument('--workers',type=int,default=3);p.add_argument('--lean',default='lean');a=p.parse_args()
 if not 0<=a.first<a.last<=96 or a.workers<1:p.error('bad cube range or worker count')
 execute(a)
