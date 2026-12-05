"""Inspect immutable proof and reduction trees for all batches in a recorded GitHub open-PR census."""
import argparse,csv,datetime,hashlib,json,os,subprocess,tempfile,time
from pathlib import Path
ROOT='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1'
NEEDLES=[(ROOT+'.H1.').encode(),(ROOT+'.H2.').encode()]
UP='https://github.com/lefttosolve2/open-math-agents.git'
def git(repo,*args,data=None):
    return subprocess.check_output(['git','-c','gc.auto=0','-c','pack.threads=1','-c','index.threads=1','-C',str(repo),*args],input=data,timeout=360)
def fetch_trees(repo,remote,objects):
    # A depth-limited fetch applies to commits. An explicitly requested tree
    # must instead be fetched without a depth constraint. GitHub's tree:0
    # filter keeps arbitrary descendants and proof source blobs out of the pack.
    remaining=sorted(set(objects))
    for off in range(0,len(remaining),64):
        git(repo,'-c','fetch.negotiationAlgorithm=noop','fetch','--quiet','--no-tags',
            '--no-write-fetch-head','--recurse-submodules=no','--filter=tree:0',remote,*remaining[off:off+64])
def contents(repo,oids):
    keys=sorted(set(oids))
    if not keys:return
    with tempfile.TemporaryFile() as req:
        req.write(b''.join(k.encode()+b'\n' for k in keys));req.seek(0)
        proc=subprocess.Popen(['git','--no-lazy-fetch','-C',str(repo),'cat-file','--batch'],stdin=req,stdout=subprocess.PIPE)
        try:
            for key in keys:
                header=proc.stdout.readline().split()
                if len(header)!=3 or header[0].decode()!=key:raise ValueError('unavailable Git object: '+key)
                data=proc.stdout.read(int(header[2]))
                if len(data)!=int(header[2]) or proc.stdout.read(1)!=b'\n':raise ValueError('truncated Git object')
                yield key,header[1],data
        finally:
            proc.stdout.close();proc.wait()
        if proc.returncode:raise ValueError('git cat-file rejected stored objects')
def tree(data):
    i=0
    while i<len(data):
        sep=data.index(b' ',i);zero=data.index(b'\0',sep)
        yield data[sep+1:zero],data[zero+1:zero+21].hex()
        i=zero+21
    if i!=len(data):raise ValueError('invalid binary Git tree')
def inspect(work,ids,scanned):
    with tempfile.TemporaryDirectory(dir=work,prefix='read-only-') as tmp:
        repo=Path(tmp);git(repo,'init','--bare','--quiet')
        git(repo,'remote','add','upstream',UP)
        requested=['refs/pull/'+str(i)+'/head' for i in ids]
        refs_present=git(repo,'ls-remote','--refs','upstream',*requested).decode().splitlines()
        advertised={int(line.split()[1].split('/')[2]):line.split()[0] for line in refs_present}
        missing=sorted(set(ids)-set(advertised))
        specs=['refs/pull/'+str(i)+'/head:refs/audit/'+str(i) for i in ids if i in advertised]
        if not specs:return {},missing
        git(repo,'fetch','--quiet','--no-tags','--no-write-fetch-head','--depth=1','--filter=tree:0','upstream',*specs)
        refs=git(repo,'for-each-ref','--format=%(refname) %(objectname)','refs/audit/').decode().splitlines()
        commits={int(line.split()[0].rsplit('/',1)[1]):line.split()[1] for line in refs}
        if commits!=advertised:raise ValueError('pull heads changed during fetch')
        roots={}
        for key,typ,data in contents(repo,commits.values()):
            if typ!=b'commit' or not data.startswith(b'tree '):raise ValueError('not a Git commit')
            roots[key]=data.split(b'\n',1)[0][5:].decode()
        dirs={}
        fetch_trees(repo,"upstream",roots.values())
        for oid,typ,data in contents(repo,roots.values()):
            if typ!=b'tree':raise ValueError('invalid root tree')
            dirs[oid]={kind.decode():n for kind,n in tree(data) if kind in (b'proofs',b'reductions')}
        fresh={v for d in dirs.values() for v in d.values()}-scanned.keys()
        fetch_trees(repo,"upstream",fresh)
        for oid,typ,data in contents(repo,fresh):
            if typ!=b'tree':raise ValueError('invalid directory tree')
            present=any(b' '+n in data for n in NEEDLES)
            hits={name.decode():blob for name,blob in tree(data) if any(name.startswith(n) for n in NEEDLES)} if present else {}
            scanned[oid]=hits
        rows={}
        for n,head in commits.items():
            d=dirs[roots[head]]
            rows[n]={'head':head,'dirs':d,'matches':{k+'/'+p:h for k,t in d.items() for p,h in scanned[t].items()}}
        return rows,missing
def write(path,doc):
    tmp=path.with_suffix('.writing');tmp.write_text(json.dumps(doc,separators=(',',':'))+'\n');tmp.replace(path)
def main(census,work,out,size):
    work.mkdir(exist_ok=True,parents=True);out.mkdir(exist_ok=True,parents=True)
    snap=hashlib.sha256(census.read_bytes()).hexdigest()
    ordered=sorted(csv.DictReader(census.open(),delimiter='\t'),key=lambda r:(int(r['listed_count_matches']),int(r['pr'])))
    ids=[int(row['pr']) for row in ordered]
    if len(ids)!=len(set(ids)):raise ValueError('duplicate PR number')
    state=out/'pr-heads.jsonl';done={};verified={}
    if state.exists():
        for line in state.read_text().splitlines():
            r=json.loads(line)
            if r['census']!=snap:raise ValueError('different PR census')
            n=r['pr'];done[n]=r
            for kind,oid in r['dirs'].items():
                matches={p.split('/',1)[1]:h for p,h in r['matches'].items() if p.startswith(kind+'/')}
                if oid in verified and verified[oid]!=matches:raise ValueError('conflicting tree results')
                verified[oid]=matches
    absent=out/'missing-refs.json'
    missing_refs=set(json.loads(absent.read_bytes())) if absent.exists() else set()
    todo=[n for n in ids if n not in done and n not in missing_refs]
    groups=[todo[off:off+size] for off in range(0,len(todo),size)]
    while groups:
        group=groups.pop(0)
        try:
            rows,missing=inspect(work,group,verified)
        except (OSError,ValueError,subprocess.SubprocessError):
            if len(group)>1:
                mid=len(group)//2
                groups[0:0]=[group[:mid],group[mid:]]
                print('retrying smaller Git fetches of',mid,'and',len(group)-mid,'pull heads',flush=True)
                continue
            time.sleep(6)
            rows,missing=inspect(work,group,verified)
        missing_refs.update(missing);write(absent,sorted(missing_refs))
        with state.open('a') as f:
            for n,r in sorted(rows.items()):
                row={'pr':n,'census':snap,**r}
                f.write(json.dumps(row,separators=(',',':'))+'\n');done[n]=row
        result={'checked':len(done),'in_census':len(ids),'census_sha256':snap,'unique_path_trees':len(verified),
                'unadvertised_heads':len(missing_refs),'inventory_accounted_for':len(done)+len(missing_refs)==len(ids),'whole_snapshot_read':len(done)==len(ids),'prefixes':[p.decode() for p in NEEDLES],
                'observed_matches':{str(n):r['matches'] for n,r in done.items() if r['matches']},
                'checked_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
        write(out/'progress.json',result)
        print(len(done),'of',len(ids),'open batch head trees;',len(result['observed_matches']),'matching heads',flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('census',type=Path);a.add_argument('temp',type=Path);a.add_argument('output',type=Path);a.add_argument('--chunk',type=int,default=150)
    q=a.parse_args();main(q.census,q.temp,q.output,q.chunk)
