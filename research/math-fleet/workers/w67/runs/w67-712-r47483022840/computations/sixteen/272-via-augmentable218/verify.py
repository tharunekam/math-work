import concurrent.futures,gzip,hashlib,json,os,subprocess
from pathlib import Path
from hereditary import one
R=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run(argv,**kw):return subprocess.run(argv,check=True,cwd=R,capture_output=True,**kw)
def main():
    jobs=int(os.getenv('JOBS','2'))
    for files,exe,lang in [(['enumerate-stream.c','emit-stream.c'],'enumerate-stream','cc'),(['joint-filter.c'],'joint-filter','cc'),(['deletions.cpp'],'deletions','c++'),(['unique.cpp'],'unique','c++')]:
        run([os.getenv('CC' if lang=='cc' else 'CXX',lang),'-std=c11' if lang=='cc' else '-std=c++17','-O3','-mpopcnt',*files,'-o',exe])
    refs=[json.loads(l)for l in (R/'deletion.jsonl').read_text().splitlines()]
    parents=gzip.decompress((R/'ordinary219.txt.gz').read_bytes()).splitlines()
    assert [i for r in refs for i in range(r['start'],r['start']+r['count'])]==list(range(34458)) and len(parents)==34458
    def checked(r):
        src=parents[r['start']:r['start']+r['count']]
        raw=run([str(R/'deletions')],input=b''.join(w+b'\n' for w in src)).stdout
        assert len(raw)==r['links']*365==r['count']*219*365 and sha(raw)==r['raw_sha256']
        q=run([str(R/'joint-filter'),'14','60','21'],input=raw)
        assert len(q.stdout)==365*r['accepted'] and sha(q.stdout)==r['accepted_sha256']
        return q.stdout
    with concurrent.futures.ThreadPoolExecutor(jobs)as pool: labels=b''.join(pool.map(checked,refs))
    types=run([str(R/'unique'),'14'],input=labels)
    assert types.stdout==gzip.decompress((R/'classes-h21.gz').read_bytes())
    report=json.loads((R/'summary.json').read_text());assert types.stderr.decode().strip()==report['classification']
    for h in (17,18,19,20,21):
        q=run([str(R/'joint-filter'),'14','60',str(h)],input=types.stdout)
        assert q.stderr.decode().strip()==report['holes'][str(h)]['search'] and sha(q.stdout)==report['holes'][str(h)]['sha256']
    words=gzip.decompress((R/'classes-h20.gz').read_bytes()).decode().splitlines();assert len(words)==617
    assert sha(('\n'.join(words)+'\n').encode())==report['holes']['20']['sha256']
    print('All 7,546,302 single-edge deletions and all five direction thresholds matched.',flush=True)
    refs2=[json.loads(l)for l in (R/'extension.jsonl').read_text().splitlines()]
    assert [i for r in refs2 for i in range(r['start']-50000,r['start']-50000+r['count'])]==list(range(617))
    folder=R/'h15e272';folder.mkdir(exist_ok=True)
    task=[(14,272,r['start'],words[r['start']-50000:r['start']-50000+r['count']])for r in refs2]
    with concurrent.futures.ThreadPoolExecutor(jobs)as pool:
        for actual,ref in zip(pool.map(one,task),refs2,strict=True):
            assert actual==ref and actual['accepted']==0;(folder/f"{actual['start']:07}.gz").unlink()
    print({k:sum(r[k]for r in refs2)for k in ('count','nodes','links','arc_nodes','accepted')},flush=True)
if __name__=='__main__':main()
