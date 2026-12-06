import concurrent.futures,gzip,hashlib,json,os,subprocess
from pathlib import Path
from hereditary import one
R=Path(__file__).resolve().parent
def run(argv,**kw):return subprocess.run(argv,check=True,cwd=R,capture_output=True,**kw)
def main():
    for files,name in [(['enumerate-stream.c','emit-stream.c'],'enumerate-stream'),(['joint-filter.c'],'joint-filter')]:
        run([os.getenv('CC','cc'),'-std=c11','-O3','-mpopcnt',*files,'-o',name])
    old219=gzip.decompress((R/'ordinary219.txt.gz').read_bytes());old220=(R/'ordinary220.txt').read_bytes()
    assert len(old219.splitlines())==34458 and len(old220.splitlines())==286
    for e,h,budget,raw,expected in [(219,20,0,old219,0),(220,21,60,old220,0),(219,21,60,old219,1833)]:
        p=run([str(R/'joint-filter'),'14',str(budget),str(h)],input=raw)
        assert p.stdout.count(b'\n')==expected
        print(e,h,p.stderr.decode().strip(),flush=True)
    words=p.stdout.decode().splitlines()
    refs=[json.loads(l)for l in (R/'extension.jsonl').read_text().splitlines()]
    assert [i for r in refs for i in range(r['start'],r['start']+r['count'])]==list(range(len(words)))
    folder=R/'h15e272';folder.mkdir(exist_ok=True)
    jobs=[(14,272,r['start'],words[r['start']:r['start']+r['count']])for r in refs]
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv('JOBS','3')))as pool:
        for actual,reference in zip(pool.map(one,jobs),refs,strict=True):
            assert actual==reference and actual['accepted']==0
            (folder/f"{actual['start']:07}.gz").unlink()
    print({k:sum(r[k]for r in refs)for k in ('count','nodes','links','arc_nodes','accepted')},flush=True)
if __name__=='__main__':main()
