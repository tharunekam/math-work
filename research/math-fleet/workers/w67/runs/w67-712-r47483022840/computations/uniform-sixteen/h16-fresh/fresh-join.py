"""Recheck the full order-13 isomorphism roster without retaining every graph in RAM."""
from pathlib import Path
import gzip,hashlib,json,shutil,subprocess,sys,time
R=Path(__file__).resolve().parent
ref=R.parent/'h16-e172/ordinary172-h16.txt.gz'
def rows(file):return [json.loads(l)for l in file.read_text().splitlines()]
def stream(which):
    if which=='ref':fns=[ref]
    else:fns=[R/'fresh-13'/f"{q['start']:07}.gz"for q in rows(R/'order13.jsonl')]
    for p in fns:
        with gzip.open(p,'rb')as f:shutil.copyfileobj(f,sys.stdout.buffer,262144)
def sweep(which,j,total):
    a=subprocess.Popen([sys.executable,__file__,which],stdout=subprocess.PIPE)
    b=subprocess.Popen([R/'partition',str(j),str(total)],stdin=a.stdout,stdout=subprocess.PIPE);a.stdout.close()
    if which=='raw':
        c=subprocess.Popen([R/'unique','13'],stdin=b.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE);b.stdout.close();f=c.stdout
    else:f=b.stdout
    sha=hashlib.sha256();count=0
    while chunk:=f.read(262144):sha.update(chunk);count+=chunk.count(b'\n')
    f.close()
    stats=c.stderr.read().decode().strip()if which=='raw'else ''
    assert (which!='raw'or c.wait()==0)and b.wait()==0 and a.wait()==0
    return count,sha.hexdigest(),stats
def main():
    if len(sys.argv)>1:stream(sys.argv[1]);return
    for n in (13,14):
        while any((R/f'fresh-{n}-{j}.log').stat().st_size==0 for j in range(2)):time.sleep(15)
        J=rows(R/f'order{n}.jsonl');proven=[]
        for j in range(2):
            audit=rows(R/f'fresh-{n}'/f'lane-{j}-of-2.jsonl')
            assert audit==J[j::2];proven+=audit
        assert len(proven)==len(J)
    total=16;audit=R/'fresh-isomorphism.jsonl'
    old=rows(audit)if audit.exists()else []
    for i in range(len(old),total):
        count,sha,stats=sweep('raw',i,total)
        count2,sha2,_=sweep('ref',i,total)
        assert (count,sha)==(count2,sha2)
        obj=dict(bucket=i,buckets=total,classes=count,regenerated_sha256=sha,reference_sha256=sha2,normalization=stats)
        with audit.open('a')as f:print(json.dumps(obj),file=f,flush=True)
        old.append(obj)
    assert sum(r['classes']for r in old)==156674
    full=hashlib.sha256()
    with gzip.open(ref,'rb')as f:
        while block:=f.read(262144):full.update(block)
    assert full.hexdigest()=='ac2cf5ba652dd906422907cc0717c04f109153e5308f4aa80a66bcba960bf572'
    print(json.dumps({'order13_roster':full.hexdigest(),'classes':156674,'order14_passing':0,'per_bucket':old},indent=2))
if __name__=='__main__':main()
