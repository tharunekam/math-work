"""Compare every count from a compiled WitegForest search with the full reference.
Run in a directory with expected.json and native/replay-native. Logs resume by
revalidating the source, binary, expected hash and every complete output row.
"""
import hashlib,json,os,subprocess,time
from pathlib import Path

def digest(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def main():
    base=Path(__file__).resolve().parent;os.chdir(base); out=base/'native-922';out.mkdir(exist_ok=True)
    expected=json.loads(Path('expected.json').read_text()); rows=expected['rows'];assert len(rows)==len({r['w'] for r in rows})==922 and expected['visited']==473317
    names=['FinalForest.lean','WitegTagConsume.lean','WitegTreeTraversal.lean','Lookup.lean','NativeRow.lean','native/driver.c','native/replay-native','expected.json']
    pins={s:digest(s) for s in names};pf=out/'bindings.json'
    if pf.exists(): assert json.loads(pf.read_text())==pins
    else: pf.write_text(json.dumps(pins,indent=2)+'\n')
    def want(r):return [r['w'],r['visited'],r['lower'],r['upper'],0]
    log=out/'rows.txt';previous=log.read_text().splitlines() if log.exists() else []
    for r,l in zip(rows,previous,strict=False):assert list(map(int,l.split()))==want(r)
    start=time.monotonic();proc=subprocess.Popen(['native/replay-native'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    try:
        with log.open('a',buffering=1) as f:
            for i,r in enumerate(rows[len(previous):],len(previous)):
                mode=0 if r['group']==0 else 2
                print(r['w'],53,mode,file=proc.stdin,flush=True)
                line=proc.stdout.readline().strip();actual=list(map(int,line.split()));assert actual==want(r),(r,actual,proc.poll())
                print(line,file=f,flush=True)
                if (i+1)%25==0 or i==len(rows)-1:print(f'{i+1}/922 verified, {sum(x["visited"] for x in rows[:i+1])} states',flush=True)
        proc.stdin.close();assert proc.wait()==0
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
    record={'scope':'Native execution of stock Lean 4.33.1 compiler output, distinct from a kernel theorem. All four counts compared independently for every row in order.','inputs':pins,'groups':expected['groups'],'verified_rows':len(rows),'visited':sum(r['visited'] for r in rows),'lower':sum(r['lower'] for r in rows),'upper':sum(r['upper'] for r in rows),'unresolved':0,'process_exit':proc.returncode,'rows_sha256':digest(log),'elapsed_seconds':round(time.monotonic()-start,3),'resumed_from':len(previous)}
    (out/'completed.json').write_text(json.dumps(record,indent=2)+'\n');print(record,flush=True)
if __name__=='__main__':main()
