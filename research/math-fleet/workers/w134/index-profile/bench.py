"""Run independent Lean kernel processes, capturing elapsed time and maximum RSS."""
import argparse,base64,gzip,hashlib,json,os,subprocess,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
SECS=240

def samples():
    data=b''.join(p.read_bytes().strip() for p in sorted(HERE.glob('sample-*.b85')))
    return json.loads(gzip.decompress(base64.b85decode(data)))

def render(data, count, implementation):
    rows=data['rows'][:count]
    cols=2*data['variables']+1;digits=data['digits'];depth=(cols+digits-1).bit_length()
    gold=[0]*(cols+digits);words=[]
    for i,row in enumerate(rows):
        for l in row:gold[l]|=1<<i
        for j in range(digits):
            if len(row)>>j&1:gold[cols+j]|=1<<i
        w=1
        for l in reversed(row):
            assert 0<=l<2048
            w=(w<<11)+l
        words.append(hex(w))
    sig=0
    for n in gold:sig=(sig*1000003+n)%1000000007
    src=(HERE/'IndexCore.lean').read_text()+'\nnamespace W134IndexProfile\n'
    for j in range(0,count,64):
        src+='def words'+str(j//64)+' : Array Nat := #['+','.join(words[j:j+64])+']\n'
    src+='def wordPage : Nat → Array Nat\n'
    for j in range((count+63)//64):src+=f'  | {j} => words{j}\n'
    src+='  | _ => #[]\n'
    src+=f'def db (i : Nat) := decodeRow {max(map(len,rows))} ((wordPage (i/64)).getD (i%64) 1)\n'
    if implementation=='array':
        src+=f'def built := arraysIndex db {cols} {digits} {count}\n'
        src+=f'def takeColumn (k : Nat) := if k < {cols} then built.1.getD k 0 else built.2.getD (k-{cols}) 0\n'
    else:
        src+=f'def built := treeIndex db {cols} {digits} {depth} {count.bit_length()} 0 {count}\n'
        src+=f'def takeColumn (k : Nat) := ColumnTree.get k {depth} built\n'
    src+=f'theorem checksum : signature {len(gold)} takeColumn = {sig} := by decide +kernel\n#print axioms checksum\nend W134IndexProfile\n'
    return src,sig

def run(data,count,kind,project,dest):
    tag=f'{kind}-{count}'
    src,sig=render(data,count,kind)
    p=project/'W134Bench.lean';p.write_text(src)
    cmd=['/usr/bin/time','-f','elapsed_s=%e user_s=%U sys_s=%S max_rss_kib=%M status=%x','-o',str(dest/(tag+'.time')),'timeout','-k','8',str(SECS),'lake','env','lean','-j1','W134Bench.lean']
    start=time.monotonic()
    with (dest/(tag+'.log')).open('w') as out:
        exitcode=subprocess.run(cmd,cwd=project,stdout=out,stderr=subprocess.STDOUT).returncode
    log=(dest/(tag+'.log')).read_text(errors='replace')
    return {'implementation':kind,'rows':count,'command':cmd[5:],'timeout_seconds':SECS,'source_sha256':hashlib.sha256(src.encode()).hexdigest(),'signature':sig,'returncode':exitcode,'elapsed_s':round(time.monotonic()-start,3),'time':(dest/(tag+'.time')).read_text().strip(),'axioms_reported':any(('depends on axioms' in l or 'does not depend on any axioms' in l) for l in log.splitlines()),'warnings':len([l for l in log.splitlines() if ': warning:' in l]),'errors':len([l for l in log.splitlines() if ': error:' in l])}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('project',type=Path);parser.add_argument('results',type=Path);args=parser.parse_args()
    d=samples();dest=args.results.resolve();dest.mkdir(parents=True,exist_ok=True);done=[];stopped=set()
    for size in [256,1024,2048]:
        for kind in ['tree','array']:
            if kind in stopped: continue
            r=run(d,size,kind,args.project.resolve(),dest);print(json.dumps(r),flush=True);done.append(r)
            (dest/'benchmark.json').write_text(json.dumps(done,indent=2)+'\n')
            if r['returncode']!=0 or not r['axioms_reported']:stopped.add(kind)
    if any(r['returncode'] or not r['axioms_reported'] or r['warnings'] for r in done):raise SystemExit(1)
