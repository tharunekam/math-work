from pathlib import Path
import hashlib,json,subprocess,sys,time
here=Path(__file__).resolve().parent
base=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())
raw=(base/'input/inputs/formula.cnf').read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
solver=Path('/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical')
assert sha(solver.read_bytes())=='8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce'
tmp=Path('/dev/shm/w117-f6-regional181-cdcl');tmp.mkdir(exist_ok=True)
cut=int(sys.argv[1]); start=int(sys.argv[2])if len(sys.argv)>2 else 0; end=int(sys.argv[3])if len(sys.argv)>3 else 181
rows=raw.split(b'\n',1)[1]
out=tmp/f'cdcl-{cut}-{start}-{end}.jsonl'
with out.open('w') as log:
 for line in (here/'exact181.goals').read_text().splitlines()[start:end]:
    nums=list(map(int,line.split()));i,*g,_=nums
    cnf=('p cnf 278 '+str(21602+len(g))+'\n').encode()+rows+''.join(str(x)+' 0\n'for x in g).encode()
    name=tmp/f'guard-{i}.cnf';name.write_bytes(cnf)
    cmd=[str(solver),'--plain','--no-binary', '-c',str(cut),'-t','20','-q','-f',str(name)]
    begin=time.monotonic();p=subprocess.run(cmd,capture_output=True)
    if p.returncode not in (0,10,20):raise RuntimeError((i,p.returncode,p.stderr[-200:]))
    rec=dict(canonical_id=i,guard=g,cnf_sha256=sha(cnf),result=p.returncode,seconds=round(time.monotonic()-begin,4),stdout=p.stdout.decode().strip())
    if p.returncode==20:
        lrat=tmp/f'case-{i}.lrat';q=subprocess.run([*cmd[:2],'--lrat=true',*cmd[2:],str(lrat)],capture_output=True)
        rec.update(repeated_exit=q.returncode,lrat_bytes=lrat.stat().st_size,sha256=sha(lrat.read_bytes()));assert q.returncode==20
        print('Original-only bounded UNSAT',i,rec['lrat_bytes'],flush=True)
    name.unlink()
    log.write(json.dumps(rec,separators=(',',':'))+'\n');log.flush()
