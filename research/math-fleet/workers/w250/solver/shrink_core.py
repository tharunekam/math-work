"""Search for a shorter refutation using only the geometric inputs of a checked proof."""
from pathlib import Path
import gzip
import hashlib
import json
import random
import subprocess
import sys
import tempfile
from solve_case import PINS, TARGET, WORKER, solve
from strengthen import metrics

def reduce(parent, seed):
    base=WORKER/'cases'/'root'
    p=base/parent
    previous=json.loads((p/'receipt.json').read_text())
    if previous['problem']!=TARGET or tuple(tuple(x) for x in previous['units'])!=PINS:
        raise ValueError(parent)
    trace=gzip.decompress((p/previous['file']).read_bytes()).decode()
    solve.PINS=PINS
    solve.geometric_cnf.FIXED=PINS
    solve.VARS, solve.ROWS=solve.geometric_cnf.instance()
    count=len(solve.ROWS)
    selected,_,_=metrics(trace,count)
    random.Random(seed).shuffle(selected)
    out=base/(parent+'c'+str(seed))
    out.mkdir(exist_ok=True)
    sha=lambda b:hashlib.sha256(b).hexdigest()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp); original=tmp/'original.cnf'; core=tmp/'core.cnf'; lrat=tmp/'core.lrat'
        solve.dimacs(original,list(range(1,len(solve.VARS)+1)))
        assert sha(original.read_bytes())==previous['input_sha256']
        rows=original.read_text().splitlines()[1:]
        core.write_text('p cnf '+str(len(solve.VARS))+' '+str(len(selected))+'\n'+''.join(rows[i-1]+'\n' for i in selected))
        cmd=[sys.argv[3],'--plain','--stabilizeonly','--no-chrono','--lrat','--no-binary','-q','-n','-c','16000',str(core),str(lrat)]
        p=subprocess.run(cmd,timeout=130,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode!=20:
            print(out.name,'unresolved at the search bound',p.returncode,flush=True)
            return
        def lift(i):
            return selected[i-1] if i<=len(selected) else count+i-len(selected)
        lifted=tmp/'lifted.lrat'
        with lrat.open() as source, lifted.open('w') as dest:
            for line in source:
                t=line.split()
                if t[1]=='d':continue
                nums=list(map(int,t));k=nums.index(0,1);h=nums[k+1:-1]
                assert nums[-1]==0 and all(j>0 for j in h)
                print(lift(nums[0]),*nums[1:k],0,*(lift(j) for j in h),0,file=dest)
        verified=tmp/'verified.lrat'
        solve.replay(original,lifted,verified)
        data=verified.read_bytes()
    used,steps,hints=metrics(data.decode(),count)
    file='certificate.lrat.gz'
    (out/file).write_bytes(gzip.compress(data,compresslevel=6,mtime=0))
    result={**previous,'transformation':'resolving a permuted antecedent subproblem and lifting all identifiers','core_seed':seed,'lrat_sha256':sha(data),'parent_lrat_sha256':previous['lrat_sha256'],'file':file,'rup_steps':steps,'input_rows_used':len(used),'hint_references':hints}
    (out/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(out.name,steps,hints,flush=True)
if __name__=='__main__':
    reduce(sys.argv[1],int(sys.argv[2]))
