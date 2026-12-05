"""Test order-preserving restrictions to fifteen points and validate every returned coloring."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
import re
import subprocess
from central_search import HERE, SPLIT, formula, solver


def single(arg):
    case, omitted = arg
    units,variables,rows,_=formula(SPLIT,case)
    removed={i for i,(kind,*a) in enumerate(variables,1)
             if omitted in (a if kind=='color' else a[1:])}
    clauses=[c for _,c in rows if not any(abs(lit) in removed for lit in c)]
    src=('p cnf %d %d\n'%(len(variables),len(clauses))+''.join(
         ' '.join(map(str,(*c,0)))+'\n' for c in clauses)).encode()
    trial=subprocess.run([solver(),'--plain','--stabilizeonly','--no-chrono','-t','15','-c','35000'],
                         input=src,capture_output=True)
    m=re.search(rb'(?m)^c conflicts:\s*(\d+)',trial.stdout)
    entry=dict(case=case,omitted=omitted,fixed_signs=sum(omitted not in a[:3] for a in units),
               clauses=len(clauses),exit=trial.returncode,conflicts=int(m[1]) if m else None)
    if trial.returncode==10:
        model={int(x) for ln in trial.stdout.splitlines() if ln.startswith(b'v ')
               for x in ln.split()[1:] if int(x)}
        if len({abs(x) for x in model})!=len(model) or not all(any(x in model for x in c) for c in clauses):
            raise ValueError('invalid SAT assignment')
        value=''.join('1' if i in model else '0' for i in range(1,len(variables)+1))
        entry['model_bits']=hex(int('1'+value,2))
    elif trial.returncode not in (0,20):
        raise RuntimeError((trial.returncode,trial.stderr[:120]))
    return entry


if __name__=='__main__':
    # First test restrictions keeping every prescribed sign of the canonical leaf.
    order=[0,15,1,14,10,5,4,11,2,13,3,12,6,7,8,9]
    jobs=[(case,v) for v in order for case in (3,2,1)]
    out=HERE/'vertex-restrictions.json'
    report=[]
    with ProcessPoolExecutor(2) as pool:
        for data in pool.map(single,jobs):
            report.append(data)
            temp=out.with_suffix('.tmp')
            temp.write_text(json.dumps(report,indent=2)+'\n')
            temp.replace(out)
            print({k:v for k,v in data.items() if k!='model_bits'},flush=True)
