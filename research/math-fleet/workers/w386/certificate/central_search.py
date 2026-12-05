"""Measure and independently reproduce the canonical two-sign case in worker W386."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import os
import shutil
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if not (HERE/'geometric_cnf.py').exists():
    sys.path.insert(0,str(ROOT/'new-run/signotope'))
import geometric_cnf

TARGET = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2'
PARENT = '73aa12fefa3a9f933e135ddfc58cb5572068122e'
SPLIT = '6ee7e934cee53abdc36a93a639a413d5b4a1d15b'

def exact_source(blob):
    from hashlib import sha1
    path = HERE/'sources'/(blob+'.lean')
    b = path.read_bytes() if path.is_file() else subprocess.check_output(['git','-C',os.environ.get('OMA_UPSTREAM',str(ROOT/'upstream')),'cat-file','blob',blob])
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==blob
    return b.decode()

def formula(blob,number):
    block=exact_source(blob).split('def H'+str(number)+' : Prop :=',1)[1].split('joined 4 4 ∨ joined 5 3',1)[0]
    units=tuple((int(a),int(b),int(c),v=='true') for a,b,c,v in re.findall(r'g (\d+) (\d+) (\d+) = (true|false)',block)); geometric_cnf.FIXED=units
    assert len(units)==(2 if blob==PARENT else 6) and units[:2]==((6,7,8,True),(7,8,9,True))
    vs,rows=geometric_cnf.instance()
    data=('p cnf %d %d\n'%(len(vs),len(rows))+''.join(' '.join(str(x) for x in c)+' 0\n' for _,c in rows)).encode()
    return units,vs,rows,data

def solver():
    return os.environ.get('CADICAL') or shutil.which('cadical') or str(ROOT/'checker-runtime/lean/bin/cadical')

def measure(config,data):
    name,options=config; start=time.monotonic();p=subprocess.run([solver(),*options,'-t','70','-c','200000'],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE);m=re.search(rb'(?m)^c conflicts:\s*(\d+)',p.stdout)
    d={'mode':name,'options':options,'status':next((l.decode() for l in p.stdout.splitlines() if l.startswith(b's ')),None),'exit':p.returncode,'conflicts':int(m[1]) if m else None,'seconds':round(time.monotonic()-start,2)};print(d,flush=True);return d

if __name__=='__main__':
    u,v,r,data=formula(PARENT,2);configs=[('stable',['--plain','--stabilizeonly','--no-chrono']),('focus',['--plain','--no-stabilize','--no-chrono']),('default',[])];
    with ThreadPoolExecutor(len(configs)) as pool: runs=list(pool.map(lambda c:measure(c,data),configs))
    report={'registered_target':TARGET,'parent_blob':PARENT,'units':u,'variables':len(v),'clauses':len(r),'cnf_sha256':sha256(data).hexdigest(),'runs':runs}; (HERE/'central-search.json').write_text(json.dumps(report,indent=2)+'\n')
