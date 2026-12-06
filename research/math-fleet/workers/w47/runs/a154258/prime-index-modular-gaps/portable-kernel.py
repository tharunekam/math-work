"""Run the pinned Fibonacci rank and gap modules, reporting independent failures separately."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding='utf8',errors='backslashreplace')
sys.stderr.reconfigure(encoding='utf8',errors='backslashreplace')

GROUP = 'research/math-fleet/workers/w47/runs/a154258/prime-index-modular-gaps'
UNITS = ['ModularGapArithmetic','ModularGapFibers','ModularGapFactorBudget','ModularGapPrimeClasses',
         'ModularGapReduction','IndependentRankBlocks','ModularGapClassifier','ModularGapCoordinates',
         'ModularGapCyclic','ModularGapWitness','ModularGapBands','InfiniteRankHeights',
         'FibonacciGridSeparation','FibonacciSharedObstructions','FibonacciThreeObstruction']
ALL_UNITS=set(UNITS)
if os.environ.get('W47_KERNEL_UNITS'):
    requested=os.environ['W47_KERNEL_UNITS'].split(',')
    assert requested and len(set(requested))==len(requested) and set(requested)<=set(UNITS)
    UNITS=requested
WORK = Path(os.environ['GITHUB_WORKSPACE'])
EVIDENCE = WORK / 'evidence'
OUT = Path(os.environ['RUNNER_TEMP']) / 'rank-suite'
OUT.mkdir(exist_ok=True)
def cmd(*args,cwd=None):
    return subprocess.check_output(list(args),cwd=cwd)
def inputs():
    content={}
    for name in UNITS:
        path=GROUP+'/'+name+'.lean'
        sha=cmd('git','rev-parse','HEAD:'+path,cwd=EVIDENCE).decode().strip()
        source=cmd('git','cat-file','blob',sha,cwd=EVIDENCE)
        assert sha==hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()
        code=source.decode('utf8')
        assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',code),name
        deps=re.findall(r'^(?:public )?import\s+(\S+)',code,re.M)
        assert not ((set(deps)&ALL_UNITS)-set(UNITS)),(name,deps)
        content[name]=(sha,source,deps)
    return content
def cache():
    units=inputs()
    deps=sorted({d for _,_,dd in units.values() for d in dd if d.startswith('Mathlib.')})
    print('mathlib_imports',*deps,flush=True)
    subprocess.run(['lake','exe','cache','get',*deps],check=True)
def check():
    units=inputs()
    results={}
    os.environ['LEAN_PATH']=str(OUT)+os.pathsep+os.environ.get('LEAN_PATH','')
    lean=cmd('elan','which','lean').decode().strip()
    assert Path(lean).is_file(),lean
    header={'source':cmd('git','rev-parse','HEAD',cwd=EVIDENCE).decode().strip(),
            'mathlib':cmd('git','rev-parse','HEAD',cwd=WORK/'formal/.lake/packages/mathlib').decode().strip(),
            'lean':cmd(lean,'--version').decode().strip(),'platform':sys.platform}
    assert header['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
    assert 'version 4.33.1' in header['lean']
    print(json.dumps(header),flush=True)
    for name,(blob,source,deps) in units.items():
        file=OUT/(name+'.lean')
        file.write_bytes(source)
        missing=[d for d in deps if d in units and not results.get(d,{}).get('passed')]
        if missing:
            results[name]={'passed':False,'blocked_dependencies':missing,'blob':blob}
            continue
        output=OUT/(name+'.olean')
        args=[lean,'-j1','-DautoImplicit=false','--root='+str(OUT),'-o',str(output),str(file)]
        print('BEGIN',name,blob,flush=True)
        try:
            proc=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=420)
        except subprocess.TimeoutExpired as e:
            proc=subprocess.CompletedProcess(args,124,(e.stdout or b'')+b'\nModule exceeded 420 seconds\n')
        log=proc.stdout.decode('utf8','replace')
        passed=proc.returncode==0 and output.is_file() and output.stat().st_size>0 and not re.search(r'\b(?:error|warning)(?:\([^)]*\))?:|sorryAx',log)
        results[name]={'blob':blob,'passed':passed,'command':args,'exit':proc.returncode,'stdout':log}
        (OUT/(name+'.log')).write_text(log,encoding='utf8')
        (OUT/'receipt.json').write_text(json.dumps({**header,'modules':results},indent=2)+'\n',encoding='utf8')
        print('KERNEL',name,blob,proc.returncode,passed,flush=True)
        print(log,flush=True)
    receipt=OUT/'receipt.json'
    receipt.write_text(json.dumps({**header,'modules':results},indent=2)+'\n',encoding='utf8')
    assert all(v['passed'] for v in results.values()),[k for k,v in results.items() if not v['passed']]
if sys.argv[1]=='cache':
    cache()
elif sys.argv[1]=='check':
    check()
else:
    raise ValueError(sys.argv[1])
