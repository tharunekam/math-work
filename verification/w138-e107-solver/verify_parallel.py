"""Kernel-check the unchanged W138 numeric proof over ordered, disjoint groups."""
import argparse,hashlib,json,os,re,shutil,subprocess,time
from pathlib import Path
from shard_parallel import split
LEAN=Path.home()/'.elan/bin/lean'
TOOLCHAIN='+leanprover/lean4:v4.33.1'
ALLOWED={'propext','Classical.choice','Quot.sound'}
STAGE=Path('stage').resolve()
PRODUCTS=Path('products').resolve()
OUT=Path('numeric-receipts').resolve()
N=77
PARTS=8
SOURCE=Path('verification/w138-e107-solver/direct-parallel/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1.lean')
EXPECTED='69f3463342cae90225f51b752967b4b388bd74ae248a6064f90fdb51cc7ea3d0'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(path,x):path.write_text(json.dumps(x,indent=2)+'\n')
def read(path):return json.loads(path.read_text())
def validate():
    mf=read(STAGE/'MANIFEST.json')
    assert mf['original_sha256']==EXPECTED
    ranges=mf['numeric_ranges'];assert len(ranges)==N and ranges[0][0]==8964 and ranges[-1][1]==18727
    assert all(a[1]==b[0] for a,b in zip(ranges,ranges[1:]))
    for k,h in mf['file_sha256'].items():assert sha(STAGE/k)==h,(k,h)
    return mf
def check(name,goal,timeout=3600):
    OUT.mkdir(exist_ok=True);f=STAGE/(name+'.lean');obj=STAGE/(name+'.olean');log=OUT/(name+'.log')
    cmd=[str(LEAN),TOOLCHAIN,'-j1','-DwarningAsError=true','-o',obj.name,f.name]
    begin=time.monotonic()
    with log.open('w') as f0:
        proc=subprocess.run(cmd,cwd=STAGE,env={**os.environ,'LEAN_PATH':str(STAGE)},stdout=f0,
                            stderr=subprocess.STDOUT,timeout=timeout)
    msg=log.read_text(errors='replace')
    print(name,'exit',proc.returncode,'seconds',round(time.monotonic()-begin,3),msg[-1500:],flush=True)
    if proc.returncode!=0 or 'sorryAx' in msg or 'declaration uses ' in msg:raise RuntimeError(name)
    audit=[]
    if goal:
        hit=re.search(r"'"+re.escape(goal)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",msg,re.S)
        if not hit:raise RuntimeError('missing axiom report '+goal)
        audit=sorted(x.strip() for x in (hit[1] or '').split(',') if x.strip())
        assert set(audit).issubset(ALLOWED),audit
    return {'module':name,'command':cmd,'source_sha256':sha(f),'olean_sha256':sha(obj),
            'seconds':round(time.monotonic()-begin,3),'exit':proc.returncode,'axioms':audit}
def prepare():
    assert sha(SOURCE)==EXPECTED
    split(SOURCE,STAGE);validate()
    identity=subprocess.check_output([str(LEAN),TOOLCHAIN,'--version'],text=True).strip()
    assert '4.33.1' in identity and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in identity
    core=check('W138Numeric',None)
    first=check('W138Group0','W93Proof.pal0')
    dump(STAGE/'PREPARE.json',{'original_sha256':EXPECTED,'lean':identity,'source_commit':os.environ.get('GITHUB_SHA'),
                                'checks':[core,first]})
def part(i):
    validate();PRODUCTS.mkdir(exist_ok=True)
    for c in read(STAGE/'PREPARE.json')['checks']:assert sha(STAGE/(c['module']+'.olean'))==c['olean_sha256']
    out=[]
    for j in range(i+1,N,PARTS):
        name='W138Group'+str(j);r=check(name,'W93Proof.pal'+str(j));out.append(r)
        shutil.copyfile(STAGE/(name+'.olean'),PRODUCTS/(name+'.olean'))
        shutil.copyfile(OUT/(name+'.log'),PRODUCTS/(name+'.log'))
        dump(PRODUCTS/f'shard-{i}.json',out)
def aggregate():
    m=validate();prep=read(STAGE/'PREPARE.json');rs=[]
    for i in range(PARTS):rs.extend(read(PRODUCTS/f'shard-{i}.json'))
    assert sorted(r['module'] for r in rs)==sorted('W138Group'+str(i) for i in range(1,N))
    for r in rs:
        k=r['module'];obj=PRODUCTS/(k+'.olean')
        assert sha(obj)==r['olean_sha256'] and sha(STAGE/(k+'.lean'))==r['source_sha256']
        shutil.copyfile(obj,STAGE/obj.name)
    for r in prep['checks']:assert sha(STAGE/(r['module']+'.olean'))==r['olean_sha256']
    final=check('W138Aggregated','W93Proof.unsat')
    receipt={'status':'ALL_77_KERNEL_GROUPS_AND_NUMERIC_REFUTATION_VERIFIED','canonical_solution_gate':'separate',
             'numeric_theorem':'W93Proof.unsat','original_source_sha256':EXPECTED,'source_commit':os.getenv('GITHUB_SHA'),
             'action_run':os.getenv('GITHUB_RUN_ID'),'lean':prep['lean'],'ranges':m['numeric_ranges'],
             'kernel_checks':prep['checks']+rs+[final]}
    dump(OUT/'NUMERIC_KERNEL_RECEIPT.json',receipt)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('phase',choices=['prepare','part','aggregate']);p.add_argument('index',nargs='?',type=int)
    a=p.parse_args()
    if a.phase=='prepare':prepare()
    elif a.phase=='part':
        assert a.index in range(PARTS);part(a.index)
    else:aggregate()
