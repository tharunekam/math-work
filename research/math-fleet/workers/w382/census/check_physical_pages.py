"""Check real physical suffix certificates in original catalogue order, with bounded leaf reductions."""
from pathlib import Path
import hashlib,json,re,os,subprocess,sys,time
from decision_programs import certificate,show_term
root=Path(__file__).resolve().parent
build=Path(os.environ['W382_PROJECT']).resolve();lean=Path(os.environ['W382_LEAN']).resolve()
work=Path(os.environ['W382_PAGES']).resolve();work.mkdir(parents=True,exist_ok=True)
namespace='Erdos142Interval90.PhysicalDecision.Checked'
raw=(root/'compact-dense.tsv').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='df1c1247a3540ba50a511b3c1dc7591484b19f6f40f4d0b7b014cdf9724705ba'
inputs=[(int(w),int(b),code) for w,b,code in (l.split('\t') for l in raw.decode('ascii').splitlines())]
assert len(inputs)==2894
def make_case(w,b,prog,idx):
    tree=certificate(w,b,prog); serial=0; decls=[]
    def visit(node,known,off):
        nonlocal serial
        serial+=1;name=f'bank{idx}x{serial}';k=0
        stack=[node]
        while stack and k<=22:
            t=stack.pop();k+=1
            if isinstance(t,list): stack.extend(t[1:])
        if k<=22:
            term=show_term(node);proof='by decide +kernel'
        else:
            j,no,yes=node
            left=visit(no,known,off|1<<j);right=visit(yes,known|1<<j,off)
            term=f'.split {j} {left} {right}'
            proof=f'split_checked (by decide) {left}Ok {right}Ok'
        decls.extend([f'private def {name} : Certificate := {term}',
            f'private theorem {name}Ok : {name}.check intervalCaps {b} {known} {off} = true := {proof}',''])
        return name
    top=visit(tree,w,0)
    decls.extend([f'theorem safe{idx} : Safe {w} {b} := fun free fixed => result free fixed {top} {top}Ok',''])
    return decls
def build_page(page,items):
    name=f'PhysicalDensePage{page:04}'
    header=['import PhysicalDecisionJoin','namespace '+namespace,'open FourTermInterval FourTermInterval.Extrema',
            'set_option maxRecDepth 65536','set_option maxHeartbeats 0','']
    body=[]; rows=[]
    for idx in items:
        w,b,prog=inputs[idx]
        body.extend(make_case(w,b,prog,idx));rows.append(f'({w},{b})')
    proof='empty'
    for i in reversed(items):proof=f'(cons safe{i} {proof})'
    body += [f'def rows{page:04} : List (Nat × Nat) := ['+','.join(rows)+']',
        f'theorem verified{page:04} : Accurate rows{page:04} := '+proof,
        f'#print axioms verified{page:04}','end '+namespace,'']
    text='\n'.join(header+body);path=work/(name+'.lean');path.write_text(text)
    command=[str(lean),'-j1','-o',name+'.olean',name+'.lean']
    start=time.time()
    with (work/(name+'.log')).open('w') as log:
        p=subprocess.run(command,cwd=work,env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,[work,build]))},stdout=log,stderr=subprocess.STDOUT,timeout=900)
    log=(work/(name+'.log')).read_text()
    result=dict(module=name,indices=items,rows=len(rows),nodes=sum(len(inputs[i][2]) for i in items),
        source_sha256=hashlib.sha256(text.encode()).hexdigest(),command=command,elapsed=time.time()-start,
        stdout=log,exit_status=p.returncode)
    (work/(name+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(name,len(rows),result['nodes'],p.returncode,log.strip()[:300],flush=True)
    return p.returncode==0 and log.strip()==f"'{namespace}.verified{page:04}' depends on axioms: [propext, Classical.choice, Quot.sound]"
def live_plan():
    plan=[];chunk=[];nodes=0
    for i,(w,b,s) in enumerate(inputs):
        if chunk and (nodes+len(s)>400 or len(chunk)>=24):
            plan.append(chunk);chunk=[];nodes=0
        chunk.append(i);nodes+=len(s)
    if chunk:plan.append(chunk)
    return plan
if __name__=='__main__':
    plan=live_plan()
    if sys.argv[1]=='largest':
        idx=max(range(len(inputs)),key=lambda i:len(inputs[i][2])); which=[next(k for k,group in enumerate(plan) if idx in group)]
    else:which=list(range(int(sys.argv[1]),min(int(sys.argv[2]),len(plan))))
    for k in which:
        receipt=work/(f'PhysicalDensePage{k:04}.json')
        if receipt.exists():
            old=json.loads(receipt.read_bytes())
            source=work/(f'PhysicalDensePage{k:04}.lean')
            obj=work/(f'PhysicalDensePage{k:04}.olean')
            if (old['exit_status']==0 and old['indices']==plan[k] and source.is_file() and obj.is_file()
                    and hashlib.sha256(source.read_bytes()).hexdigest()==old['source_sha256']
                    and old['stdout'].strip()==f"'{namespace}.verified{k:04}' depends on axioms: [propext, Classical.choice, Quot.sound]"):
                continue
        if not build_page(k,plan[k]):sys.exit(1)
