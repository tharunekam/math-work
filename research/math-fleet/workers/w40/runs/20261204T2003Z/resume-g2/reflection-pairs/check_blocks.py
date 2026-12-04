"""Verify reflected unit chains with independently bounded Lean kernel processes."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
import argparse, json, os, re, shutil, subprocess, time
HERE=Path(__file__).resolve().parent
def hash_file(p):
    return sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('lean',type=Path);p.add_argument('work',type=Path)
    p.add_argument('--subset',action='store_true');p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--block',type=int,default=4)
    a=p.parse_args(); lean=a.lean.resolve(); wd=a.work.resolve();wd.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ);env['LEAN_PATH']=str(wd)+':'+env.get('LEAN_PATH','')
    name='W40Pairs61' if a.subset else 'W40Pairs911'
    def compile(mod,src):
        source=wd/(mod+'.lean');obj=wd/(mod+'.olean'); receipt=wd/(mod+'.json')
        if receipt.exists() and source.exists() and obj.exists() and source.read_text()==src:
            old=json.loads(receipt.read_bytes())
            if old['exit']==0 and old['object_sha256']==hash_file(obj):return old
        source.write_text(src)
        cmd=[str(lean),'-j1','-DElab.async=false','-s','131072','-o',obj.name,source.name]
        start=time.monotonic()
        proc=subprocess.run(cmd,cwd=wd,env=env,text=True,capture_output=True)
        rec=dict(module=mod,command=cmd,exit=proc.returncode,seconds=round(time.monotonic()-start,3),
                 source_sha256=hash_file(source),stdout=proc.stdout,stderr=proc.stderr)
        if not proc.returncode:rec['object_sha256']=hash_file(obj)
        receipt.write_text(json.dumps(rec,indent=2)+'\n')
        if proc.returncode:raise RuntimeError((mod,rec))
        return rec
    full=(HERE/'PairData.lean').read_text()
    pre=full.split('def b0 :')[0].replace('import PairCheck','import FastPair').replace('W40PairCheck.checked','W40PairMask.checked')
    records=[int(x,16) for text in re.findall(r'def b\d+ : List Nat := \[(.*?)\]',full)
             for x in text.split(',')]
    if a.subset:
        select=json.loads((HERE.parent/'reflection/hybrid.json').read_bytes())['objectives']['only_unit_pairs']['pair_exceptions']
        filt={(int(u[1:]),int(v[1:])) for u,v in select}
        records=[e for e in records if (e%512,(e>>9)%512) in filt]
    assert len(records)==(61 if a.subset else 911)
    base='W40PairPaths'; start=time.monotonic()
    base_result=compile(base,pre+'\nend W40PairData\n')
    ns='W40PairData' if not a.subset else name
    parts=[records[i:i+a.block] for i in range(0,len(records),a.block)]
    def job(i):
        mod=name+'B'+str(i)
        s=f'import {base}\nnamespace {ns}\nopen W40PairData\ndef b{i} : List Nat := ['+','.join(map(hex,parts[i]))+']\n'
        s+=f'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ntheorem h{i} : b{i}.all verified = true := by decide +kernel\nend {ns}\n'
        rec=compile(mod,s)
        if i%10==0:print(mod,rec['seconds'],flush=True)
        return rec
    with ThreadPoolExecutor(max_workers=a.jobs) as pool: rr=list(pool.map(job,range(len(parts))))
    names=[f'b{i}' for i in range(len(parts))]
    # The main certificate joins only already-proven equalities.
    dest=wd/(name+'.lean');lines=[f'import '+r['module'] for r in rr]+[f'namespace {ns}','open W40PairData W40Coloring W40Rules W40Reflection',
        'set_option maxRecDepth 16384 in','def records : List Nat := '+' ++ '.join(names),
        'set_option maxRecDepth 16384 in','set_option maxHeartbeats 10000000 in','theorem certified : records.all verified = true := by',
        '  simp only [records, List.all_append, '+', '.join(f'h{i}' for i in range(len(parts)))+', Bool.and_self]',
        'theorem result {entry : Nat} (he : entry ∈ records) (h : Coloring) (hp : Packet h)',
        '    (hu : UnitsHold h fixedUnits) (hl : Holds h (cube (left entry)))',
        '    (hr : Holds (mirror h) (cube (right entry))) : Outcome h :=',
        '  W40PairMask.outcome (List.all_eq_true.mp certified entry he) h hp hu hl hr',f'end {ns}']
    if not a.subset:
        def compose(indices):
            if len(indices)==1:
                i=indices[0];return (f'b{i}',f'h{i}')
            mid=len(indices)//2;l,lh=compose(indices[:mid]);r,rh=compose(indices[mid:])
            return f'({l} ++ {r})',f'(append_ok {lh} {rh})'
        expr,proof=compose(list(range(len(parts))))
        begin=lines.index('set_option maxRecDepth 16384 in')
        end=next(i for i,t in enumerate(lines) if t.startswith('theorem result'))
        lines[begin:end]=['private theorem append_ok {a b : List Nat} (l : a.all verified = true) (r : b.all verified = true) : (a ++ b).all verified = true := by rw [List.all_append,l,r]; rfl',
                          'def records : List Nat := '+expr,
                          'theorem certified : records.all verified = true := '+proof]
    lookup=(HERE/'PairLookup.lean').read_text().split('namespace W40PairData',1)[1].replace('end W40PairData','end '+ns).replace('axioms W40PairData.target','axioms '+ns+'.target')
    lines+=['namespace '+ns,'open W40PairData',lookup,f'#print axioms {ns}.certified']
    linked=compile(name,'\n'.join(lines)+'\n')
    digest=sha256((' '.join(map(str,records))+'\n').encode()).hexdigest()
    result=dict(scope=name,version=subprocess.check_output([lean,'--version'],text=True).strip(),entries=len(records),blocks=len(rr),entries_sha256=digest,
                seconds=round(time.monotonic()-start,3),base=base_result,parts=rr,link=linked,fast_checker_sha256=hash_file(HERE/'FastPair.lean'))
    (HERE/(name+'-receipt.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(name,'PASS',result['seconds'],linked['stdout'],flush=True)
if __name__=='__main__':main()
