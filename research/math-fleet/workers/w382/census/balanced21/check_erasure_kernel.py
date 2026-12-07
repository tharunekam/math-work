"""Check the 4,433 disjoint-witness pairs in small ordinary-Lean modules and join them."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,time
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('build',type=Path)
p.add_argument('compiler',type=Path)
p.add_argument('out',type=Path)
p.add_argument('--pages',type=int)
args=p.parse_args()
root=Path(__file__).resolve().parent
out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
build=args.build.resolve();compiler=args.compiler.resolve()
env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,[out,build]))}
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
version=subprocess.check_output([str(compiler),'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
tsv=root/'deletion-crossings.tsv'
verify=json.loads((root/'erasure-replay.json').read_bytes())
assert digest(tsv)==verify['disjoint_witness_sha256'] and verify['single_site_deletions_checked']==186186
data=[]
for line in tsv.read_text().splitlines():
    l,r,k,a,d,b,e=map(int,line.split());assert k==2
    data.append((l,r,a,d,b,e))
assert len(data)==4433
ns='Erdos142Interval90.CrossingData'
def kernel(name,imports,body,exports,extra=None):
    src=out/(name+'.lean')
    txt='\n'.join(['import '+m for m in imports]+['namespace '+ns,'']+body+['#print axioms '+x for x in exports]+['end '+ns,''])
    rec=out/(name+'.json');obj=out/(name+'.olean')
    if rec.exists() and src.is_file() and obj.is_file() and src.read_text()==txt:
        old=json.loads(rec.read_bytes())
        if old['exit_status']==0 and old.get('olean_sha256')==digest(obj) and old.get('compiler')==version:return
    src.write_text(txt)
    command=[str(compiler),'-DwarningAsError=true','-j1','--json','-o',obj.name,src.name];t=time.monotonic()
    result=subprocess.run(command,cwd=out,env=env,capture_output=True,text=True)
    (out/(name+'.jsonl')).write_text(result.stdout)
    report=dict(compiler=version,command=command,exit_status=result.returncode,stderr=result.stderr,
        hash=digest(src),seconds=round(time.monotonic()-t,3),input_module_hashes={m:digest(next(f for f in [out/(m+'.olean'),build/(m+'.olean')] if f.is_file())) for m in imports},extra=extra)
    rec.write_text(json.dumps(report,indent=2)+'\n')
    if result.returncode or result.stderr:raise RuntimeError(name+' '+str(result.returncode)+' '+result.stdout[:1500]+result.stderr[:300])
    audit={}
    for line in result.stdout.splitlines():
        objmsg=json.loads(line);assert objmsg['severity']=='information'
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",objmsg['data'].strip())
        assert m and m[1] not in audit
        audit[m[1]]=sorted(s.strip() for s in (m[2] or '').split(',') if s.strip())
        assert set(audit[m[1]])<={'propext','Quot.sound','Classical.choice'}
    assert set(audit)=={ns+'.'+n for n in exports}
    report.update(olean_sha256=digest(obj),axioms=audit)
    rec.write_text(json.dumps(report,indent=2)+'\n')
    print(name,report['seconds'],flush=True)
size=64
groups=[]
for start in range(0,len(data),size):
    k=start//size; idx=f'{k:02}'; block='records'+idx; name='CrossingPage'+idx
    groups.append((name,block))
    if args.pages is not None and k>=args.pages:continue
    body=['def '+block+' : List Record := [',',\n'.join('  ⟨'+', '.join(map(str,row))+'⟩' for row in data[start:start+size])+']','',
          'set_option maxRecDepth 8192 in','set_option maxHeartbeats 0 in',
          'theorem '+block+'_valid : '+block+'.all Record.valid = true := by decide +kernel','']
    kernel(name,['CrossingData'],body,[block+'_valid'],[start,min(start+size,len(data))])
if args.pages is not None:raise SystemExit(0)
def tree(values,compose):
    if len(values)==1:return values[0]
    i=len(values)//2
    return compose(tree(values[:i],compose),tree(values[i:],compose))
rows=[x[1] for x in groups]
body=['private theorem combine {xs ys : List Record} (a : xs.all Record.valid = true) (b : ys.all Record.valid = true) :',
      '    (xs++ys).all Record.valid = true := by simp only [List.all_append,a,b,Bool.and_self]','',
      'def catalogue : List Record := '+tree(rows,lambda a,b:'('+a+' ++ '+b+')'),'',
      'theorem all_checked : catalogue.all Record.valid = true := '+tree([x+'_valid' for x in rows],lambda a,b:'(combine '+a+' '+b+')'),'',
      'theorem after_one_deletion {w : Record} (member : w ∈ catalogue) {s : Nat → Bool} (z : Nat)',
      '    (keep : ∀ i < 90, i ≠ z → on w.left w.right i = true → s i = true) : ¬ FourTermInterval.Free s 90 :=',
      '  exclusion (List.all_eq_true.mp all_checked w member) z keep','']
kernel('BalancedErasureCatalogue',['CrossingErasure',*[m for m,_ in groups]],body,['all_checked','after_one_deletion'],digest(tsv))
