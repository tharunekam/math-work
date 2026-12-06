"""Verify all placements of a dense 33-site subinterval in a left half of size 21."""
from pathlib import Path
import hashlib,json,os,subprocess,time,sys,re
import argparse,io,zipfile,shutil
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('project',type=Path)
parser.add_argument('prior',type=Path)
parser.add_argument('compiler',type=Path)
parser.add_argument('--prepared',action='store_true',help='use an independently verified project containing Window33Screen')
parser.add_argument('--only',type=int,choices=range(13),help='verify just one placement')
args=parser.parse_args()
build=args.project.resolve();lean=args.compiler.resolve();out=build/'dense-windows';out.mkdir(parents=True,exist_ok=True)
os.environ.update(W382_PROJECT=str(build),W382_LEAN=str(lean),W382_PAGES=str(out))
from check_physical_pages import make_case
ns='Erdos142Interval90.Window33'
version=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version

def bootstrap():
    sys.path.insert(0,str(root.parent/'boundary'))
    from masked_partition_project import prepare
    stock,stock_version,_,_,_=prepare(build,args.prior.resolve(),lean,'Fibre21','Erdos142Interval90.Fibre21.Checked')
    assert stock_version==version
    source=subprocess.check_output(['gh','api','repos/'+os.environ['GITHUB_REPOSITORY']+'/actions/artifacts/15945172647/zip'])
    assert hashlib.sha256(source).hexdigest()=='aef15b0ed3338683ae6c1e126f84f57c96832923b4f083a69f3a7cb3963c38c8'
    with zipfile.ZipFile(io.BytesIO(source)) as saved:
        assert saved.testzip() is None
        for entry in saved.namelist():
            if re.fullmatch(r'Dense33(?:Base|Complete|Part[0-9]+)\.(?:lean|olean)',entry):
                (build/entry).write_bytes(saved.read(entry))
    assert (build/'Dense33Complete.olean').stat().st_size>0
    dirs=[root/'physical-checked',root]+[root.parent/f for f in ('lean','extrema','forest','unit','affine','joins','halves','boundary')]
    def ensure(name):
        if name=='Std' or (build/(name+'.olean')).is_file():return
        path=build/(name+'.lean')
        if not path.exists():
            original=next(folder/path.name for folder in dirs if (folder/path.name).is_file())
            shutil.copyfile(original,path)
        for dep in stock.imports(path):ensure(dep)
        stock.kernel(build,name)
    ensure('Window33Screen')
    ensure('Orientation')
data=json.loads((root/'dense33-fronts.json').read_bytes())
seeds=[7350354871,7365648823,7969628599,7970144695,7970144731,7977791707]
cases=sorted(map(int,data['programs']))
def check(name,deps,body):
    src='\n'.join(['import '+m for m in deps]+['namespace '+ns,'open FourTermInterval FourTermInterval.Extrema',
        'open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalDecision.Checked',
        'set_option maxRecDepth 65536','set_option maxHeartbeats 0','']+body+['end '+ns,''])
    path=out/(name+'.lean');rec=out/(name+'.json');digest=hashlib.sha256(src.encode()).hexdigest()
    if rec.exists() and (out/(name+'.olean')).is_file():
        r=json.loads(rec.read_text())
        if r['clean'] and r['sha256']==digest and path.read_text()==src and (out/(name+'.olean')).stat().st_size>0:return
    path.write_text(src);cmd=[str(lean),'-j1','-o',name+'.olean',name+'.lean']
    with (out/(name+'.log')).open('w') as f:
        t=time.monotonic();c=subprocess.run(cmd,cwd=out,env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,[out,build]))},stdout=f,stderr=subprocess.STDOUT,timeout=1800)
    log=(out/(name+'.log')).read_text()
    clean=c.returncode==0 and not re.search(r'\b(?:error|warning|sorryAx)\b',log) and ('depends on axioms:' in log or 'does not depend on any axioms' in log)
    reports=re.findall(r'depends on axioms: \[([^\]]*)\]',log)
    clean=clean and all(all(x.strip() in {'propext','Classical.choice','Quot.sound'} for x in report.split(',')) for report in reports)
    rec.write_text(json.dumps(dict(module=name,command=cmd,lean_version=version,source_commit=os.environ.get('GITHUB_SHA'),exit_status=c.returncode,clean=clean,sha256=digest,seconds=time.monotonic()-t,stdout=log),indent=2)+'\n')
    print(name,c.returncode,round(time.monotonic()-t,1),log[:360],flush=True)
    if not clean:raise SystemExit(1)
def suff(w):
    ix=cases.index(w);name='Window33Suffix'+str(ix)
    body=make_case(w,19,data['programs'][str(w)],ix)
    j=next(i for i,line in enumerate(body) if line.startswith('theorem safe'))
    match=re.search(r'fixed (bank\d+x\d+) ',body[j]);assert match;term=match[1]
    closing=[f'theorem available{ix} (off : Nat) : Screen {w} off := finished off {term} {term}Ok',f'#print axioms available{ix}']
    if j<=72 or ix==0:
        check(name,['Window33Screen'],body[:j]+closing)
        return name
    groups=[body[start:min(start+18,j)] for start in range(0,j,18)]
    locator={}
    for page,lines in enumerate(groups):
        declarations=[line.split()[2] for line in lines if line.startswith('private def ')]
        refs={locator[word] for line in lines for word in re.findall(r'bank[0-9]+x[0-9]+',line) if word in locator}
        page_name=f'{name}Page{page:03}'
        residual=[line.removeprefix('private ') for line in lines]
        check(page_name,['Window33Screen',*sorted(refs)],residual+[f'#print axioms {declarations[-1]}Ok'])
        locator.update({word:page_name for word in declarations})
    check(name,['Window33Screen',locator[term]],closing)
    return name
def location(a):
    body=[];deps=set()
    def visit(t,w,off):
        if t=='reject':return f'(reject {w} {off} (by decide +kernel))'
        if t=='hit':
            dep=suff(w);deps.add(dep);return '(available'+str(cases.index(w))+' '+str(off)+')'
        j,no,yes=t;b=1<<j
        return f'(branch (j := {j}) (by decide) {visit(no,w,off|b)} {visit(yes,w|b,off)})'
    for i,v in enumerate(seeds):
        w=v<<a;off=(((1<<33)-1)^v)<<a
        term=visit(data['trees'][f'{a}:{v}'],w,off)
        body+=[f'private theorem seed{a}x{i} : Screen (OnWindow {a} {v}) (OffWindow {a} {v}) :=',f'  {term}']
    body += [f'theorem window{a} : Recognised {a} := by','  intro v member',
        '  simp only [Dense33.targets,List.mem_cons,List.not_mem_nil,or_false] at member',
        '  rcases member with h | h | h | h | h | h']+[f'  · subst v; exact seed{a}x{i}' for i in range(6)]
    if a==12:
        body+=['theorem sparseFront {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)',
          '    (sparse : count s 0 12 ≤ 2) : count s 0 90 ≤ 40 := by',
          '  have cut : count s 0 45 = count s 0 12 + count s 12 33 := count_append s 0 12 33',
          '  exact apply_window (a:=12) (by decide) window12 free size (by omega)',
          '#print axioms sparseFront']
    else:body+=[f'#print axioms window{a}']
    check('Window33At'+str(a),['Window33Screen',*sorted(deps)],body)
def finish():
    lines=['private theorem lookup : ∀ a : Nat, a+33 ≤ 45 → Recognised a']
    lines += [f'  | {a}, _ => window{a}' for a in range(13)]
    lines += ['  | a+13, h => by omega','',
        'theorem all_dense_windows {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)',
        '    (a : Nat) (fits : a+33 ≤ 45) (dense : 19 ≤ count s a 33) : count s 0 90 ≤ 40 :=',
        '  apply_window fits (lookup a fits) free size dense','#print axioms all_dense_windows']
    check('Window33All',['Window33At'+str(a) for a in range(13)],lines)
if __name__=='__main__':
    if not args.prepared:bootstrap()
    if args.only is not None:
        location(args.only)
    else:
        for a in (12,*range(12)):location(a)
        finish()
