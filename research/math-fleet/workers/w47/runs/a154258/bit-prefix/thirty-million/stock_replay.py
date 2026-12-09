"""Replay the 250 pinned Sun modules, all translated segments, and the sharp original theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PREFIX=Path('research/math-fleet/workers/w47/runs/a154258')
RECEIPT=PREFIX/'bit-prefix/four-million-shells/pinned-linux-original-three-after-two-deletions.json'
PROGRAMS=['make_segments.py','make_sharp.py','public_modules.py','run_segments.py','split_segment.py',
          'join_intervals.py','close_interval.py','SegmentSieveCore.lean','CertifiedRange.lean','DivisorPages.lean']
PINS={'formal':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','baseline':'34948af6104500fd4fb7d50ffd96ea2f1842cd48'}

def read_imports(text):
    found=[]
    for line in text.splitlines():
        line=line.partition('--')[0].strip()
        match=re.fullmatch(r'(?:(?:public|private|meta) )*import (.+)',line)
        if match:
            found.extend(t for t in match.group(1).split() if t!='all')
    return found

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def prefix_sources(receipts, public, mathlib):
    """Resolve the exact archived six-million-input extension, including its Mathlib bridge."""
    upper = 10_004_000
    cursor = 4_004_001
    modules = {}
    def register(rows):
        for row in rows:
            name = row['module']
            source = public / (name + '.lean')
            assert row['exit_code'] == 0 and sha(source) == row['source_sha256'], name
            modules[name] = source
    register(json.loads((receipts / 'common.json').read_text(encoding='utf-8')))
    while cursor <= upper:
        doc = json.loads((receipts / f'{cursor}.json').read_text(encoding='utf-8'))
        assert doc['interval']['start'] == cursor <= doc['interval']['end'] <= upper
        register(doc['modules'])
        cursor = doc['interval']['end'] + 1
    join = json.loads((receipts / 'range-4004001-10004000.json').read_text(encoding='utf-8'))
    assert (join['first'], join['last']) == (4_004_001, upper)
    register(join['modules'])
    assert cursor == upper + 1 and len(modules) == 489
    modules['TranslatedCore'] = public / 'TranslatedCore.lean'
    for name in ['ExactRepresentation', 'OriginalIntervalGlue', 'OriginalThrough10004000']:
        modules[name] = mathlib / (name + '.lean')
    return modules

def run():
    ap=argparse.ArgumentParser()
    for name in ['proof','baseline','formal','results']:
        ap.add_argument('--'+name,type=Path,required=True)
    ap.add_argument('--archived-ten-million', action='store_true',
                    help='Replay the archived prefix through 10004000 and check the original witness statement.')
    ap.add_argument('--through', type=int, choices=[30_000_000, 40_000_000, 100_000_000], default=30_000_000)
    args=ap.parse_args()
    formal,proof,baseline,results=map(Path.resolve,[args.formal,args.proof,args.baseline,args.results])
    for name,path in [('formal',formal),('baseline',baseline)]:
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=path,text=True).strip()==PINS[name]
    project=proof/PREFIX/'bit-prefix/thirty-million'
    stock=json.loads((proof/RECEIPT).read_text())
    assert stock['source_pin']==PINS['baseline'] and len(stock['modules'])==250
    results.mkdir(parents=True,exist_ok=True)
    stage=results/'runner'
    base=results/'base'
    output=results/'build'
    generated=results/'generated'
    logs=results/'checks'
    for d in [stage,base,output,logs]:
        d.mkdir(exist_ok=True)
    for f in PROGRAMS:
        shutil.copyfile(project/f,stage/f)
    mods={m['module']:m for m in stock['modules']}
    sources={name:baseline/m['repository_path'] for name,m in mods.items()}
    deps={}
    mathlib=set()
    for name,path in sources.items():
        assert sha(path)==mods[name]['source_sha256'],name
        imports=read_imports(path.read_text(encoding='utf-8'))
        deps[name]=[m for m in imports if m in mods]
        mathlib.update(m for m in imports if m=='Mathlib' or m.startswith('Mathlib.'))
    for path in (project/'mathlib').glob('*.lean'):
        mathlib.update(m for m in read_imports(path.read_text(encoding='utf-8')) if m.startswith('Mathlib.'))
    subprocess.run(['lake','exe','cache','get',*sorted(mathlib)],cwd=formal,check=True)
    pinned_binary = os.environ.get('W47_PINNED_LEAN_EXE')
    lean = Path(pinned_binary) if pinned_binary else Path(subprocess.check_output(
        ['elan','which','lean'],cwd=formal,text=True).strip())
    version=subprocess.check_output([lean,'--version'],text=True,encoding='utf-8').strip()
    assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    lib=subprocess.check_output(['lake','env',sys.executable,'-c','import os; print(os.environ["LEAN_PATH"])'],cwd=formal,text=True).strip()
    # Lake versions may return absolute paths or paths relative to the project.
    lib=os.pathsep.join(str((formal/p).resolve()) for p in lib.split(os.pathsep) if p)
    search=os.pathsep.join([str(output),str(base),lib])
    env=dict(os.environ,LEAN_PATH=search,PYTHONUTF8='1')
    def checker(name,source,dest):
        target=dest/(name+'.lean')
        if target!=source:
            shutil.copyfile(source,target)
        cmd=[str(lean),'-j1','-M4200','-DwarningAsError=true','-o',name+'.olean',target.name]
        start=time.monotonic()
        cp=subprocess.run(cmd,cwd=dest,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
        entry=dict(module=name,lean=version,source_sha256=sha(target),command=cmd,exit_code=cp.returncode,stdout=cp.stdout,seconds=round(time.monotonic()-start,3))
        (logs/(name+'.json')).write_text(json.dumps(entry,indent=2)+'\n',encoding='utf-8')
        print(name,cp.returncode,flush=True)
        if cp.returncode:
            raise RuntimeError(cp.stdout)
        for names in re.findall(r'depends on axioms: \[([^\]]*)\]',cp.stdout):
            assert set(names.split(', '))<={'propext','Classical.choice','Quot.sound'}
        return entry
    done=set()
    def build_base(name):
        if name in done:
            return
        for dep in deps[name]:
            build_base(dep)
        checker(name,sources[name],base)
        done.add(name)
    if args.archived_ten_million:
        archived = prefix_sources(project/'public-receipts', project/'public', project/'mathlib')
        terminal = 'OriginalThrough10004000'
        checked = {}
        def build_prefix(name):
            if name in checked:
                return
            source = archived[name]
            for dep in read_imports(source.read_text(encoding='utf-8')):
                if dep in archived:
                    build_prefix(dep)
                elif dep in mods:
                    build_base(dep)
                elif not dep.startswith(('Mathlib.', 'Init.', 'Lean.', 'Std.')):
                    raise ValueError(f'Unresolved import in {name}: {dep}')
            checked[name] = checker(name, source, output)
        build_prefix(terminal)
        final = checked[terminal]
        assert re.search(r"'A154258\.SegmentedPrimeCover\.represent_10004000' depends on axioms: \[[^\]]*\]",
                         final['stdout']), final['stdout']
        receipt = dict(first=5, last=10_004_000, count=10_003_996,
                       proof_pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=proof,text=True).strip(),
                       formal_pin=PINS['formal'], baseline_pin=PINS['baseline'], lean=version,
                       archived_modules=len(checked), baseline_modules=len(done), terminal=final)
        (logs/'pinned-original-through-10004000.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(receipt),flush=True)
        return
    for name in mods:
        build_base(name)
    def python(name,*argv):
        subprocess.run([sys.executable,'-X','utf8',str(stage/(name+'.py')),*map(str,argv)],cwd=stage,env=env,check=True)
    python('make_segments','--output',generated,'--through',args.through)
    python('run_segments','--public-modules','--generated',generated,'--build',output,'--lean',lean,'--base-modules',base)
    python('make_sharp',output)
    checker('TranslatedCore',project/'public/TranslatedCore.lean',output)
    for name in ['SharpTable',*[f'SharpRows{a:02}' for a in range(0,28,2)],'SharpLower','SharpWitness']:
        checker(name,output/(name+'.lean'),output)
    for name in ['ExactRepresentation','SharpOriginalLower','SharpOriginalBudget','UniformBudget']:
        checker(name,project/'mathlib'/(name+'.lean'),output)
    receipts=stage/'public-receipts'
    if args.through == 100_000_000:
        from make_segments import HUNDRED_MILLION_EXCEPTIONS
        hundred = project.parent / 'hundred-million'
        checker('ExactOffset', hundred/'ExactOffset.lean', output)
        first = 196_444
        for n in HUNDRED_MILLION_EXCEPTIONS:
            name = f'Point{n}'
            checker(name, hundred/(name+'.lean'), output)
            python('join_intervals', first, n-1, '--private-imports', '--receipts', receipts,
                   '--build', output, '--lean', lean, '--base-modules', base)
            first = n+1
        python('join_intervals', first, args.through, '--private-imports', '--receipts', receipts,
               '--build', output, '--lean', lean, '--base-modules', base)
        final = checker('HundredMillionBudget', hundred/'HundredMillionBudget.lean', output)
        for name in ['ordinary_cap_100000000','old_budget_fails_iff_100000000','uniform_100000000','represent_100000000']:
            assert f"'A154258.SegmentedPrimeCover.{name}' depends on axioms" in final['stdout'], name
        manifest = json.loads((generated/'segments.json').read_text(encoding='utf-8'))
        assert sum(record['end']-record['start']+1 for record in manifest) == args.through-196_443-5
        record = dict(first=5, last=args.through, count=args.through-4, original_shift_bound=976753,
                      old_bound=196443, exceptional_inputs=list(HUNDRED_MILLION_EXCEPTIONS),
                      ordinary_segments=len(manifest), proof_pin=subprocess.check_output(
                          ['git','rev-parse','HEAD'],cwd=proof,text=True).strip(),
                      baseline_pin=PINS['baseline'],formal_pin=PINS['formal'],lean=version,terminal=final)
        (receipts/'OriginalThrough100000000Sharp.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(record),flush=True)
        return
    python('join_intervals',196444,args.through,'--private-imports','--receipts',receipts,'--build',output,'--lean',lean,'--base-modules',base)
    python('close_interval',args.through,'--uniform','--private-imports','--receipts',receipts,'--build',output,'--lean',lean,'--lean-path',search)
    official=receipts/f'OriginalThrough{args.through}Sharp.json'
    assert json.loads(official.read_text())['exit_code']==0
    print(official.read_text(encoding='utf-8'),flush=True)

if __name__=='__main__':
    run()
