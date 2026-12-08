#!/usr/bin/env python3
"""Generate and kernel-check the complete prime-covering row for a selected base.

    python replay_row.py --repo CHECKOUT --archive row-arithmetic.jsonl.gz \
        --w 5849 --work /tmp/row5849

For a different base choose a new work directory. With --prepare-only the
tool rebuilds and validates the entire state tree from the arithmetic archive
and emits the specialized Lean/Python sources, without invoking Lean.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
import gzip
import json
import os
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
TARGET=Fraction(4196191,4194304)

def find_file(repo,name):
    canonical=repo/'lemmas'/name
    if canonical.is_file():return canonical
    matches=sorted((repo/'verification/erdos1052').rglob(name))
    if not matches:raise FileNotFoundError(name)
    contents={sha256(f.read_bytes()).hexdigest() for f in matches}
    if len(contents)!=1:raise ValueError(f'Ambiguous {name}: {matches}')
    return matches[0]

def read_row(archive,w):
    with gzip.open(archive,'rt') as source:
        for line in source:
            row=json.loads(line)
            if row['w']==w:return row
    raise ValueError(f'No row for w={w} in {archive}')

def make_tree(row):
    w=row['w'];entries={}
    for level,_,blocks in row['levels']:
        for fs,observations in blocks:
            tags=tuple(q for q,price in fs)
            for ordinal,ex,n,d,upper in observations:
                key=(2**ex,n,d,*tags)
                if key in entries:raise ValueError(f'Duplicate state {key}')
                entries[key]=(1 if upper else 3,2**level)
    for ordinal,raw,tags,n,d in row['low']:
        key=(2**raw,n,d,*tags)
        if key in entries:raise ValueError(f'Duplicate state {key}')
        entries[key]=(0,None)
    def allowed(p):
        return (p>=2100 and p!=w and all((p+1)%q for q in (3,5,7,19))
                and all(pow(a,p-1,p)==1 for a in (2,3,5,7,11)))
    @lru_cache(None)
    def pool(L,tags):
        ds=[1]
        for q in reversed(tags):ds += [q*d for d in ds if q*d<L]
        out=[]
        for d in ds:
            v=d
            while v<L:
                p=(1<<(L//v).bit_length())*v-1
                if L<=p<2*L and allowed(p):out.append((p,d))
                v*=w
        return out
    active=set();seen=set();out=[]
    def visit(key):
        if key in active:raise ValueError(f'Cycle at {key}')
        if key in seen:raise ValueError(f'Repeated certificate state {key}')
        seen.add(key);active.add(key)
        raw,n,d,*tags=key;ratio=Fraction(n,d);kind,L=entries[key]
        if (ratio>=TARGET)!=(kind==0):raise ValueError(f'Inconsistent lower prune at {key}')
        cs=[]
        if kind==3:
            gap=TARGET/ratio-1
            expected=max(raw,1<<((1+gap.denominator//gap.numerator).bit_length()-1))
            if L!=expected:raise ValueError(f'Wrong gap floor at {key}')
            choices=[[]]
            for pd in reversed(pool(L,tuple(tags))):choices += [[pd,*s] for s in choices]
            tprod=prod(tags)
            for choice in choices:
                div=prod(v for p,v in choice)
                if tprod%div:continue
                left=tprod//div;extra=[]
                for t in tags:
                    if left%t==0:
                        extra.append(t);left//=t
                if left!=1:raise ValueError(f'Unconsumed tag pool at {key}')
                rr=ratio*prod(Fraction(p+1,p) for p,v in choice)
                c=(2*L,rr.numerator,rr.denominator,*sorted(extra+[p for p,v in choice]))
                cs.append(c)
        out.append([list(key),kind,[list(c) for c in cs]])
        for c in cs:visit(c)
        active.remove(key)
    visit((2048,1,1,31,223,607))
    if seen!=entries.keys():raise ValueError(f'Unreached arithmetic states: {len(entries.keys()-seen)}')
    if any(sum(x[1]==k for x in out)!=cnt for k,cnt in zip((0,1,3),row['counts'])):raise ValueError('Wrong prune counts')
    return out

def split_arithmetic(work,w,source):
    """Keep level definitions and checked theorem verbatim, compiling levels in separate modules."""
    import re
    levels=list(re.finditer(r'^def lv(\d+) : Level :=',source,re.MULTILINE))
    if not levels:raise ValueError('Arithmetic row contains no levels.')
    bottom=source.index('def levels : List Level :=')
    before=source[:levels[0].start()]
    namespace=f'namespace WitegPruneRow{w}'
    scope=source[source.index(namespace):source.index('def cfg : Header :=')]
    end=f'end\nend WitegPruneRow{w}\n'
    base=f'ArithmeticBase{w}'
    (work/(base+'.lean')).write_text(before.replace('private theorem ','theorem ')+end)
    modules=[base]
    for j,match in enumerate(levels):
        if int(match[1])!=j:raise ValueError('Unexpected arithmetic level numbering.')
        nxt=levels[j+1].start() if j+1<len(levels) else bottom
        module=f'ArithmeticLevel{w}_{j:03d}'
        definition=source[match.start():nxt].replace('private theorem ','theorem ')
        (work/(module+'.lean')).write_text(f'module\nprelude\npublic import {base}\n@[expose] public section\n'+scope+definition+end)
        modules.append(module)
    imports=''.join(f'public import {m}\n' for m in modules)
    (work/f'WitegPruneRow{w}.lean').write_text('module\nprelude\n'+imports+'@[expose] public section\n'+scope+source[bottom:])
    return modules

def main():
    ap=ArgumentParser(description=__doc__);ap.add_argument('--repo',type=Path,required=True)
    ap.add_argument('--archive',type=Path);ap.add_argument('--work',type=Path,required=True)
    ap.add_argument('--w',type=int,required=True);ap.add_argument('--lean',default='lean')
    ap.add_argument('--prepare-only',action='store_true')
    ap.add_argument('--split-arithmetic',action='store_true',help='Compile the arithmetic levels separately to reduce peak memory.')
    args=ap.parse_args();repo=args.repo.resolve();work=args.work.resolve();w=args.w
    if w<2:raise ValueError('The base must exceed one.')
    if work==repo or work.is_relative_to(repo):raise ValueError('Choose an external build directory.')
    work.mkdir(parents=True,exist_ok=True)
    archive=args.archive or find_file(repo,'row-arithmetic.jsonl.gz')
    row=read_row(archive,w);tree=make_tree(row)
    if row['Z_exp']!=53:raise ValueError('This certificate uses Z = 2^53.')
    bound=work/'input-binding.json'
    pins={'w':w,'row_hash':sha256(json.dumps(row,sort_keys=True).encode()).hexdigest(),'nodes':len(tree)}
    if bound.exists() and json.loads(bound.read_text())!=pins:raise ValueError('Work directory is bound to a different input.')
    bound.write_text(json.dumps(pins,indent=2)+'\n')
    (work/f'arithmetic-{w}.json').write_text(json.dumps(row)+'\n')
    (work/f'tree-{w}.json').write_text(json.dumps(tree)+'\n')
    maker=find_file(repo,'generate_prune.py');sp=spec_from_file_location('arithmetic_generator',maker)
    gen=module_from_spec(sp);sp.loader.exec_module(gen)
    row_source=gen.lean_row(row)
    if args.split_arithmetic:
        arithmetic_modules=split_arithmetic(work,w,row_source)
    else:
        (work/f'WitegPruneRow{w}.lean').write_text(row_source)
        arithmetic_modules=[]
    forest=args.repo.resolve()/'verification/erdos1052/witeg-forest'
    for mod in ['Lookup','FinalForest','FastLookup','TinySort','BranchNodes','WitegPruneArithmetic',
                'WitegTagConsume','WitegTreeTraversal','WitegPruneSound','CapSound','PrimePoolCover','PrimeFloorSound','PrimeFloorLookup','CoveredBranch']:
        if mod in ['WitegTagConsume','WitegTreeTraversal']:src=repo/'lemmas'/(mod+'.lean')
        elif mod in ['Lookup','FinalForest']:src=forest/(mod+'.lean')
        elif (HERE/(mod+'.lean')).is_file():src=HERE/(mod+'.lean')
        else:src=find_file(repo,mod+'.lean')
        shutil.copyfile(src,work/(mod+'.lean'))
    for name in ['FloorBridge.lean','RowClosure.lean','FlagSound.lean','check_floor_rows.py','check_bridge.py',
                 'check_covered_branches.py','check_closure.py']:
        src=(HERE/name).read_text().replace('5849',str(w))
        src=src.replace("['flock','/tmp/oma-b0c4-lean.lock','./run'","['./run'")
        src=src.replace('==122\n','==sum(row[\'counts\'][1:])\n')
        src=src.replace('130-state',f'{len(tree)}-state')
        (work/name).write_text(src)
    env=dict(os.environ)
    env['LEAN_PATH']=str(work)+(os.pathsep+env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
    lean=shutil.which(args.lean) or args.lean
    command=(['flock', os.environ['WITEG_LEAN_LOCK']] if os.environ.get('WITEG_LEAN_LOCK') else [])+[lean,'-j1','-DElab.async=false','-DwarningAsError=true']
    runner=work/'run';runner.write_text('#!'+sys.executable+'\nimport os,sys\ncmd='+repr(command)+'\nos.execvp(cmd[0],cmd+sys.argv[1:])\n');runner.chmod(0o755)
    print(f'Prepared base {w}: {len(tree)} states, {row["counts"]} (lower, upper, expanded).',flush=True)
    if args.prepare_only:return
    version=subprocess.check_output([lean,'--version'],env=env,text=True)
    if '4.33.1' not in version or '819816b2e0a3' not in version:raise ValueError(f'Expected the pinned Lean 4.33.1 release, got {version}')
    def compile(name):
        subprocess.run([str(runner),'-o',name+'.olean',name+'.lean'],env=env,cwd=work,check=True)
    def stage(name):
        subprocess.run([sys.executable,'-u',name+'.py'],env=env,cwd=work,check=True)
    for mod in ['Lookup','FastLookup','WitegTagConsume','WitegTreeTraversal','FinalForest','BranchNodes',
                'TinySort','PrimePoolCover','PrimeFloorSound','PrimeFloorLookup','WitegPruneArithmetic','WitegPruneSound','CapSound',*arithmetic_modules,f'WitegPruneRow{w}',
                'FloorBridge','CoveredBranch']:compile(mod)
    stage('check_floor_rows');stage('check_bridge');stage('check_covered_branches')
    compile('RowClosure');compile('FlagSound');stage('check_closure')
    latest=json.loads((work/'guarded-closure-verified.json').read_text())[-1]
    expected=f'WitegRow{w}.root_excluded'
    if latest['exit_code'] or expected not in latest['stdout']:raise ValueError('Root theorem receipt missing.')
    print(latest['stdout'].strip(),flush=True)

if __name__=='__main__':main()
