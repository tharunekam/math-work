"""Generate and optionally check a finite Sidon proof in memory-isolated Lean processes.

Run the 'compile' command under the existing pinned 'lake env'. The generated
Lean files contain ordinary proofs checked by the kernel. No .olean is shipped.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

FAMILIES = {
    'H11CrossData': ('row', 61, 'checked_row', 'block'),
    'H11ExceptionalDifferences': ('row', 61, 'checked_row', 'checkBlock'),
    'H11InsertionLower': ('ok', 30, 'block_ok', None),
    'H11InsertionUpper': ('ok', 17, 'all_blocks', None),
}
AUDIT = [
    'H11RuzsaCore.core_isSidon', 'H11RuzsaCore.core_ncard',
    'H11ExceptionalDifferences.exceptional_pair_unique',
    'H11CrossExclusion.core_difference_codes', 'H11CrossExclusion.cross_exclusion',
    'H11Complete.original_isSidon', 'H11Complete.finite_horizon',
    'H11InsertionUpper.restored', 'H11InsertionUpper.minimum_deletions',
]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def imports(source):
    return re.findall(r'^import (\S+)$',source,re.M)

def order_graph(files, targets):
    done=set()
    order=[]
    def visit(name,active):
        if name in done:
            return
        if name in active:
            raise ValueError(f'cyclic import through {name}')
        for dep in imports(files[name]):
            if dep in files:
                visit(dep,active|{name})
        order.append(name)
        done.add(name)
    for target in targets:
        visit(target,set())
    return order

def split_family(name,src,tiles):
    prefix,count,aggregate,block=FAMILIES[name]
    first=f'private theorem {prefix}0 :'
    cut=src.index(first)
    aggregate_offset=src.index(f'private theorem {aggregate} ',cut)
    original=src[cut:aggregate_offset]
    base_name=name+'EvidenceBase'
    base=src[:cut]
    if block=='block':
        base=base.replace('private def block (e k : Nat)', 'def block (e k : Nat)')
    if not block:
        # The concrete aggregate proof uses several local definitions from this base.
        # Promoting visibility preserves their types and bodies.
        base=re.sub(r'^private (?=def |theorem |instance )','',base,flags=re.M)
    out={base_name:base+f'\nend {name}\n'}
    # Copy namespace-local opens and options into each new module; definitions
    # in the original namespaces keep their unqualified interpretations.
    pre='\n'.join(line for line in src.splitlines() if line.startswith(('open ','set_option ')))
    header=f'namespace {name}\n\n{pre}\n\n'
    children=[]
    for i in range(count):
        key=prefix+str(i)
        pat=r'^private theorem '+key+r' : (.*?) := by decide$'
        matches=re.findall(pat,original,re.M)
        if len(matches)!=1:
            raise ValueError(f'unrecognized source declaration {name}.{key}')
        if block and tiles:
            small=[f'private theorem tile{j} : {block} exceptional[{i}]! {j} = true := by decide' for j in range(17)]
            proof='\n'.join(small)+f'\n\ntheorem {key} : {matches[0]} := by\n'
            proof+='  apply List.all_eq_true.mpr\n  intro j hj\n  have hlt := List.mem_range.mp hj\n  interval_cases j\n'
            proof+='\n'.join(f'  · exact tile{j}' for j in range(17))+'\n'
        else:
            proof=f'theorem {key} : {matches[0]} := by decide\n'
        child=f'{name}Evidence{i:02d}'
        children.append(child)
        out[child]=f'import {base_name}\n\n'+header+proof+f'\nend {name}\n'
    # Only theorem location/visibility changes. The original aggregate proof
    # and all public downstream proofs are copied directly from source.
    out[name]='\n'.join('import '+mod for mod in [base_name,*children])+'\n\n'+header+src[aggregate_offset:]
    return out

def generate(args):
    target=args.out.resolve()
    if target.exists() and any(target.iterdir()):
        raise SystemExit(f'Output must initially be empty: {target}')
    target.mkdir(parents=True,exist_ok=True)
    origin={p.stem:p.read_text() for p in args.source.glob('*.lean')}
    original_order=order_graph(origin,['H11Complete','H11InsertionUpper'])
    sources={}
    for name in original_order:
        if name in FAMILIES and (FAMILIES[name][3] or args.all_families):
            sources.update(split_family(name,origin[name],not args.whole_rows))
        else:
            sources[name]=origin[name]
    sources['ShardAudit']='import H11Complete\nimport H11InsertionUpper\n\n'+'\n'.join('#print axioms '+key for key in AUDIT)+'\n'
    order=order_graph(sources,['ShardAudit'])
    for name in order:
        (target/(name+'.lean')).write_text(sources[name])
    plan={'inputs':{n:digest((args.source/(n+'.lean')).read_bytes()) for n in original_order},
          'order':order,'modules':{n:digest((target/(n+'.lean')).read_bytes()) for n in order},'audit':AUDIT}
    (target/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
    print(f'{len(order)} Lean processes. Plan: {target/"plan.json"}')

def compile_modules(args):
    dst=args.out.resolve()
    plan=json.loads((dst/'plan.json').read_text())
    for name,expected in plan['modules'].items():
        if digest((dst/(name+'.lean')).read_bytes())!=expected:
            raise SystemExit(f'Generated module changed: {name}')
    obj=dst/'objects'
    logs=dst/'logs'
    if obj.exists() and any(obj.iterdir()):
        raise SystemExit('An empty object directory is required for this run')
    obj.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    env=os.environ.copy()
    inherited=[str(Path(x).resolve()) for x in env.get('LEAN_PATH','').split(os.pathsep) if x]
    env['LEAN_PATH']=os.pathsep.join([str(obj),*inherited])
    # Resolve the pinned compiler here, before switching to a generated directory.
    prefix=subprocess.check_output(['lean','--print-prefix'],env=env,text=True).strip()
    lean=str(Path(prefix)/'bin'/'lean')
    if not Path(lean).is_file():
        raise SystemExit(f'Missing pinned compiler: {lean}')
    completed=[]
    for j,name in enumerate(plan['order'],1):
        start=time.monotonic()
        cmd=[lean,'-DwarningAsError=true','-o',str(obj/(name+'.olean')),name+'.lean']
        log=logs/(name+'.log')
        with log.open('w') as f:
            result=subprocess.run(cmd,cwd=dst,env=env,stdout=f,stderr=subprocess.STDOUT)
        print(f'{j}/{len(plan["order"])} {name}: {result.returncode}, {time.monotonic()-start:.2f}s',flush=True)
        if result.returncode:
            raise SystemExit(log.read_text()[-12000:] or f'Lean failed for {name}: {result.returncode}')
        completed.append(name)
    report=(logs/'ShardAudit.log').read_text()
    allowed={'propext','Classical.choice','Quot.sound'}
    for name in plan['audit']:
        hit=re.search(r"'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",report)
        if hit is None:
            raise SystemExit(f'Missing audit output for {name}')
        used={x.strip() for x in (hit.group(1) or '').split(',') if x.strip()}
        if used-allowed:
            raise SystemExit(f'Unexpected axioms for {name}: {sorted(used-allowed)}')
    print(report)
    (dst/'checked.json').write_text(json.dumps({'lean':subprocess.check_output([lean,'--version'],env=env,text=True).strip(),
      'processes':len(completed),'inputs':plan['inputs'],'audit':plan['audit']},indent=2)+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    commands=parser.add_subparsers(dest='command',required=True)
    gen=commands.add_parser('generate')
    gen.add_argument('--source',type=Path,required=True)
    gen.add_argument('--out',type=Path,required=True)
    gen.add_argument('--all-families',action='store_true',help='also isolate lower and upper insertion row blocks')
    gen.add_argument('--whole-rows',action='store_true',help='keep the original by-decide proof for each 2,049-value row')
    comp=commands.add_parser('compile')
    comp.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    (generate if args.command=='generate' else compile_modules)(args)
