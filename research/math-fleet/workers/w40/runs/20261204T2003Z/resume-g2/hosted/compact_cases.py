"""Rebuild pinned grouped inputs and kernel-check the 95 leaves of the unit-pair cover."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time

HERE=Path(__file__).resolve().parent
RESEARCH=HERE.parent
PACKET=RESEARCH.parent
PINS=HERE/'compact-inputs.json'
COMPILER='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
FLAGS=['-j1','-DElab.async=false','-s','131072']
MODULES=[
    ('CanonicalCNF','semantics/CanonicalCNF.lean'),('Colors','semantics/Colors.lean'),
    ('Atoms','semantics/Atoms.lean'),('Rules','semantics/Rules.lean'),('FinalBridge','semantics/FinalBridge.lean'),
    ('DirectInput','direct-input/DirectInput.lean'),
    ('PBoard','packed/PBoard.lean'),('PRows','packed/PRows.lean'),('PCheck','packed/PCheck.lean'),
    ('NumeralTrees','pruned/NumeralTrees.lean'),('DecodeTree','packed/DecodeTree.lean'),
    ('RuleOrdinal','ordinal/RuleOrdinal.lean'),('ClusterGroups','clustered/Groups.lean'),
    ('GroupClause','clustered/GroupClause.lean'),('InverseTriples','clustered/InverseTriples.lean'),
    ('InversePairs','clustered/InversePairs.lean'),('FastGeometry','clustered/FastGeometry.lean'),
    ('PageCheck','clustered/PageCheck.lean'),('SplitCases','clustered/SplitCases.lean')]
EXTRA=['clustered/manifest.json','clustered/trees.tar.xz','clustered/LeafTapes.lean','clustered/page_schedule.py',
       'clustered/scheduled_case.py','pruned/parallel_replay.py','pruned/numerals.py','parallel/replay_boards.py','reflection/hybrid.json','hosted/split_compact.py','hosted/compact_cases.py']
ALLOWED={'propext','Classical.choice','Quot.sound'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')


def inputs():
    return [RESEARCH/f for _,f in MODULES]+[RESEARCH/f for f in EXTRA]+[PACKET/'sat-certified-tree.tar.xz']+[
        PACKET/'sat/canonical-cases'/f'h{i}.cnf' for i in range(1,5)]


def verify_pins():
    known=json.loads(PINS.read_bytes())
    actual={str(p.relative_to(PACKET)):digest(p) for p in inputs()}
    if known!=actual:raise ValueError('Source SHA-256 mismatch: '+str([k for k in set(known)|set(actual) if known.get(k)!=actual.get(k)]))


def selected():
    cover=json.loads((RESEARCH/'reflection/hybrid.json').read_bytes())['objectives']['only_unit_pairs']
    nodes=cover['selected']
    if len(set(nodes))!=95 or len(nodes)!=95 or cover['pair_count']!=61 or cover['unit_pairs']!=61:
        raise ValueError('Expected the 95-cell and 61 reflected-unit-pair cover')
    return sorted(nodes)


def revision():
    return os.environ.get('GITHUB_SHA') or subprocess.check_output(['git','-C',HERE,'rev-parse','HEAD'],text=True).strip()


def version(lean):
    answer=subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version 4.33.1' not in answer or COMPILER not in answer:raise ValueError(answer)
    return answer


def compile_lean(lean, build, module, modules):
    command=[str(lean),*FLAGS,'-o',module+'.olean',module+'.lean']
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),str(modules)]+([os.environ['LEAN_PATH']] if os.environ.get('LEAN_PATH') else [])))
    start=time.monotonic()
    result=subprocess.run(command,cwd=build,env=env,text=True,capture_output=True)
    receipt={'command':command,'module':module,'source_sha256':digest(build/(module+'.lean')),
             'exit_code':result.returncode,'elapsed_seconds':round(time.monotonic()-start,3),
             'stdout':result.stdout,'stderr':result.stderr}
    if result.returncode==0:receipt['olean_sha256']=digest(build/(module+'.olean'))
    dump(build/(module+'.json'),receipt)
    return receipt


def ensure_clean(receipt):
    if receipt['exit_code'] or receipt['stderr'] or re.search(r'\b(?:warning|error):|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler',receipt['stdout']):
        raise RuntimeError(f'{receipt["module"]} did not pass (exit {receipt["exit_code"]}): {receipt["stdout"][-2000:]} {receipt["stderr"][-1000:]}')


def make_inputs(work):
    manifest=json.loads((RESEARCH/'clustered/manifest.json').read_bytes())
    cases={c['node']:c for c in manifest['cases']}
    roots={k:(PACKET/'sat/canonical-cases'/f'h{k}.cnf').read_text().splitlines()[1:] for k in range(1,5)}
    base=roots[1][:-6];index={s:i for i,s in enumerate(base)}
    if len(index)!=35744 or any(v[:-6]!=base for v in roots.values()):raise ValueError('Canonical root rows differ')
    wanted=selected()
    group_ids={cases[k]['group'] for k in wanted}
    members={k for g in group_ids for k in manifest['groups'][g]['members']}
    grouped={g:set() for g in group_ids}
    member_group={k:g for g in group_ids for k in manifest['groups'][g]['members']}
    found=set()
    with tarfile.open(PACKET/'sat-certified-tree.tar.xz','r:xz') as tar:
        for member in tar:
            name=Path(member.name).name
            if not member.isfile() or not name.endswith('-core.cnf') or '/sat/split-tree/' not in member.name:continue
            k=name.removesuffix('-core.cnf')
            if k not in members:continue
            raw=tar.extractfile(member).read()
            if k in found or hashlib.sha256(raw).hexdigest()!=cases[k]['original_cnf_sha256']:raise ValueError(k)
            found.add(k);grouped[member_group[k]].update(index[r] for r in raw.decode().splitlines()[1:] if r in index)
    if found!=members:raise ValueError('Missing input cores')
    for g,ids in grouped.items():
        encoded=(' '.join(map(str,sorted(ids)))+'\n').encode()
        if hashlib.sha256(encoded).hexdigest()!=manifest['groups'][g]['zero_based_nonunit_ids_sha256']:raise ValueError(f'group {g}')
    with tarfile.open(RESEARCH/'clustered/trees.tar.xz','r:xz') as tar:
        for k in wanted:
            c=cases[k];folder=work/'inputs'/k;folder.mkdir(parents=True,exist_ok=True)
            rows=[base[i] for i in sorted(grouped[c['group']])]+roots[c['canonical_case']][-6:]+[f'{x} 0' for x in c['prefix_units']]
            cnf=folder/'core.cnf';cnf.write_text(f'p cnf 1040 {len(rows)}\n'+'\n'.join(rows)+'\n')
            tree=folder/'stage6.tree';tree.write_bytes(tar.extractfile(k+'.tree').read())
            if digest(cnf)!=c['shared_core_sha256'] or digest(tree)!=c['tree_sha256']:raise ValueError(k)


def dependencies(lean,work):
    build=work/'modules';build.mkdir(parents=True,exist_ok=True)
    records={}
    for name,path in MODULES:
        shutil.copyfile(RESEARCH/path,build/(name+'.lean'))
        rec=compile_lean(lean,build,name,build);ensure_clean(rec)
        records[name]={'source_sha256':rec['source_sha256'],'olean_sha256':rec['olean_sha256'],
                       'receipt_sha256':digest(build/(name+'.json'))}
    make_inputs(work)
    meta={'revision':revision(),'lean_version':version(lean),'pins_sha256':digest(PINS),'modules':records,'nodes':selected()}
    dump(work/'base.json',meta)


def proved(stdout,node,numeric=True):
    results={}
    for name,axes in re.findall(r"'(W40Scheduled_"+node+r"\.(?:checked|outcome))' depends on axioms: \[([^\]]*)\]",stdout):
        parsed={x.strip() for x in axes.split(',') if x.strip()}
        if not parsed<=ALLOWED or name in results:raise ValueError(name+' '+axes)
        results[name]=sorted(parsed)
    expected={f'W40Scheduled_{node}.outcome'}
    if numeric:expected.add(f'W40Scheduled_{node}.checked')
    if set(results)!=expected:raise ValueError(stdout)
    return results


def case(lean,work,node,dest,max_rows):
    from split_compact import partition
    meta=json.loads((work/'base.json').read_bytes())
    if node not in selected() or meta['nodes']!=selected() or meta['revision']!=revision() or meta['lean_version']!=version(lean) or meta['pins_sha256']!=digest(PINS):
        raise ValueError('Mismatched base provenance')
    build=work/'modules'
    if set(meta['modules'])!={name for name,_ in MODULES}:raise ValueError('Missing base module')
    for name,f in MODULES:
        rec=meta['modules'][name]
        if digest(build/(name+'.olean'))!=rec['olean_sha256'] or digest(RESEARCH/f)!=rec['source_sha256'] or digest(build/(name+'.json'))!=rec['receipt_sha256']:
            raise ValueError(name)
    dest.mkdir(parents=True,exist_ok=True)
    parent=next(c for c in json.loads((RESEARCH/'clustered/manifest.json').read_bytes())['cases'] if c['node']==node)
    base_hash=digest(work/'base.json'); pins_hash=digest(PINS)

    def leaf(name,folder,metadata):
        schedule=(metadata.parent if metadata else dest)/'schedule.json'
        arg=['--subcase',metadata] if metadata else []
        subprocess.run([sys.executable,RESEARCH/'clustered/page_schedule.py',name,folder,schedule,'--trim',*arg],check=True)
        module='W40Compact'+name
        subprocess.run([sys.executable,RESEARCH/'clustered/scheduled_case.py',schedule,dest/(module+'.lean'),'--fast',*arg],check=True)
        r=compile_lean(lean,dest,module,build)
        r.update(node=name,revision=revision(),lean_version=meta['lean_version'],base_sha256=base_hash,pins_sha256=pins_hash,
                 schedule_sha256=digest(schedule),core_sha256=digest(folder/'core.cnf'),tree_sha256=digest(folder/'stage6.tree'))
        receipt=(metadata.parent if metadata else dest)/'receipt.json';dump(receipt,r)
        if r['exit_code'] in [-9,137] or (r['exit_code'] and re.search(r'deep recursion|out of memory|maximum recursion depth',r['stdout']+r['stderr'],re.I)):
            raise MemoryError(name)
        ensure_clean(r);r['axioms']=proved(r['stdout'],name);dump(receipt,r)
        return {'node':name,'receipt_sha256':digest(receipt),'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256']}

    # Every open branch is covered by a Boolean elimination in the final Lean term.
    if parent['stage_decisions'][-1]+1<=max_rows:
        try:leaf(node,work/'inputs'/node,None)
        except MemoryError:
            if not parent['stage_decisions'][-1]:raise
            max_rows=max(1,min(max_rows//2,parent['stage_decisions'][-1]))
        else:
            print(node,'direct compact proof passed',flush=True)
            return
    source,parts=partition(parent,work/'inputs'/node,dest,max_rows,leaf)
    module='W40Compact'+node
    (dest/(module+'.lean')).write_text(source)
    schedule=dest/'schedule.json'
    dump(schedule,{'parent':node,'pieces':parts,'max_rows':max_rows})
    r=compile_lean(lean,dest,module,build)
    r.update(node=node,revision=revision(),lean_version=meta['lean_version'],base_sha256=base_hash,pins_sha256=pins_hash,
             core_sha256=parent['shared_core_sha256'],tree_sha256=parent['tree_sha256'],components=parts,schedule_sha256=digest(schedule))
    dump(dest/'receipt.json',r);ensure_clean(r)
    r['axioms']=proved(r['stdout'],node,numeric=False);dump(dest/'receipt.json',r)
    print(node,len(parts),'checked boards and Boolean assembly passed',flush=True)


def collect(work,dest):
    meta=json.loads((work/'base.json').read_bytes())
    out={}
    for node in selected():
        folder=dest/('w40-compact-'+node);receipt=json.loads((folder/'receipt.json').read_bytes())
        ensure_clean(receipt)
        if (receipt['axioms']!=proved(receipt['stdout'],node,numeric=not bool(receipt.get('components'))) or receipt['node']!=node or receipt['module']!='W40Compact'+node or receipt['revision']!=revision()
            or receipt['lean_version']!=meta['lean_version'] or receipt['base_sha256']!=digest(work/'base.json')
            or receipt['pins_sha256']!=digest(PINS) or receipt['source_sha256']!=digest(folder/(receipt['module']+'.lean'))
            or receipt['schedule_sha256']!=digest(folder/'schedule.json')):raise ValueError(node)
        for part in receipt.get('components',[]):
            name=part['node']
            if not re.fullmatch(node+r'cr[10]*',name):raise ValueError(name)
            path=folder/'parts'/name/'receipt.json';child=json.loads(path.read_bytes())
            ensure_clean(child)
            if (digest(path)!=part['receipt_sha256'] or child['node']!=name or child['module']!='W40Compact'+name or child['axioms']!=proved(child['stdout'],name)
                or child['source_sha256']!=digest(folder/(child['module']+'.lean')) or child['source_sha256']!=part['source_sha256']
                or child['olean_sha256']!=part['olean_sha256'] or child['schedule_sha256']!=digest(path.parent/'schedule.json')
                or child['revision']!=receipt['revision'] or child['base_sha256']!=receipt['base_sha256']):raise ValueError(name)
        out[node]={'receipt_sha256':digest(folder/'receipt.json'),'seconds':receipt['elapsed_seconds'],'module':receipt['module'],
                   'source_sha256':receipt['source_sha256'],'olean_sha256':receipt['olean_sha256']}
    dump(dest/'verified-cases.json',{'revision':revision(),'scope':'95 grouped geometric outcomes for the 61-unit-pair cover',
                                     'base_sha256':digest(work/'base.json'),'lean_version':meta['lean_version'],'cases':out})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['base','matrix','case','collect'])
    parser.add_argument('--lean',type=Path)
    parser.add_argument('--work',type=Path,default=Path('stage'))
    parser.add_argument('--node');parser.add_argument('--out',type=Path,default=Path('results'))
    parser.add_argument('--max-rows',type=int,default=32)
    args=parser.parse_args();verify_pins()
    if args.max_rows<1:raise ValueError('Expected a positive row limit')
    if args.mode=='matrix':
        print('nodes='+json.dumps(selected(),separators=(',',':')));return
    if args.mode=='collect':collect(args.work.resolve(),args.out.resolve());return
    lean=args.lean.resolve();version(lean)
    if args.mode=='base':dependencies(lean,args.work.resolve())
    else:case(lean,args.work.resolve(),args.node,args.out.resolve(),args.max_rows)


if __name__=='__main__':
    main()
