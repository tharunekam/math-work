"""Stage and check the frozen W113 Lean source proof using a shared imported environment."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time

WS=Path(os.environ.get('GITHUB_WORKSPACE',os.getcwd())).resolve()
FORMAL=WS/'formal'
SH=WS/'support'
RECEIPTS=WS/'receipts'
STAGE=WS/'proofs'
ORIGIN='cf897bde0934deb069a1b2205766a03c07f71a5c'
FORMAL_PIN='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
ROOT='OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1'
LANES=8
REGIONS={
    'W113Vega13.C00Subtree2':(
        'H1Cell00SevenVertices','W113Vega13.OriginalSevenVertexHalf.sparse_of_seven_le',
        '''∀ (w : W113Vega13.Vertex → ℝ), W113Vega13.Admissible w →
          W113Vega13.InStrongCell (W113Vega13.OuterForms.bits 0) w →
          w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
            w (.inr 3) + w (.inr 5) + w (.inr 6) ≤ 1 / 2 → W113Vega13.SparseHalf w'''),
    'W113Vega13.C00Subtree4':(
        'H1Cell00FourthRegion','W113Vega13.OriginalFourthCone.sparse_of_fourth_region',
        '''∀ (w : W113Vega13.Vertex → ℝ), W113Vega13.Admissible w →
          W113Vega13.InStrongCell (W113Vega13.OuterForms.bits 0) w →
          1 / 2 ≤ w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
            w (.inr 3) + w (.inr 5) + w (.inr 6) →
          w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
            w (.inr 3) + w (.inr 5) + w (.inr 7) ≤ 1 / 2 → W113Vega13.SparseHalf w'''),
}

def proof_revision():
    return os.environ.get('W113_EVIDENCE_SHA') or os.environ['GITHUB_SHA']

def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        while block:=f.read(1024*1024):h.update(block)
    return h.hexdigest()
def write(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def read(p):return json.loads(p.read_bytes())
def run(cmd,cwd=None,env=None):
    return subprocess.check_output(cmd,cwd=cwd,env=env,text=True).strip()
def leanenv():
    d=read(SH/'runtime.json')
    env=os.environ.copy()
    for k,t in d['vars'].items():
        env[k]=t.replace('@WORK@',str(WS)).replace('@TEMP@',os.environ['RUNNER_TEMP'])
    return env
def context_partitioner():
    path=Path(__file__).with_name('split_context.py')
    spec=importlib.util.spec_from_file_location('w113_verified_context_partition',path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
def prepare_context(manifest):
    name=manifest['context']
    source_is_c00=manifest['namespace']=='W113Vega13.C00' and name=='H1C00Contexts'
    explicit=source_is_c00 and os.environ.get('W113_SPLIT_C00')=='1'
    if not explicit:
        try:
            compile_one(name)
            return []
        except ValueError:
            failed=read(RECEIPTS/(name+'.json'))
            if not source_is_c00 or failed['exit'] not in (-9,137):
                raise
            shutil.copyfile(RECEIPTS/(name+'.json'),RECEIPTS/'unsplit-context-attempt.json')
            shutil.copyfile(RECEIPTS/(name+'.log'),RECEIPTS/'unsplit-context-attempt.log')
    splitter=context_partitioner()
    report=splitter.materialize(STAGE,FORMAL)
    names=[part['module'] for part in report['parts']]
    for part in names:
        compile_one(part)
    compile_one(name)
    return names
def setup():
    bridge=WS/'evidence'/'research/math-fleet/workers/w113/bridge'
    request=read(bridge/'kernel/request.json')
    archive=bridge/request['archive'];assert archive.parent==bridge and digest(archive)==request['archive_sha256']
    STAGE.mkdir(exist_ok=True)
    with tarfile.open(archive) as t:
        assert all(m.isfile() and re.fullmatch(r'(?:\w+\.lean|manifest\.json)',m.name) for m in t.getmembers())
        t.extractall(STAGE,filter='data')
    manifest=read(STAGE/'manifest.json')
    assert manifest['original_sha256']==request['source_sha256'] and manifest['namespace']==request['namespace']
    assert manifest['leaves']==request['leaves'] and len(manifest['modules'])==manifest['leaf_modules']
    assert set(x.name for x in STAGE.glob('*.lean'))==set(manifest['file_sha256'])
    for f,sha in manifest['file_sha256'].items():assert digest(STAGE/f)==sha
    validation=run([sys.executable,'-I',str(bridge/'verify_emitted.py'),str(STAGE)])
    typed=json.loads(validation);cell=request['namespace'].rsplit('.',1)[1];counts=typed['checked'][cell]
    assert counts['leaves']==request['leaves'] and counts['policies']==request['policies']
    assert typed['lean_sha256']==request['source_sha256']
    SH.mkdir(exist_ok=True);write(SH/'arithmetic.json',typed);write(SH/'request.json',request)
    assert run(['git','rev-parse','HEAD'],WS/'checker')==ORIGIN
    assert run(['git','rev-parse','HEAD'],FORMAL)==FORMAL_PIN
    assert run(['git','rev-parse','HEAD'],FORMAL/'.lake/packages/mathlib')==MATHLIB
    (FORMAL/'OMAReductions').mkdir(exist_ok=True)
    with (FORMAL/'lakefile.toml').open('a') as f:f.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    for file in (WS/'checker/reductions').glob('*.lean'):
        shutil.copyfile(file,FORMAL/'OMAReductions'/('R_'+file.stem.replace('.','_')+'.lean'))
    subprocess.run(['lake','build',ROOT],cwd=FORMAL,check=True)
    vars={}
    for key in ('LEAN_PATH','LD_LIBRARY_PATH'):
        text=run(['lake','env','sh','-c',f'printf %s "${key}"'],FORMAL)
        if key=='LEAN_PATH':
            lib=FORMAL/'.lake/build/lib/lean'
            path=[str(lib),*(d for d in text.split(':') if d and d not in (str(lib),str(FORMAL))),str(FORMAL)]
            parent=Path(*ROOT.split('.')).with_suffix('.olean')
            assert (lib/parent).is_file(), f'missing built parent: {lib/parent}'
            first=next(Path(d) for d in path if (Path(d)/parent.parts[0]).is_dir())
            assert (first/parent).is_file(), f'earlier source shadows compiled parent at {first}'
            text=':'.join(path)
        vars[key]=text.replace(str(WS),'@WORK@').replace(os.environ['RUNNER_TEMP'],'@TEMP@')
    write(SH/'runtime.json',{'vars':vars,'formal':FORMAL_PIN,'mathlib':MATHLIB,'upstream':ORIGIN,
        'lean':run(['lean','--version']),'github_sha':proof_revision(),'archive':digest(archive)})
    (FORMAL/'H1Bridge.lean').write_bytes(lzma.decompress(base64.b64decode((bridge/'H1Bridge.lean.xz.b64').read_bytes())))
    assert digest(FORMAL/'H1Bridge.lean')==request['bridge_sha256']
    for p in STAGE.glob('*.lean'):shutil.copyfile(p,FORMAL/p.name)
    compile_one('H1Bridge');parts=prepare_context(manifest)
    probe=max(manifest['modules'],key=lambda n:manifest['modules'][n]['bytes'])
    compile_one(probe,trace=True);write(SH/'probe.json',{'name':probe})
    if request['namespace'] in REGIONS:
        wrapper=bridge/(REGIONS[request['namespace']][0]+'.lean')
        assert digest(wrapper)==request['wrapper_sha256']
        shutil.copyfile(wrapper,FORMAL/wrapper.name)
        imports=(FORMAL/'H1KernelWrapperImports.lean')
        imports.write_text('import Mathlib.Algebra.BigOperators.Fin\n')
        (SH/'trace.txt').rename(SH/'proof-trace.txt')
        compile_one('H1KernelWrapperImports',trace=True)
        with (SH/'trace.txt').open('ab') as dst, (SH/'proof-trace.txt').open('rb') as src:
            shutil.copyfileobj(src,dst)
        (SH/'proof-trace.txt').unlink()
    paths=set()
    for line in (SH/'trace.txt').open(errors='replace'):
        match=re.search(r' = [0-9]+<(/[^<>]+)>\s*$',line)
        if not match:continue
        p=Path(match[1])
        if not p.is_relative_to(FORMAL) or not p.is_file():continue
        paths.add(p)
        if '.olean' in p.name:
            stem=p.name.split('.olean',1)[0]
            for sibling in p.parent.glob(stem+'.*'):
                if sibling.is_file() and ('.olean' in sibling.name or sibling.suffix in ('.ir','.so')):paths.add(sibling)
    assert len(paths)>150 and (FORMAL/'H1Bridge.olean') in paths and (FORMAL/(manifest['context']+'.olean')) in paths
    (SH/'trace.txt').unlink()
    for name in ('H1Bridge',manifest['context'],probe,*parts):
        paths.update(outputs(name))
    paths.update(FORMAL.glob('H1*.lean'));paths.update(SH.glob('*.json'));paths.update(STAGE.glob('manifest.json'))
    paths.add(RECEIPTS/(probe+'.json'))
    paths.add(RECEIPTS/'H1Bridge.json');paths.add(RECEIPTS/(manifest['context']+'.json'))
    if parts:
        paths.update(RECEIPTS/(part+'.json') for part in parts)
        paths.update({FORMAL/'context-split.json',STAGE/(manifest['context']+'.lean')})
    listing=WS/'shared-paths.txt'
    listing.write_text('\n'.join(sorted(str(p.relative_to(WS)) for p in paths))+'\n')
    subprocess.run(['tar','-I','zstd -T2 -3','-cf','kernel-shared.tar.zst','-T',str(listing)],cwd=WS,check=True)
    print('common dependencies',len(paths),'compressed bytes',(WS/'kernel-shared.tar.zst').stat().st_size,flush=True)
def outputs(name):
    return [p for p in FORMAL.glob(name+'.*') if p.is_file() and (p.name.startswith(name+'.olean') or p.suffix in ('.ir','.ilean'))]
def compile_one(name,trace=False):
    assert re.fullmatch(r'H1\w+',name)
    RECEIPTS.mkdir(exist_ok=True)
    cmd=['lean','-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean']
    if trace:cmd=['strace','-f','-yy','-e','trace=openat,openat2','-s','4096','-o',str(SH/'trace.txt'),*cmd]
    t=time.monotonic();log=RECEIPTS/(name+'.log')
    with log.open('w') as output:
        p=subprocess.run(cmd,cwd=FORMAL,env=leanenv(),stdout=output,stderr=subprocess.STDOUT)
    record={'module':name,'source_sha256':digest(FORMAL/(name+'.lean')),'exit':p.returncode,
            'seconds':round(time.monotonic()-t,2),'outputs':{f.name:digest(f) for f in outputs(name)}}
    write(RECEIPTS/(name+'.json'),record)
    if p.returncode or name+'.olean' not in record['outputs']:
        raise ValueError(f'{name} failed: '+log.read_text()[-3500:])
    print(name,record['seconds'],'seconds',flush=True)
    return record
def division(manifest, lane_count=LANES):
    assert type(lane_count) is int and 1<=lane_count<=256
    loads=[0]*lane_count;groups=[[] for _ in loads]
    for name,info in sorted(manifest['modules'].items(),key=lambda a:(-a[1]['bytes'],a[0])):
        k=min(range(lane_count),key=loads.__getitem__);groups[k].append(name);loads[k]+=info['bytes']
    return groups
def leaf(lane):
    man=read(STAGE/'manifest.json');probe=read(SH/'probe.json')['name'];names=division(man,read(SH/'request.json').get('lane_count',LANES))[lane]
    def comp(n):
        assert digest(FORMAL/(n+'.lean'))==man['file_sha256'][n+'.lean']
        if n==probe:
            r=read(RECEIPTS/(n+'.json'));assert r['exit']==0 and digest(FORMAL/(n+'.olean'))==r['outputs'][n+'.olean'];return
        compile_one(n)
    with ThreadPoolExecutor(max_workers=2) as pool:list(pool.map(comp,names))
    nameset=[]
    for n in names:
        nameset.extend(p.relative_to(WS) for p in outputs(n));nameset.append((RECEIPTS/(n+'.json')).relative_to(WS))
    write(RECEIPTS/f'lane{lane}.json',{'github_sha':proof_revision(),'lane':lane,'modules':names})
    nameset.append((RECEIPTS/f'lane{lane}.json').relative_to(WS))
    subprocess.run(['tar','-I','zstd -T2 -3','-cf',f'kernel-lane-{lane}.tar.zst',*map(str,nameset)],cwd=WS,check=True)
def export_region(man,req,verdict):
    names=['H1Bridge',man['context'],*sorted(man['modules']),man['entry']]
    wrapper=REGIONS.get(man['namespace'],(None,))[0]
    if wrapper:names.append(wrapper)
    derived={}
    split=None
    if (FORMAL/'context-split.json').is_file():
        assert man['namespace']=='W113Vega13.C00' and man['context']=='H1C00Contexts'
        split=context_partitioner().materialize(STAGE,FORMAL,check_only=True)
        assert split['certificate_sha256']==man['original_sha256']
        derived={r['module']:r['source_sha256'] for r in split['parts']}
        names.extend(derived)
        derived[man['context']]=split['terminal_sha256']
    files={}
    for name in names:
        receipt=read(RECEIPTS/(name+'.json'))
        expected=derived.get(name) or man['file_sha256'].get(name+'.lean')
        if name=='H1Bridge':expected=req['bridge_sha256']
        if name==wrapper:expected=req['wrapper_sha256']
        assert expected and receipt['exit']==0 and receipt['source_sha256']==expected
        assert name+'.olean' in receipt['outputs']
        for file,sha in receipt['outputs'].items():
            assert file not in files and Path(file).name==file
            assert digest(FORMAL/file)==sha
            files[file]=sha
    ident=man['namespace'].rsplit('.',1)[1]
    assert re.fullmatch(r'C[0-9]{2}(?:Subtree[0-9]+)?',ident)
    archive=RECEIPTS/('W113Vega13-'+ident+'-olean.tar.zst')
    subprocess.run(['tar','--sort=name','--mtime=@0','--owner=0','--group=0',
                    '-I','zstd -T2 -4','-cf',str(archive),'-C',str(FORMAL),*sorted(files)],check=True)
    entry={'namespace':man['namespace'],'theorem':verdict['target'],'lean':verdict['runtime']['lean'],
           'formal':FORMAL_PIN,'mathlib':MATHLIB,'upstream':ORIGIN,'github_sha':verdict['runtime']['github_sha'],
           'source_archive_sha256':req['archive_sha256'],'source_sha256':man['original_sha256'],
           'module_sources':{name:read(RECEIPTS/(name+'.json'))['source_sha256'] for name in names},
           'file_sha256':files,'archive':archive.name,'sha256':digest(archive),'bytes':archive.stat().st_size}
    if split:
        entry['context_partition']=split
        entry['registered_context_sha256']=man['file_sha256'][man['context']+'.lean']
    write(RECEIPTS/('W113Vega13-'+ident+'-olean.json'),entry)
    return {'name':archive.name,'sha256':entry['sha256'],'bytes':entry['bytes'],'modules':len(names)}

def join():
    man=read(STAGE/'manifest.json');req=read(SH/'request.json');allnames=[]
    for lane,names in enumerate(division(man,req.get('lane_count',LANES))):
        p=read(RECEIPTS/f'lane{lane}.json');assert p['modules']==names and p['github_sha']==proof_revision();allnames+=names
    assert len(set(allnames))==len(allnames)==man['leaf_modules'] and set(allnames)==set(man['modules'])
    for n in allnames:
        r=read(RECEIPTS/(n+'.json'));assert r['exit']==0 and r['source_sha256']==man['file_sha256'][n+'.lean']
        assert r['outputs'] and all(digest(FORMAL/f)==sha for f,sha in r['outputs'].items())
    e=man['entry'];compile_one(e)
    if man['namespace'] in REGIONS:
        module,target,target_type=REGIONS[man['namespace']]
        assert digest(FORMAL/(module+'.lean'))==req['wrapper_sha256']
        compile_one(module)
    else:
        code=int(man['namespace'].rsplit('.C',1)[1])
        module,target,target_type=e,man['namespace']+'.solved',f'W113Vega13.ChildRouter.SolvesCell {code}'
    smoke=FORMAL/'H1KernelTarget.lean'
    smoke.write_text(f'import {module}\nexample : {target_type} := {target}\n#print axioms {target}\n')
    compile_one('H1KernelTarget');log=(RECEIPTS/'H1KernelTarget.log').read_text()
    match=re.search(re.escape(target)+r"""'? depends on axioms:\s*\[([^\]]*)\]""",log,re.S)
    if match:
        ax=sorted(x.strip() for x in match[1].split(',') if x.strip());assert set(ax)<={'propext','Classical.choice','Quot.sound'}
    else:assert target in log and 'does not depend on any axioms' in log;ax=[]
    result={'target':target,'type':target_type,'axioms':ax,'verified':True,'runtime':read(SH/'runtime.json'),
            'archive':req['archive_sha256'],'source':man['original_sha256'],'leaves':man['leaves'],'policies':req['policies'],
            'independent_modules':man['leaf_modules'],'module_seconds':sum(read(RECEIPTS/(n+'.json'))['seconds'] for n in allnames)}
    if man['namespace'] in REGIONS:
        result['wrapper_sha256']=req['wrapper_sha256']
        result['wire_target']=man['namespace']+'.solve0'
    result['kernel_lanes']=req.get('lane_count',LANES)
    if (SH/'capacity.json').is_file():result['capacity']=read(SH/'capacity.json')
    result['regional_olean_export']=export_region(man,req,result)
    write(RECEIPTS/'verdict.json',result);print(json.dumps(result),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('phase',choices=('prepare','leaf','join'));ap.add_argument('--lane',type=int);a=ap.parse_args()
    if a.phase=='prepare':setup()
    elif a.phase=='leaf':leaf(a.lane)
    else:join()
