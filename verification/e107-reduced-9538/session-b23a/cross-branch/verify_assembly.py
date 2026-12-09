#!/usr/bin/env python3
"""Check an unbundled E107 assembly on an isolated canonical Formal Conjectures checkout."""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

LEAF = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2'
MODULE = 'OMAReductions.R_' + LEAF.rsplit('.', 1)[0].replace('.', '_')
TARGET = 'OMA.' + MODULE.split('.')[1] + '.H2'
REGIONS = {f'RegionH{a}R{2 if a == 2 else 1}H{b}' for a in range(1,5) for b in range(1,5)}
FROZEN_BLOB = 'c9d12311698561220a7a5b603fd4a07b77350d93'
FROZEN_SHA = 'aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222'
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
PARENT_BLOBS = [
    '450ebf77119b3a46635cdb3ba0c66bdd64a19157', 'b629ceeeb32fd83794cc09c9fc7c662c962f6c58',
    '16c2bcc3ecd538d426874ee92389e00bd2869336', '4aa9ea5ac3a1d47b12cfa777b1766ebb03b7bda7',
    '82e0879556188408715b1695157e49249c5f7f10', 'd059dd3b395b1106ce8620566f0614a5247c4f27',
]


def require(test, detail):
    if not test:
        raise RuntimeError(detail)


def write_json(p, obj):
    p.write_text(json.dumps(obj, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(['git','-C',str(repo),*args])


def bind_sources(package, original, work):
    raw = original.read_bytes()
    require(sha(raw) == FROZEN_SHA and blob(raw) == FROZEN_BLOB, 'incorrect original H2 source')
    end = b'end OMA.E107ReachBridge\n'
    require(raw.count(end) == 1, 'ambiguous end of original extension')
    bridge = raw[:raw.index(end)+len(end)]
    modules = {p.stem:p for p in package.glob('*.lean')}
    require(REGIONS == {n for n in modules if n.startswith('Region')}, 'expected the 16 distinct region modules')
    require({'MixedQuartetTransfer','Aggregate'} <= modules.keys(), 'missing transfer or aggregate module')
    # Only load modules reachable from Aggregate; a diagnostic Lean file may coexist in the packet.
    sources = {}
    dependencies = {}
    def visit(name):
        if name in sources:
            return
        require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',name), f'invalid module name {name}')
        raw = bridge if name == 'MixedGeometry' else modules[name].read_bytes()
        sources[name] = raw
        im = re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$',raw.decode())
        deps = set()
        for other in im:
            if other in modules or other == 'MixedGeometry':
                deps.add(other)
            else:
                require(other == MODULE or other.split('.')[0] in {'Mathlib','Std','Init','FormalConjectures'},
                        f'{name} imports unexpected dependency {other}')
        dependencies[name] = deps
        for other in sorted(deps):
            visit(other)
    visit('Aggregate')
    require(REGIONS | {'MixedGeometry','MixedQuartetTransfer'} <= sources.keys(), 'aggregate omits a required module')
    for name, data in sources.items():
        (work/f'{name}.lean').write_bytes(data)
    return sources, dependencies


def checked(label, args, cwd, evidence, env=None, timeout=None):
    args = list(map(str,args))
    start=time.monotonic()
    print(f'Checking {label}',flush=True)
    info={'command':args,'cwd':str(cwd),'start_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())}
    log=evidence/f'{label}.log'
    try:
        with log.open('wb') as output:
            proc=subprocess.run(args,cwd=cwd,stdout=output,stderr=subprocess.STDOUT,env=env,timeout=timeout)
        info['exit']=proc.returncode
    except subprocess.TimeoutExpired:
        info['exit']=124
        info['timed_out']=True
    finally:
        info['seconds']=round(time.monotonic()-start,3)
        if log.exists():
            info['log_sha256']=sha(log.read_bytes())
        write_json(evidence/f'{label}.json',info)
    require(info['exit']==0,f'{label} failed, see {log}')
    return log


def prepare(a):
    upstream, formal, ev = a.upstream, a.formal, a.evidence
    up=git(upstream,'rev-parse','HEAD').decode().strip()
    require(git(formal,'rev-parse','HEAD').decode().strip()==json.loads((upstream/'data/catalog.json').read_bytes())['meta']['upstreamCommit'],
            'Formal Conjectures HEAD differs from the checked upstream catalogue')
    manifest=(formal/'lake-manifest.json').read_bytes()
    packages={}
    for pkg in json.loads(manifest)['packages']:
        got=git(formal/'.lake/packages'/pkg['name'],'rev-parse','HEAD').decode().strip()
        require(got==pkg['rev'],f'wrong revision for {pkg["name"]}')
        packages[pkg['name']]=got
    reported=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
    require('4.33.1' in reported and LEAN_COMMIT in reported,'wrong Lean build')
    for name in ['tools/oma_stage.lean','tools/proof_checkout.py','tools/check.sh','data/catalog.json']:
        data=(upstream/name).read_bytes()
        require(blob(data)==git(upstream,'rev-parse','HEAD:'+name).decode().strip(),name+' differs from canonical HEAD')
    rawlist=checked('parent-list',[sys.executable,'-I',upstream/'tools/proof_checkout.py','--prerequisites',f'proofs/{LEAF}.lean'],upstream,ev)
    parents=sorted((x for x in rawlist.read_text().splitlines() if x.startswith('reductions/')),key=len)
    require(len(parents)==6,'unexpected canonical reduction chain')
    bound={}
    for path,expected in zip(parents,PARENT_BLOBS):
        original=git(upstream,'show','HEAD:'+path)
        require(blob(original)==expected and original==(upstream/path).read_bytes(),'registered ancestor changed: '+path)
        bound[path]={'blob':expected,'sha256':sha(original)}
    write_json(ev/'environment.json',{'canonical_main':up,'formal_commit':git(formal,'rev-parse','HEAD').decode().strip(),
        'lean_version':reported,'lake_manifest_sha256':sha(manifest),'packages':packages,'canonical_parents':bound,
        'tool_hashes':{s:sha((upstream/s).read_bytes()) for s in ['tools/check.sh','tools/oma_stage.lean','tools/proof_checkout.py']}})
    lakefile=formal/'lakefile.toml'
    pristine=git(formal,'show','HEAD:lakefile.toml').decode()
    configured=pristine
    for lib in ['OMAReductions','OMAStatements']:
        (formal/lib).mkdir(exist_ok=True)
        configured+=f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
    require(lakefile.read_text() in [pristine,configured],'use a dedicated unmodified Formal Conjectures checkout')
    lakefile.write_text(configured)
    checked('stage',['lean','--run',upstream/'tools/oma_stage.lean',upstream,MODULE,'--git'],formal,ev,timeout=180)
    for f in parents:
        mod='R_'+re.sub(r'[^A-Za-z0-9]','_',Path(f).stem)+'.lean'
        require((formal/'OMAReductions'/mod).read_bytes()==(upstream/f).read_bytes(),'wrong staged bytes: '+f)
    checked('build-parents',['lake','build',MODULE],formal,ev,timeout=3600)
    lakepath=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip()
    paths=[str((formal/p).resolve()) for p in lakepath.split(os.pathsep) if p]
    # Only the canonical Lake dependencies and outputs from this fresh assembly are in scope.
    return dict(os.environ,LEAN_PATH=os.pathsep.join([str(a.work),*paths]),LEAN_NUM_THREADS='1')


def build_modules(a, modules, deps, env):
    def build(name):
        src=a.work/f'{name}.lean'
        out=a.work/f'{name}.olean'
        log=checked(name+'.elaborate',['lean','--json','-o',out,src.name],a.work,a.evidence,env)
        for line in log.read_text().splitlines():
            if not line.strip():continue
            message=json.loads(line)
            require(not (message.get('severity')=='warning' and "uses 'sorry'" in str(message.get('data',''))),
                    f'{name} contains an admitted declaration')
        require(out.is_file(),f'{name} did not produce an object')
        checked(name+'.replay',['leanchecker',name],a.work,a.evidence,env)
        write_json(a.evidence/f'{name}.identity.json',{'source_sha256':sha(src.read_bytes()),'olean_sha256':sha(out.read_bytes()),'module':name})
    pending=set(modules);complete=set();live={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        while pending or live:
            for n in sorted(pending.copy()):
                if len(live)==a.workers:break
                if deps[n]<=complete:
                    live[pool.submit(build,n)]=n
                    pending.remove(n)
            require(live,'cyclic assembly module imports')
            done,_=concurrent.futures.wait(live,return_when=concurrent.futures.FIRST_COMPLETED)
            for f in done:
                f.result();complete.add(live.pop(f))


def run(a):
    a.evidence.mkdir(parents=True,exist_ok=True)
    a.work.mkdir(parents=True,exist_ok=False)
    sources,deps=bind_sources(a.package,a.original,a.work)
    write_json(a.evidence/'assembly.json',{'frozen_git_blob':FROZEN_BLOB,'frozen_sha256':FROZEN_SHA,
        'modules':{n:{'bytes':len(v),'git_blob':blob(v),'sha256':sha(v),'dependencies':sorted(deps[n])} for n,v in sources.items()}})
    # Copy exact input bytes, excluding object files, into the result for independent reproduction.
    shutil.make_archive(str(a.evidence/'assembly-sources'),'zip',a.work)
    env=prepare(a)
    build_modules(a,sources,deps,env)
    audit=a.work/'IndependentAudit.lean'
    audit.write_text(f'import {MODULE}\nimport Aggregate\n\nexample : _root_.{TARGET} := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n')
    shutil.copyfile(audit,a.evidence/audit.name)
    log=checked('independent-audit',['lean','--json',audit.name],a.work,a.evidence,env)
    messages=[json.loads(line) for line in log.read_text().splitlines() if line.strip()]
    require(not any(m.get('severity')=='error' for m in messages),'Lean audit reported an error')
    infos=[m.get('data','') for m in messages if m.get('severity')=='information'
           and Path(m.get('fileName','')).name==audit.name and m.get('pos',{}).get('line')==5
           and m.get('pos',{}).get('column')==0 and not m.get('caption')]
    pattern=r"'?OMA\.solution'?(?: does not depend on any axioms| depends on axioms: \[([^\]]*)\])"
    reports=[re.fullmatch(pattern,x.strip()) for x in infos if isinstance(x,str)]
    reports=[r for r in reports if r];require(len(reports)==1,'missing or ambiguous independent axiom report')
    axioms=set((reports[0][1] or '').split(', '))-{''}
    require(axioms<=ALLOWED,'unexpected axioms: '+str(sorted(axioms-ALLOWED)))
    return {'result':'verified_modular_assembly','declaration':'OMA.solution','target':TARGET,
            'axioms':sorted(axioms),'replayed_modules':len(sources),'upstream_stock_verdict':None}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['package','original','upstream','formal','work','evidence']:
        p.add_argument('--'+key,required=True,type=lambda x:Path(x).resolve())
    p.add_argument('--workers',default=2,type=int,choices=[1,2,3,4])
    a=p.parse_args()
    try: verdict=run(a)
    except Exception as exc:
        a.evidence.mkdir(parents=True,exist_ok=True)
        write_json(a.evidence/'verdict.json',{'result':'incomplete','failure':str(exc)})
        raise
    write_json(a.evidence/'verdict.json',verdict)
