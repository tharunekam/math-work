#!/usr/bin/env python3
"""Fresh strict Init-only finite-value gate; never execute an H3 search/frontier."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLCHAIN = ROOT/'toolchain/lean-4.33.1-linux'
OUT = HERE/'identity-verification'
PROJECT = OUT/'project'
MODULES = ['PackedPathB3e8','Row841PackedPathConstantsB3e8','Row841PathIdentitiesB3e8']


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def bind(path):
    data = Path(path).read_bytes()
    return {'path':str(path),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def main():
    require(not OUT.exists(), 'fresh finite-identity verification directory')
    PROJECT.mkdir(parents=True)
    lean, kernel = TOOLCHAIN/'bin/lean',TOOLCHAIN/'bin/leanchecker'
    require(bind(lean)['sha256']=='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550', 'pinned Lean binary')
    require(bind(kernel)['sha256']=='84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0', 'pinned kernel checker')
    sources = []
    for module in MODULES:
        source = HERE/(module+'.lean')
        text = source.read_bytes().decode()
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|partial)\b',text), 'no skipped or unsafe declarations')
        require('native_decide' not in text and 'WitegForest.searchMode' not in text and 'checkCachedFrontierSegment' not in text, 'finite path identities only')
        shutil.copyfile(source,PROJECT/source.name)
        sources.append(bind(PROJECT/source.name))
    env = os.environ.copy()
    env['PATH'] = str(TOOLCHAIN/'bin')+os.pathsep+env.get('PATH','')
    env['LEAN_PATH'] = str(PROJECT)+os.pathsep+str(TOOLCHAIN/'lib/lean')
    commands = []
    def run(name,args,deadline=60):
        out,err = OUT/(name+'.stdout'),OUT/(name+'.stderr')
        started = datetime.now(timezone.utc).isoformat()
        begin = time.monotonic()
        with out.open('wb') as stdout,err.open('wb') as stderr:
            proc = subprocess.run(list(map(str,args)),cwd=PROJECT,env=env,stdout=stdout,stderr=stderr,timeout=deadline)
        row = {'name':name,'argv':list(map(str,args)),'cwd':str(PROJECT),'LEAN_PATH':env['LEAN_PATH'],
               'started_utc':started,'elapsed_seconds':time.monotonic()-begin,'timeout_seconds':deadline,
               'runtime_bin_first_in_PATH':str(TOOLCHAIN/'bin'),
               'exit_code':proc.returncode,'stdout':bind(out),'stderr':bind(err)}
        commands.append(row)
        (OUT/'commands.json').write_text(json.dumps(commands,indent=2,sort_keys=True)+'\n')
        require(proc.returncode==0 and err.read_bytes()==b'', 'actual clean successful command '+name)
        return out.read_bytes().decode()
    version = run('lean-version',[lean,'--version'])
    require('4.33.1' in version and '819816b2e0a3bf40' in version, 'exact Lean version/commit')
    audits = []
    for module in MODULES:
        path = PROJECT/(module+'.lean')
        require(not (PROJECT/(module+'.olean')).exists(), 'no stale proof object')
        output = run(module+'-compile',[lean,'--trust=0','-j1','-DElab.async=false','-DwarningAsError=true','-M512','-o',module+'.olean',module+'.lean'])
        objects = [bind(p) for p in sorted(PROJECT.glob(module+'.olean*'))]
        require(objects, 'native object created')
        replay = run(module+'-kernel',[kernel,'--verbose',module])
        require(replay.strip()=='replaying '+module, 'actual exact module replay')
        require(objects==[bind(p) for p in sorted(PROJECT.glob(module+'.olean*'))], 'objects unchanged through replay')
        expected = [line.removeprefix('#print axioms ') for line in path.read_text().splitlines() if line.startswith('#print axioms ')]
        if not expected:
            require(output=='', 'quiet strict helper/constant compile')
        else:
            lines = output.splitlines()
            require(len(lines)==len(expected), 'complete exact audit count')
            for name,line in zip(expected,lines):
                require(line=="'"+name+"' does not depend on any axioms", 'axiom-free exact finite identity '+name)
                audits.append({'declaration':name,'axioms':[]})
    require(len(audits)==122 and len(commands)==7, 'three compiles, three kernels, one version;122 audits')
    require(sources==[bind(PROJECT/(m+'.lean')) for m in MODULES], 'unchanged proof source snapshot')
    report = {'schema':'e1052-row841-packed-path-finite-identity-verdict-v1','session_id':'sess-20261214-0606-b3e8',
        'status':'ALL121_ORIGINAL_PATH_CONSTANT_IDENTITIES_AND_DECODER_KERNEL_VERIFIED',
        'compiler_version':version.strip(),'compiler':bind(lean),'kernel_checker':bind(kernel),
        'Init_olean':bind(TOOLCHAIN/'lib/lean/Init.olean'),
        'original_checkpoint':bind(HERE/'inputs/Row841Checkpoints.lean'),
        'released_original_Path_alias_source':bind(HERE/'inputs/Frontier.lean'),
        'source_transform':bind(HERE/'transform.json'),'sources':sources,
        'commands':bind(OUT/'commands.json'),'compile_and_kernel_pairs':3,'actual_commands':7,
        'prior_failed_attempt':'identity-verification-attempt1-missing-lean-path: checker could not spawn lean because PATH omitted the pinned bin directory. No proof verdict; complete failed receipts retained.',
        'axiom_reports':audits,'objects':[bind(p) for p in sorted(PROJECT.glob('*.olean*'))],
        'original_names_order_and_Option_values_retained':True,'original_literal_checkpoint_identities':121,
        'scope':'Exact finite path-data equalities only. No frontier action, segment, Row841 closure, or whole H3 rerun.',
        'frontier_computations':0,'row_segments_rechecked':0,'whole_H3_proved':False,'stock_verdict':None}
    (OUT/'result.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'actual_commands':7,'finite_path_identities':121,
                      'axiom_free_reports':len(audits),'frontier_computations':0},indent=2))


if __name__ == '__main__':
    main()
