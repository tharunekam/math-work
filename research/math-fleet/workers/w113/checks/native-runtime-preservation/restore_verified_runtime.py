"""Restore the checked C00 import environment after the original C08 cache expired."""
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile

C00 = 15933753073
C00_BYTES = 1876190318
C00_SHA = 'd2bb5834413013e29001e69429c475f711c2324305cb26e04ce55ed968d21b11'
C00_RUN = 47513623053
C00_HEAD = '4557631c7c6fbfc186defb9ea86e2956fcac00be'
C00_PROOF = '05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c'
MIRROR_RUN = 47638738763
MIRROR_HEAD = '03650b2edf2cf7fa04835f715dee9a327f6cbfb1'
MIRROR_NAME = 'w113-retained-native-runtime-15933753073'
BRIDGE_SOURCE = '779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'

def require(value, reason):
    if not value:
        raise ValueError(reason)

def restore_verified_runtime(native, it):
    root = native.ROOT
    original = root/'retained-c00-runtime.zip'
    run = it.api('/actions/runs/'+str(C00_RUN))
    require(run['head_sha']==C00_HEAD and run['head_branch']=='research/math-fleet/w113', 'wrong native C00 run')
    candidates = [a for a in it.artifacts(C00_RUN) if a['id']==C00 and not a['expired']]
    if candidates:
        a=candidates[0]
        require(a['name']=='w113-kernel-shared' and a['workflow_run']['head_sha']==C00_HEAD and
                a['size_in_bytes']==C00_BYTES and a['digest']=='sha256:'+C00_SHA, 'invalid original C00 runtime metadata')
        it.get_zip(a,original)
        provenance={'method':'original','run':C00_RUN,'artifact':C00}
    else:
        mirror=it.api('/actions/runs/'+str(MIRROR_RUN))
        require(mirror['head_sha']==MIRROR_HEAD and mirror['path']=='.github/workflows/w113-preserve-native-runtime.yml'
                and mirror['status']=='completed' and mirror['conclusion']=='success','missing authenticated runtime mirror')
        matches=[a for a in it.artifacts(MIRROR_RUN) if a['name']==MIRROR_NAME and not a['expired']]
        require(len(matches)==1,'ambiguous or expired runtime mirror')
        a=matches[0]
        require(a['workflow_run']['head_sha']==MIRROR_HEAD,'wrong mirror head')
        outer=root/'verified-runtime-mirror.zip'
        it.get_zip(a,outer)
        with zipfile.ZipFile(outer) as z:
            require(set(z.namelist())=={'15933753073-original.zip','preservation.json'} and len(z.namelist())==2,
                    'unexpected runtime mirror members')
            saved=json.loads(z.read('preservation.json'))
            require(saved['sha256']==C00_SHA and saved['verified'] and saved['trigger']==MIRROR_HEAD,
                    'wrong runtime preservation receipt')
            with z.open('15933753073-original.zip') as src,original.open('wb') as dst:
                shutil.copyfileobj(src,dst,1<<20)
        outer.unlink()
        provenance={'method':'retained-original','run':MIRROR_RUN,'artifact':a['id'],'outer_sha256':a['digest']}
    require(original.stat().st_size==C00_BYTES and native.sha(original)==C00_SHA,'native original runtime ZIP bytes differ')
    with zipfile.ZipFile(original) as z:
        require(z.namelist()==['kernel-shared.tar.zst'],'unexpected original runtime payload')
        with z.open('kernel-shared.tar.zst') as source:
            proc=subprocess.Popen(['tar','--zstd','-xf','-'],cwd=root,stdin=subprocess.PIPE)
            try:shutil.copyfileobj(source,proc.stdin,1<<20)
            finally:proc.stdin.close()
            require(proc.wait()==0,'runtime extraction failed')
    original.unlink()
    rt=json.loads((root/'support/runtime.json').read_bytes())
    require((rt['formal'],rt['mathlib'],rt['upstream'],rt['github_sha'])==(it.FORMAL_REV,it.MATHLIB,it.BASE,C00_PROOF),
            'wrong pinned C00 mathematics or original checker revisions')
    require(native.sha(native.FORMAL/'H1Bridge.lean')==BRIDGE_SOURCE and
            native.sha(native.FORMAL/'H1Bridge.olean')==native.BRIDGE,'original registered H1Bridge differs')
    env=dict(os.environ)
    for key,value in rt['vars'].items():
        env[key]=value.replace('@WORK@',str(root)).replace('@TEMP@',env['RUNNER_TEMP'])
    version=subprocess.check_output(['lean','--version'],env=env,cwd=native.FORMAL,text=True).strip()
    require(version==rt['lean'] and native.LEAN_REV in version,'incorrect installed native compiler')
    native.record('runtime.json',{'zip':C00,'sha256':C00_SHA,'bridge_olean':native.BRIDGE,
                  'bridge_source':BRIDGE_SOURCE,'runtime':rt,'archive_provenance':provenance})
    print('ORIGINAL_C00_RUNTIME',C00,C00_SHA,json.dumps(provenance,sort_keys=True),flush=True)
    return env
