"""Run the native enlarged-neighborhood proof against the recorded Vega13 bridge."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def digest(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def save(p, data):
    p.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')


def check():
    ws=Path.cwd()
    folder=ws/'worker/research/math-fleet/workers/w113/transport'
    anchors=folder/'anchors'
    new=anchors/'envelopes'
    req=json.loads((new/'expanded-request.json').read_text())
    out=ws/'envelope-verdict';out.mkdir(exist_ok=True)
    formal=ws/'formal'
    base=json.loads((ws/'support/runtime.json').read_text())
    assert base['formal']==req['formal'] and base['mathlib']==req['mathlib']
    assert digest(formal/'H1Bridge.olean')==req['bridge_olean']
    assert digest(formal/'H1Bridge.lean')==req['bridge_source']
    for name,path in req['sources'].items():
        src=folder/name
        assert digest(src)==path, name
        if src.suffix=='.lean':shutil.copyfile(src,formal/src.name)
    emit={}
    for n,args in [('EnvelopeNumbers',['emit_enlarged_table.py',str(anchors/'H1N3AnchorNumbers.lean'),str(new/'envelopes.tsv')]),
                   ('EnvelopeNormalization',['emit_envelope_normalization.py',str(anchors/'AnchorBridge.lean')])]:
        subprocess.run(['python3','-S',str(new/args[0]),*args[1:],str(formal/(n+'.lean'))],check=True)
        emit[n]=digest(formal/(n+'.lean'))
    assert emit==req['emitted'],emit
    env=os.environ.copy()
    for k,v in base['vars'].items():
        env[k]=v.replace('@WORK@',str(ws)).replace('@TEMP@',env['RUNNER_TEMP'])
    names=['H1N3AnchorNumbers','Transport','AnchorRadius','AnchorBridge','EnvelopeTransfer',
           'EnvelopeNumbers','EnvelopeNormalization','EnvelopeOriginal']
    results={}
    for n in names:
        cmd=['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
        log=out/(n+'.log');start=time.monotonic()
        with log.open('w') as f:
            result=subprocess.run(cmd,cwd=formal,env=env,stdout=f,stderr=subprocess.STDOUT)
        r={'source_sha256':digest(formal/(n+'.lean')),'exit':result.returncode,'command':cmd,
           'seconds':round(time.monotonic()-start,2),'log_sha256':digest(log)};results[n]=r
        if result.returncode==0:r['olean_sha256']=digest(formal/(n+'.olean'))
        save(out/'modules.json',results)
        if result.returncode:raise RuntimeError(n+': '+log.read_text()[-5500:])
    theorems={'EnvelopeTransfer':['VegaTransport.sparse_half_of_clipped_mass','VegaTransport.sparse_half_of_envelope'],
              'EnvelopeNumbers':['N3Envelope.witness_of_mem'],
              'EnvelopeOriginal':['N3Envelope.sparse_half_near_enlarged_anchor',
                                  'N3Envelope.original_sparse_half_near_enlarged_anchor']}
    axs={}
    for n,decls in theorems.items():
        log=(out/(n+'.log')).read_text()
        for name in decls:
            m=re.search(re.escape(name)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
            assert m,name
            axioms=sorted(i.strip() for i in (m[1] or '').split(',') if i.strip())
            assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
            axs[name]=axioms
    for n in names[-4:]:
        shutil.copy2(formal/(n+'.lean'),out/(n+'.lean'))
    # The final .olean is an independent native record of the registered declaration.
    shutil.copy2(formal/'EnvelopeOriginal.olean',out/'EnvelopeOriginal.olean')
    save(out/'verdict.json',{'source_commit':os.environ['GITHUB_SHA'],'formal':base['formal'],'mathlib':base['mathlib'],
        'lean':subprocess.check_output(['lean','--version'],text=True).strip(),'native_graph':'W113Vega13.Adj',
        'original_anchor_groups':111,'original_anchors':1776,'closed_l1_radius':'4/105','ordered_energy_cap':'1/25',
        'minimum_envelope_mass':'109/210','bridge_olean_sha256':req['bridge_olean'],'theorems':axs,'native_results':results})


if __name__=='__main__':check()
