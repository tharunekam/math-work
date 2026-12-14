#!/usr/bin/env python3
"""Authenticate completed finite proofs under the existing standard-axiom policy.

No Lean command is run. The initial postprocessor assumed empty axiom lists;
the actual well-founded decoder and121 exact identities uniformly use propext.
That is an already permitted standard axiom, not a new or custom assumption.
"""
import hashlib
import json
import re
from pathlib import Path

HERE=Path(__file__).resolve().parent
OUT=HERE/'identity-verification'
PROJECT=OUT/'project'
MODULES=['PackedPathB3e8','Row841PackedPathConstantsB3e8','Row841PathIdentitiesB3e8']


def need(ok,message):
    if not ok: raise RuntimeError(message)


def bind(path):
    data=Path(path).read_bytes()
    return {'path':str(path),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def same(path,b):
    m=bind(path)
    return all(m[k]==v for k,v in b.items() if k in m)


def main():
    commands=json.loads((OUT/'commands.json').read_bytes())
    need(len(commands)==7,'complete actual seven commands')
    need(commands[0]['argv'][1:]==['--version'],'actual version command')
    version=Path(commands[0]['stdout']['path']).read_text().strip()
    need('4.33.1' in version and '819816b2e0a3bf40' in version,'exact version/commit')
    streams=0
    for c in commands:
        need(c['exit_code']==0 and c['elapsed_seconds']<c['timeout_seconds'],'actual clean bounded process success')
        for field in ['stdout','stderr']:
            need(same(c[field]['path'],c[field]),'exact raw stream binding');streams+=1
        need(Path(c['stderr']['path']).read_bytes()==b'','clean stderr')
    audits=[]
    strict=['--trust=0','-j1','-DElab.async=false','-DwarningAsError=true','-M512']
    for i,module in enumerate(MODULES):
        compile_cmd,kernel_cmd=commands[1+2*i:3+2*i]
        need(compile_cmd['argv'][1:]==strict+['-o',module+'.olean',module+'.lean'],'actual exact strict compiler args')
        need(kernel_cmd['argv'][1:]==['--verbose',module],'actual exact kernel target')
        need(Path(kernel_cmd['stdout']['path']).read_text().strip()=='replaying '+module,'actual replay marker')
        need((HERE/(module+'.lean')).read_bytes()==(PROJECT/(module+'.lean')).read_bytes(),'exact compiled owned source')
        source=(PROJECT/(module+'.lean')).read_text()
        expected=[line.removeprefix('#print axioms ') for line in source.splitlines() if line.startswith('#print axioms ')]
        actual=Path(compile_cmd['stdout']['path']).read_text().splitlines()
        need(len(expected)==len(actual),'complete source-bound audit outputs')
        for name,line in zip(expected,actual):
            need(line=="'"+name+"' depends on axioms: [propext]",'exact standard propext-only audit')
            audits.append({'declaration':name,'axioms':['propext']})
    need(len(audits)==122,'decoder plus all121 exact path identity reports')
    original=(HERE/'inputs/Row841Checkpoints.lean').read_text()
    original_defs=re.findall(r'^def (path\d{3}) : Option E1052Session9a73.Path := (.*)$',original,re.M)
    need(len(original_defs)==121 and [n for n,_ in original_defs]==[f'path{i:03}' for i in range(121)],'original exact order')
    contract=(PROJECT/'Row841PathIdentitiesB3e8.lean').read_text()
    for name,body in original_defs:
        exact=(f'theorem row841_{name}_exact :\n'
               f'    E1052Session9a73.Row841.{name} =\n'
               f'      ({body} : Option (List (Nat × Nat))) := by decide +kernel')
        need(contract.count(exact)==1,'original exact literal identity '+name)
    binaries={}
    for role,path,expected in [('compiler',commands[0]['argv'][0],'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'),
        ('kernel_checker',commands[2]['argv'][0],'84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0')]:
        binaries[role]=bind(path);need(binaries[role]['sha256']==expected,'pinned binary '+role)
    report={'schema':'e1052-row841-packed-path-authenticated-finite-result-v1','session_id':'sess-20261214-0606-b3e8',
        'status':'ALL121_EXACT_CHECKPOINT_IDENTITIES_STRICTLY_COMPILED_AND_KERNEL_REPLAYED',
        'compiler_version':version,**binaries,'actual_commands':7,'strict_compile_kernel_pairs':3,
        'actual_raw_streams':streams,'named_axiom_reports':audits,
        'axiom_policy':'Existing upstream permitted set is propext, Classical.choice, Quot.sound; actual dependencies here are exactly propext only, with no custom axioms.',
        'not_axiom_free':True,'source_transform':bind(HERE/'transform.json'),
        'original_checkpoint':bind(HERE/'inputs/Row841Checkpoints.lean'),
        'released_Path_alias_source':bind(HERE/'inputs/Frontier.lean'),
        'sources':[bind(PROJECT/(m+'.lean')) for m in MODULES],
        'objects':[bind(p) for p in sorted(PROJECT.glob('*.olean*'))],
        'commands':bind(OUT/'commands.json'),
        'failed_attempts_preserved':[
            'attempt1: kernel checker could not spawn lean because PATH omitted the pinned bin directory; full failed streams retained',
            'attempt2: all seven Lean/version/kernel commands passed; the original postprocessor incorrectly expected empty axiom lists and stopped on actual propext. This independent reconciliation authenticates that exact output without rerunning Lean or changing a theorem.'],
        'frontier_computations':0,'row_segments_rechecked':0,'new_Lean_commands_by_reconciliation':0,
        'whole_H3_proved':False,'stock_verdict':None}
    (OUT/'result.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'actual_commands':7,'identities':121,'axiom_reports':122,
                      'actual_axioms':['propext'],'frontier_computations':0},indent=2))


if __name__=='__main__':main()
