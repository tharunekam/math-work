#!/usr/bin/env python3
"""Independent secondary raw-artifact review; never executes Lean or the primary reader."""
from pathlib import Path, PurePosixPath
from collections import Counter
from datetime import datetime, timezone
import hashlib, json, re, stat, zipfile

BASE = Path('/workspace/scratch/4b02f4b340d0')
OUT = BASE / 'swarm-107-parent/verification/e107-reduced-9538/session-8738/group256/result-review/secondary'
PRIMARY = BASE / 'swarm-107/verification/e107-reduced-9538/session-8738/group256/result-review/outcome'
BOUND = BASE / 'swarm-107/verification/e107-reduced-9538/session-8738/group256/reader/bound/run-49215717445-attempt-1'
ZIP = BASE / 'e107-group256-original-49215717445.zip'
HEAD = 'beaf2d28b5cf673e6ff11abd3f3de3d85aef665d'
BRANCH = 'swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2'
ZIP_HASH = '57f27ef3fd3c703f5eadec8e394bc33444eb6dfe40f3619b77326d66cc647acd'
RUN, ATTEMPT, WORKFLOW, JOB, ARTIFACT = 49215717445, 1, 453010608, 151405555881, 16722492945
P = '_temp/result/'
REMOTE = '/home/runner/work/_temp/result/'
BUILD = REMOTE + 'native/build'
BIN = '/home/runner/work/_temp/lean-4.33.1-linux/bin/'
UPSTREAM = '/home/runner/work/math-work/math-work/upstream'
FORMAL = '/home/runner/work/math-work/math-work/formal'
ROOT = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2'
ROOT_TARGET = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2'
Q, I = ROOT + '_H2_R2', ROOT + '_H2_R2_H1_R1'
ROOTMOD, QMOD, IMOD = [x.replace('OMA.', 'OMAReductions.', 1) for x in (ROOT, Q, I)]
LEAVES = ['06', '07', '08', '09']
INTERVALS = [(256,292), (292,312), (312,360), (360,366)]
FLAGS = ['--root=.', '-j1', '-M24000', '-DElab.async=false', '-DwarningAsError=true',
         '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '--json']
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PINS = {
    'provenance/check.py': '324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66',
    'provenance/request.json': '69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58',
    'provenance/e107-packet-group256-8738.yml': '825f7335a66805fffbf09728a8a4e21dbbdec113ed2d5fc3ad2e5765c8adef42',
}
counts = Counter()
def need(condition, category, message):
    if not condition:
        raise AssertionError(category + ': ' + message)
    counts[category] += 1

def fp(data):
    return {'bytes':len(data), 'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def physical(row):
    return {k:row[k] for k in ('bytes','sha256','git_blob')}

def imports(text):
    return re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', text, re.M)

def code_only(text):
    out, depth, string, i = [], 0, False, 0
    while i < len(text):
        if depth:
            if text[i:i+2] == '/-': depth += 1; i += 2
            elif text[i:i+2] == '-/': depth -= 1; i += 2
            else:
                if text[i] == '\n': out.append('\n')
                i += 1
        elif string:
            if text[i] == '\\': i += 2
            elif text[i] == '"': string = False; out.append(' '); i += 1
            else: i += 1
        elif text[i:i+2] == '/-': depth = 1; out.append(' '); i += 2
        elif text[i:i+2] == '--':
            j = text.find('\n',i); i = len(text) if j < 0 else j
        elif text[i] == '"': string = True; i += 1; out.append(' ')
        else: out.append(text[i]); i += 1
    need(depth == 0 and not string, 'source', 'balanced comments and strings')
    return ''.join(out)

def literal_type(ns, target):
    return ' → '.join([ns+'.H'+str(j) for j in range(1,5)] + [target])

def build_contract(leaf=None):
    if leaf is None:
        examples = [{'term':f'E107Group256Leaf{n}_8738.OMA.solution', 'type':I+f'.H{j}'}
                    for j,n in enumerate(LEAVES,1)]
        examples.append({'term':'E107Group256_8738.closed','type':Q+'.H1'})
        names = [x['term'] for x in examples]
        ident, module, imps = 'combined', 'E107Group256CombinedAudit8738', ['E107Group256CloseGroup8738']
    else:
        j = LEAVES.index(leaf)+1
        examples = [{'term':ns+'.main','type':literal_type(ns,target)}
                    for ns,target in [(ROOT,ROOT_TARGET),(Q,ROOT+'.H2'),(I,Q+'.H1')]]
        examples.append({'term':'OMA.solution','type':I+f'.H{j}'})
        names = [ROOT+'.'+n for n in ['main','refuted_iff_raw','trace_start','trace_extend','trace_finalize']]
        names += [Q+'.main', I+'.main', 'OMA.solution']
        ident, module, imps = 'leaf'+leaf, f'E107Group256OriginalAudit{leaf}_8738', [f'E107Group256OriginalLeaf{leaf}_8738']
    c = {'id':ident,'module':module,'imports':imps,'examples':examples,'axiom_names':names}
    lines = ['import '+n for n in imps] + ['',f'/-! Exact Group256 {ident} public type and axiom contracts. -/','']
    lines += ['example : '+e['type']+' := '+e['term'] for e in examples]
    lines += ['']
    for name in names: lines += ['#check '+name, '#print axioms '+name]
    return c, '\n'.join(lines)+'\n'

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    run = json.loads((OUT/'live-api/run-final.json').read_text())
    jobs = json.loads((OUT/'live-api/jobs-final.json').read_text())
    arts = json.loads((OUT/'live-api/artifacts.json').read_text())
    need((run['id'],run['run_attempt'],run['workflow_id'],run['head_sha'],run['head_branch']) ==
         (RUN,ATTEMPT,WORKFLOW,HEAD,BRANCH), 'metadata', 'actual run identity')
    need(run['status']=='completed' and run['conclusion']=='success', 'metadata','terminal run success')
    need(run['repository']['full_name']=='tharunekam/math-work', 'metadata','repository')
    need(run['path']=='.github/workflows/e107-packet-group256-8738.yml','metadata','workflow path')
    need(jobs['total_count']==1 and len(jobs['jobs'])==1,'metadata','one actual job')
    job=jobs['jobs'][0]
    need((job['id'],job['run_id'],job['head_sha'],job['run_attempt'])==(JOB,RUN,HEAD,ATTEMPT),'metadata','job identity')
    need(job['status']=='completed' and job['conclusion']=='success','metadata','job success')
    need(all(x['status']=='completed' and x['conclusion']=='success' for x in job['steps']),'metadata','all actual steps succeeded')
    for name in ['Check Group256 originals and exact namespace closure','Retain actual successes and failures']:
        need(sum(x['name']==name for x in job['steps'])==1,'metadata','required step '+name)
    need(arts['total_count']==1 and len(arts['artifacts'])==1,'metadata','one artifact')
    art=arts['artifacts'][0]
    need((art['id'],art['name'],art['size_in_bytes'],art['digest'],art['expired']) ==
         (ARTIFACT,f'e107-packet-group256-8738-{RUN}-1',47521188,'sha256:'+ZIP_HASH,False),
         'metadata','original artifact descriptor')
    need((art['workflow_run']['id'],art['workflow_run']['head_sha'],art['workflow_run']['head_branch']) ==
         (RUN,HEAD,BRANCH),'metadata','artifact origin')

    h=hashlib.sha256()
    with ZIP.open('rb') as f:
        for chunk in iter(lambda:f.read(1048576),b''): h.update(chunk)
    need(ZIP.stat().st_size==47521188 and h.hexdigest()==ZIP_HASH,'zip','original ZIP identity')
    entries={}
    with zipfile.ZipFile(ZIP) as z:
        infos=z.infolist()
        need(len(infos)==438,'zip','all members inventory')
        need(len({x.filename for x in infos})==len(infos),'zip','no duplicate names')
        for item in infos:
            path=PurePosixPath(item.filename)
            need(not path.is_absolute() and '..' not in path.parts and '\\' not in item.filename
                 and not item.is_dir() and not stat.S_ISLNK(item.external_attr >> 16),
                 'zip','safe regular member '+item.filename)
            sh,gh=hashlib.sha256(),hashlib.sha1(b'blob '+str(item.file_size).encode()+b'\0')
            size=0
            with z.open(item) as f:
                for chunk in iter(lambda:f.read(1048576),b''):
                    size+=len(chunk);sh.update(chunk);gh.update(chunk)
            need(size==item.file_size,'zip','full CRC-checked member read '+item.filename)
            entries[item.filename]={'bytes':size,'sha256':sh.hexdigest(),'git_blob':gh.hexdigest()}
        def raw(name): return z.read(P+name)
        def js(name): return json.loads(raw(name))
        def identity(name): return entries[P+name]
        def check_pin(name,row,category='pin'):
            need(identity(name)==physical(row),category,'exact bytes '+name)
        sums={}
        for line in raw('SHA256SUMS').decode().splitlines():
            digest,name=line.split('  ',1)
            need(re.fullmatch('[0-9a-f]{64}',digest) is not None and name not in sums,
                 'index','unique valid checksum '+name)
            sums[name]=digest
        actual={n[len(P):] for n in entries if n.startswith(P)}-{'SHA256SUMS'}
        need(len(sums)==390 and set(sums)==actual,'index','complete 390-file result index')
        for name,digest in sums.items(): need(identity(name)['sha256']==digest,'index','indexed digest '+name)
        s,r=js('summary.json'),js('provenance/request.json')
        for name,digest in PINS.items(): need(identity(name)['sha256']==digest,'control','frozen executed '+name)
        need(raw('setup/workflow.yml')==raw('provenance/e107-packet-group256-8738.yml'),'control','actual setup workflow equal')
        for name,digest in PINS.items():
            archive_name='math-work/math-work/driver/verification/e107-reduced-9538/session-8738/group256/gate/rebound/'+name.split('/')[-1]
            need(entries[archive_name]['sha256']==digest,'control','executed gate checkout equal '+name)
        need(r['enabled'] is True and r['session']=='sess-20261214-0409-8738','control','authorized request enabled')
        need(s['github_sha']==HEAD and s['driver_checkout_commit']==HEAD and
             str(s['github_run_id'])==str(RUN) and str(s['github_run_attempt'])=='1','control','summary actual identity')
        for key,value in [('driver_sha256',PINS['provenance/check.py']),('request_sha256',PINS['provenance/request.json']),
                          ('workflow_sha256',PINS['provenance/e107-packet-group256-8738.yml'])]:
            need(s[key]==value,'control',key)
        need(s['complete'] is True and s['failure'] is None and s['group256_closed'] is True and
             s['stock_sequence_accepted'] is True and s['strict_native_sequence_accepted'] is True,'control','complete sequence')
        need(s['root_problem_proved'] is False and s['all_990_canonical_leaves_proved'] is False and
             s['publication_performed'] is False,'scope','no overclaim')
        need(s['scope']==r['scope'],'scope','exact request scope')
        need(r['upstream']['commit']=='cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a' and
             r['upstream']['tools_tree']=='56c04ca50ec38467fe6009ec6e9a04e1d56a90ae','control','current upstream pinned')
        trusted=r['upstream']['trusted_files']+r['canonical']
        need(len(trusted)==109 and len(r['canonical'])==6 and
             sum(x['path'].startswith('tools/') for x in trusted)==98 and
             sum(x['path'].startswith('data/') for x in trusted)==5,'input','109 exact inputs')
        expected_inputs={}
        for item in trusted:
            check_pin('inputs/upstream/'+item['path'],item,'input')
            expected_inputs[item['path']]=physical(item)
        need(s['inputs_before']==expected_inputs and s['inputs_after']==expected_inputs,'input','all inputs unchanged before/after')
        runtime=js('runtime.json')
        need(runtime==s['runtime'],'runtime','raw runtime equals summary')
        for key in ['compiler_sha256','leanchecker_sha256','lake_sha256','lake_manifest_sha256','mathlib_commit']:
            need(runtime[key]==r['runtime'][key],'runtime','frozen runtime '+key)
        need(runtime['formal_commit']==r['runtime']['commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
             'runtime','formal conjectures pin')
        need(runtime['version']=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)',
             'runtime','exact compiler version')
        for name in ['lake-manifest.json','lean-toolchain']:
            need(raw('runtime-before/'+name)==raw('runtime-after/'+name),'runtime','unchanged runtime file '+name)
        stock_stanza = ('\n[[lean_lib]]\nname = "OMAReductions"\n'
                        'globs = ["OMAReductions.+"]\n'
                        'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        stock_check = raw('inputs/upstream/tools/check.sh').decode()
        need('configure_library() {' in stock_check and
             'opts = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"' in stock_check,
             'runtime','unchanged stock configure_library source authenticates its append')
        need(raw('runtime-after/lakefile.toml') == raw('runtime-before/lakefile.toml')+stock_stanza.encode(),
             'runtime','exact standard stock OMAReductions lakefile append; no other runtime mutation')
        need(identity('runtime-before/lakefile.toml')['sha256']=='738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c',
             'runtime','original formal lakefile')
        need(identity('runtime-before/lake-manifest.json')['sha256']==runtime['lake_manifest_sha256'],'runtime','manifest hash')
        need(raw('runtime-before/lean-toolchain')==b'leanprover/lean4:v4.33.1\n','runtime','toolchain text')
        packages=js('runtime-before/lake-manifest.json')['packages']
        need({x['name']:x['rev'] for x in packages}=={x['name']:x['rev'] for x in runtime['packages']},
             'runtime','all package revision pins')
        need(s['stock_environment']=={'OMA_FC':FORMAL,'OMA_NO_LOCAL_CHECKS':None},'runtime','ordinary stock environment')
        expected_roots={BUILD,FORMAL+'/.lake/build/lib/lean','/home/runner/work/_temp/lean-4.33.1-linux/lib/lean'}
        expected_roots|={FORMAL+'/.lake/packages/'+x['name']+'/.lake/build/lib/lean' for x in packages}
        need(set(s['native_search_roots'])==expected_roots and s['native_search_roots'][0]==BUILD,
             'runtime','native import search roots')

        stages=r['stages'];vals=r['validation_sources'];contracts=[build_contract(n)[0] for n in LEAVES]+[build_contract()[0]]
        need([x['id'] for x in stages]==['root','quadrant','intermediate','leaf06','leaf07','leaf08','leaf09'],'source','stock order')
        need([x['hypothesis_count'] for x in stages]==[4,4,4,0,0,0,0],'source','original premise counts')
        source_modules=[ROOTMOD,QMOD,IMOD]+[f'E107Group256OriginalLeaf{n}_8738' for n in LEAVES]
        source_modules += [f'E107Group256ValidationLeaf{n}_8738' for n in LEAVES]+['E107Group256CloseGroup8738']
        need([x['module'] for x in stages+vals]==source_modules,'source','twelve source modules')
        need(s['candidate_sources']==stages and s['validation_sources']==vals,'source','source records exactly request')
        for row in stages+vals:
            module_path=row['module'].replace('.','/')
            source_name=('inputs/candidates/'+row['path']) if row in stages else ('inputs/validation/'+module_path+'.lean')
            check_pin(source_name,row,'source')
            check_pin('native/build/'+module_path+'.lean',row,'source')
            text=raw(source_name).decode()
            need(imports(text)==row['imports'],'source','declared imports '+row['module'])
            need(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b',code_only(text)),
                 'source','no forbidden source token '+row['module'])
        intermediate=code_only(raw('native/build/'+IMOD.replace('.','/')+'.lean').decode())
        for j,(lo,hi) in enumerate(INTERVALS,1):
            exact=f'def H{j} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i'
            need(intermediate.count(exact)==1,'scope','original interval '+str(j))
        need(sum(hi-lo for lo,hi in INTERVALS)==110 and
             all(INTERVALS[j][1]==INTERVALS[j+1][0] for j in range(3)),'scope','110 consecutive cases')
        closecode=' '.join(code_only(raw('native/build/E107Group256CloseGroup8738.lean').decode()).split())
        expected_close='namespace E107Group256_8738 theorem closed : '+Q+'.H1 := '+I+'.main ' + \
                       ' '.join(f'E107Group256Leaf{n}_8738.OMA.solution' for n in LEAVES) + ' end E107Group256_8738'
        need(closecode.endswith(expected_close),'scope','unconditional exact four-premise composition')
        need(identity('native/build/E107Group256CloseGroup8738.lean')['sha256']=='c14b9b106b1f4567dfa1a9ff40534035c9be409660e9958854f412059d6ec283',
             'scope','reviewed closure bytes')
        need(r['audits']==contracts,'types','independently reconstructed request contracts')
        for leaf,contract in zip(LEAVES+[None],contracts):
            built,text=build_contract(leaf)
            actual_source=raw('native/build/'+contract['module']+'.lean')
            need(actual_source==text.encode(),'types','literal independently rebuilt audit '+contract['id'])
            need(s['generated_audits'][contract['id']]['contract']==built,'types','summary contract '+contract['id'])
            need(s['generated_audits'][contract['id']]['source']==fp(actual_source),'types','audit source hash '+contract['id'])
        modules=source_modules+[c['module'] for c in contracts]
        need(set(s['native'])==set(modules) and len(modules)==17,'native','exact seventeen native modules')
        expected_labels=['stock-'+x['id'] for x in stages]
        expected_labels += [f'native-{m}-{phase}' for m in modules for phase in ['compiler','kernel']]
        need([c['label'] for c in s['commands']]==expected_labels and len(expected_labels)==41,
             'command','exact command order')
        execution={'stock_options_unchanged':True,'stock_stage_timeout_seconds':60,'stock_build_timeout_seconds':1200,
                   'stock_submission_timeout_seconds':1800,'stock_outer_timeout_seconds':3600,'native_timeout_seconds':1800,
                   'outer_kill_grace_seconds':30,'driver_budget_seconds':18000,'strict_compiler_flags':FLAGS}
        need(r['execution']==execution and s['execution_policy']==execution,'command','all resource and acceptance controls')
        commands={}
        for c in s['commands']:
            label=c['label'];commands[label]=c
            need(js('raw/'+label+'.json')==c,'command','raw command record '+label)
            need(c['completed'] is True and c['exit_code']==0 and c['seconds']>0,'command','actual zero exit '+label)
            native=label.startswith('native-'); timeout=1800 if native else 3600
            need(c['timeout_seconds']==timeout and c['kill_grace_seconds']==30,'command','timeout unchanged '+label)
            need(c['cwd']==(BUILD if native else UPSTREAM),'command','actual cwd '+label)
            need(c['executed_argv']==['/usr/bin/time','-v','-o',REMOTE+c['resources'],'timeout',
                 '--kill-after=30s',str(timeout)+'s']+c['argv'],'command','exact time/timeout invocation '+label)
            for kind in ['stdout','stderr','resources']:
                need(c[kind]=='raw/'+label+'.'+kind and identity(c[kind])['sha256']==c[kind+'_sha256'],
                     'command','authenticated raw '+kind+' '+label)
            resources=raw(c['resources']).decode()
            need(re.search(r'^\s*Exit status: 0$',resources,re.M) is not None and
                 'Command terminated by signal' not in resources,'command','real time receipt '+label)
        warnings=[]; stock_reports=[];nonces=[]
        for index,st in enumerate(stages):
            sid=st['id']; rec=s['stock'][sid]; verdict=js('stock/'+sid+'/verdict.json')
            need(rec['accepted'] is True and verdict==rec['verdict'] and
                 identity('stock/'+sid+'/verdict.json')['sha256']==rec['verdict_sha256'],'stock','raw accepted verdict '+sid)
            need(verdict['ok'] is True and verdict['verdict']=='accepted' and verdict['errors']==[],'stock','stock acceptance '+sid)
            need(all(verdict[k]==v for k,v in st['expected'].items()),'stock','exact registered theorem contract '+sid)
            if st['expected']['type']=='reduction':
                hypothesis_count=len(verdict['hypotheses'])
            else:
                need(st['expected']['type']=='step' and verdict['polarity']=='proof' and 'hypotheses' not in verdict,
                     'stock','stock proof verdict schema has no reduction hypotheses '+sid)
                hypothesis_count=0
            need(hypothesis_count==st['hypothesis_count'],'stock','exact hypothesis count '+sid)
            need(rec['command']==commands['stock-'+sid] and commands['stock-'+sid]['argv']==[
                 'bash','tools/check.sh',st['path'],REMOTE+'stock/'+sid+'/verdict.json'],'stock','unmodified stock command '+sid)
            log=verdict['log']
            need(log.count('OMA guard: ok')==1 and 'sorryAx' not in log,'stock','guard and no placeholder axiom '+sid)
            tokens=re.findall(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$',log)
            need(len(tokens)==1 and tokens[0] not in nonces,'stock','unique live audit nonce '+sid);nonces+=tokens
            tail=log.split(tokens[0],1)[1]
            match=re.fullmatch(r"\s*'"+re.escape(verdict['theorem'])+r"' depends on axioms: \[([^\]]*)\]\s*",tail)
            need(match is not None,'stock','named report follows nonce '+sid)
            ax=[x.strip() for x in match.group(1).split(',') if x.strip()]
            need(set(ax)<=AXIOMS and ax==rec['axioms'],'stock','standard stock axioms '+sid)
            ws=[line for line in log.splitlines() if 'warning:' in line]
            need(len(ws)==1 and 'more than one module docstring' in ws[0],'stock','preserved actual stock warning '+sid)
            warnings.append({'stage':sid,'warning':ws[0]})
            stock_reports.append({'stage':sid,'theorem':verdict['theorem'],'target':verdict['target'],
                                  'hypothesis_count':hypothesis_count,'axioms':ax,'nonce':tokens[0],
                                  'verdict':identity('stock/'+sid+'/verdict.json')})
            ancestors=[x['module'] for x in r['canonical']]+[x['module'] for x in stages[:min(index,3)]]
            need(rec['ancestor_modules']==ancestors and set(rec['modules'])==set(ancestors),'stock','exact installed ancestor set '+sid)
            for module,data in rec['modules'].items():
                mp=module.replace('.','/')
                check_pin('stock-modules/'+mp+'.lean',data['source'],'stock-object')
                check_pin('stock-modules/'+mp+'.trace',data['lake_trace'],'stock-object')
                for basename,pin in data['objects'].items():
                    check_pin('stock-modules/'+mp.rsplit('/',1)[0]+'/'+basename,pin,'stock-object')

        for module,data in s['native_canonical_inputs'].items():
            need(module in [x['module'] for x in r['canonical']],'native-object','canonical module identity')
            mp=module.replace('.','/');check_pin('stock-modules/'+mp+'.lean',data['source'],'native-object')
            for basename,pin in data['objects'].items():
                rel=mp.rsplit('/',1)[0]+'/'+basename
                check_pin('native/build/'+rel,pin,'native-object')
                need(identity('native/build/'+rel)==identity('stock-modules/'+rel),'native-object','canonical objects copied exactly')
        need(set(s['native_canonical_inputs'])=={x['module'] for x in r['canonical']},'native-object','exact six canonical modules')
        object_rows=[]; named_reports=[]; messages=0
        contract_by_module={c['module']:c for c in contracts}
        for module in modules:
            data=s['native'][module];mp=module.replace('.','/');src=raw('native/build/'+mp+'.lean')
            need(data['complete'] is True and data['source']==fp(src),'native','compiled source '+module)
            compiler=commands['native-'+module+'-compiler'];kernel=commands['native-'+module+'-kernel']
            need(data['compiler']==compiler and data['kernel']==kernel,'native','summary and raw commands equal '+module)
            need(compiler['argv']==[BIN+'lean']+FLAGS+['-o',mp+'.olean',mp+'.lean'],'native','strict compiler command '+module)
            need(kernel['argv']==[BIN+'leanchecker','-v',module],'native','fresh native kernel command '+module)
            need(raw(compiler['stderr'])==b'' and raw(kernel['stderr'])==b'','native','no native stderr '+module)
            need(raw(kernel['stdout'])==('replaying '+module+'\n').encode(),'native','fresh kernel replay receipt '+module)
            diag=[json.loads(line) for line in raw(compiler['stdout']).decode().splitlines() if line]
            need(diag==data['diagnostics'] and all(d['severity']=='information' for d in diag),'native','actual compiler messages '+module)
            need(set(data['objects'])=={module.rsplit('.',1)[-1]+'.olean'},'native-object','single freshly built object '+module)
            object_pin=data['objects'][module.rsplit('.',1)[-1]+'.olean']
            check_pin('native/build/'+mp+'.olean',object_pin,'native-object')
            need(raw('native/build/'+mp+'.olean').startswith(b'olean\x02\x014.33.1\0'),'native-object','actual Lean object header '+module)
            imps=imports(src.decode())
            need(set(data['imports'])==set(imps),'native-object','actual compiled imports '+module)
            for imported,record in data['imports'].items():
                imp=imported.replace('.','/')
                need(record['path']==BUILD+'/'+imp+'.olean','native-object','native-local import resolution '+module)
                for basename,pin in record['objects'].items():
                    rel=(imp.rsplit('/',1)[0]+'/' if '/' in imp else '')+basename
                    check_pin('native/build/'+rel,pin,'native-object')
            object_rows.append({'module':module,'source':fp(src),'olean':object_pin,'imports':imps,
                                'compiler_seconds':compiler['seconds'],'kernel_seconds':kernel['seconds']})
            if module not in contract_by_module:
                need(diag==[] and data['axiom_reports']==[],'native','quiet source compilation '+module)
                continue
            contract=contract_by_module[module]
            lines=src.decode().splitlines()
            positions=[(j+1,line) for j,line in enumerate(lines) if line.startswith('#check ') or line.startswith('#print axioms ')]
            need(len(diag)==len(positions)==2*len(contract['axiom_names']),'axiom','exact positioned message inventory '+module)
            reports=[];expected_types={e['term']:e['type'] for e in contract['examples']}
            for d,(line,command) in zip(diag,positions):
                need(d['fileName']==mp+'.lean' and d['pos']=={'line':line,'column':0} and
                     d['endPos']=={'line':line,'column':6} and d['caption']=='' and not d['isSilent'],
                     'axiom','exact source position '+module+':'+str(line))
                if command.startswith('#check '):
                    name=command[7:]
                    need(d['data'].startswith(name+' ') and 'sorryAx' not in d['data'],'types','named actual #check '+name)
                    if name in expected_types:
                        need(' '.join(d['data'].split())==name+' : '+expected_types[name],'types','actual exact theorem type '+name)
                else:
                    name=command[14:]
                    match=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",d['data'],re.S)
                    need(match is not None,'axiom','exact named axiom report '+name)
                    ax=[x.strip() for x in match.group(1).split(',') if x.strip()]
                    need(set(ax)<=AXIOMS and len(ax)==len(set(ax)),'axiom','standard recursive axioms '+name)
                    reports.append({'name':name,'axioms':ax,'message':d})
                    named_reports.append({'module':module,'name':name,'axioms':ax,'line':line})
            need([x['name'] for x in reports]==contract['axiom_names'] and reports==data['axiom_reports'],
                 'axiom','ordered complete recursive reports '+module)
            messages+=len(diag)
        need(len(named_reports)==37 and messages==74 and sum(len(x['examples']) for x in contracts)==21,
             'inventory','exact 37 reports,74 messages,21 literal examples')
        need(identity('native/build/E107Group256CloseGroup8738.olean')['sha256']=='d7d2749a8f186477acc18261ddb953e77ae11c109e3cbe604e0465c4f822c28a',
             'scope','fresh unconditional closure object')
        primary_files={}
        for name,digest in [('independent-audit.json','58a25f60e7266e12a4ac65e329ae42e5c60249f15ff354667952544a8c834537'),
                            ('execution.json','bcd82be9352d7905a74a9d4d86ebec7e0f0dc2d93c50a63f7f46d8361212ed5c')]:
            data=(PRIMARY/name).read_bytes();primary_files[name]=fp(data)
            need(primary_files[name]['sha256']==digest,'primary','immutable primary result '+name)
        primary=json.loads((PRIMARY/'independent-audit.json').read_text())
        stdout=json.loads((PRIMARY/'authenticator.stdout').read_text())
        need(primary['complete'] is True and primary['failure'] is None and primary['checks']==4148 and
             stdout['complete'] is True and stdout['failure'] is None and stdout['checks']==4148,'primary','primary agrees')
        need((PRIMARY/'authenticator.stderr').read_bytes()==b'' and
             json.loads((PRIMARY/'execution.json').read_text())['exit_code']==0,'primary','primary exit receipt')
        reader_pin=fp((BOUND/'audit_artifact.py').read_bytes())
        need(reader_pin['sha256']=='51a7778a3c1a596a96e5c2332e092dbf2c1af6540323fa84d5d41783bc3d3a20','primary','unchanged frozen primary reader')
        result={
          'schema':'e107-group256-independent-secondary-review-v1',
          'session':'sess-20261214-0409-8738','reviewer':'/root/audit_prs',
          'created_at_utc':datetime.now(timezone.utc).isoformat(),
          'complete':True,'failure':None,'checks':sum(counts.values()),'check_categories':dict(sorted(counts.items())),
          'method':'Independent Python raw-ZIP audit with newly constructed literal contracts; no primary-reader import or execution, no Lean execution, no artifact download, no source/gate/Git mutation.',
          'identities':{'head':HEAD,'branch':BRANCH,'run':RUN,'attempt':ATTEMPT,'workflow':WORKFLOW,'job':JOB,'artifact':ARTIFACT},
          'zip':{'path':str(ZIP),'bytes':ZIP.stat().st_size,'sha256':ZIP_HASH,'members':len(infos),
                 'uncompressed_bytes':sum(x.file_size for x in infos),'indexed_result_files':len(sums),'all_members_crc_and_hash_checked':True},
          'controls':PINS,'runtime':runtime,'trusted_inputs':len(trusted),
          'inventory':{'stock_stages':7,'source_modules':12,'strict_compiler_passes':17,'fresh_kernel_passes':17,
                       'literal_type_examples':21,'named_recursive_axiom_reports':37,'positioned_messages':74,'actual_commands':41},
          'accepted_scope':{'theorem':'E107Group256_8738.closed','type':Q+'.H1','intervals':INTERVALS,'case_count':110,
                            'unconditional':True,'registered_parent_H2_proved':False,'all_990_proved':False,'publication_performed':False},
          'stock_warnings':warnings,'strict_native_warnings':0,
          'axiom_allowlist':sorted(AXIOMS),'stock_reports':stock_reports,'named_reports':named_reports,
          'native_modules':object_rows,'primary_agreement':{'reader':reader_pin,'files':primary_files,'checks':4148},
          'source_credit':'All original certificate and registered-parent authors retain credit, including W9061580/W9061629, b95b, 92ea, a639, 3823, 7759, l8f5, n2xr; peer Root repair remains owned by 8f15. This session supplied namespace wrappers, exact composition and authentication.',
          'limitations':['The other quadrant premises and the registered parent remain outside the authenticated 110-case scope.',
                         'Seven genuine stock checks retain one nonfatal duplicate-module-docstring warning each; no stock warning was suppressed or reclassified.',
                         'Stock check.sh appends its standard OMAReductions library configuration to the original lakefile. This exact append is authenticated; strict native compilations separately disable autoImplicit and relaxedAutoImplicit.',
                         'This secondary review authenticates recorded hosted execution and objects; it does not rerun Lean or the primary authenticator.'],
          'review_script':fp(Path(__file__).read_bytes()),
          'live_api_files':{str(x.relative_to(OUT)):fp(x.read_bytes()) for x in sorted((OUT/'live-api').glob('*.json'))},
        }
        (OUT/'review.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        (OUT/'zip-member-hashes.json').write_text(json.dumps(entries,indent=2,sort_keys=True)+'\n')
        print(json.dumps({'complete':True,'checks':result['checks'],'review':fp((OUT/'review.json').read_bytes()),
                          'inventory':result['inventory'],'stock_warning_count':len(warnings)},sort_keys=True))

if __name__=='__main__': main()
