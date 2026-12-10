"""Independent audit of the exact Sun numerical translated-window application artifact."""
import argparse, hashlib, io, json, os, pathlib, re, zipfile

def require(ok, why):
    if not ok:
        raise ValueError(why)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

PINS = {"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474","plausible":"b7eb3304aeae834b12dda98993a37f6a41f6f0bb","LeanSearchClient":"5f4d51b81cbd3f6b32b156bfad9056621a040404","importGraph":"16f02aa7642864af59f1ff0e384a015994db9118","proofwidgets":"4be2e3d5087eeb272cf5a8853b8f9dd025ef5957","aesop":"3448c0bcc5ce01b2d1546e483ec3620e32df3d0e","Qq":"92c15be17b7caf78c2ad767ec40f89052d908d81","batteries":"4488d40d070b9700d4d5a6aa342f0d40c31b2a2d","Cli":"6130a47896ce867c6a4a55373441e59e565bad0f"}
SOURCE = '694511a4791f9eb2b2ead32ba10be67973a95e21'
SOURCE_TREE = '974c33eebf54103be42d350d2e552db13b501757'
REQUEST_HASH = '1924fd2e1d2407b7951817e5d4cd0155e66c345c129c620b283d7638c6fbb440'
CONTRACT_DIGEST = '4114740b84145866f5d994ac8877087057603ae14ed22457ebfc41b71c9b5b22'
CONTRACT = 'SunSuppliedWindowsA639Contract'
AUDIT = 'SunSuppliedWindowsA639Audit.lean'
FLAGS = ['-j1','-DwarningAsError=true','-DElab.async=false','-DmaxHeartbeats=4000000','-DmaxRecDepth=4096','--json']
BINDERS = ['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
MODULES = ["lemmas.SunDigitPeelingA639","lemmas.SunDigitPeelingCompositionA639","lemmas.SunCoreCapacityA639","lemmas.SunPeelingCertificateA639","SunPeelingCertificateA639","SunCoreAxesA62e","SunCoreCRTA62e","SunCoreMixedCRTA62e","SunCoreLiftA62e","SunCoreDataBridgeA62e","lemmas.SunCoreSurvivorsA639","lemmas.SunPeelingIteration87e9","lemmas.SunPeelingSchedule87e9","SunDigitDecoderA62e","SunDigitDecoderConcreteA62e","SunDigitArithmeticGuardsA62e","SunDigitArithmeticStatesA62e","SunDigitArithmeticBlock00A62e","SunDigitArithmeticBlock05A62e","SunDigitArithmeticBlock10A62e","SunDigitArithmeticBlock15A62e","SunDigitArithmeticBlock20A62e","SunDigitArithmeticBlock25A62e","SunDigitArithmeticDataA62e","lemmas.SunPeelingIntegration87e9","SunDigitArithmeticA62e","lemmas.SunPrimeOrderData062e","lemmas.SunPrimeTableTransportA639","lemmas.SunPrimeOrder062e","lemmas.SunPrimeOrderBridge062e","lemmas.SunPrimeOrderApplication062e","lemmas.SunThreeColumnsA639","lemmas.SunColumnResidualsA639","lemmas.SunFinitePrimeResidualsA639","lemmas.SunFullPeriodA639","lemmas.SunSieveCapacity","lemmas.SunSieveWindows","lemmas.SunParitySieveCell","lemmas.PrimitiveOrderStep","lemmas.SunGlobalOffsetInjection","lemmas.SunParitySieveCount","lemmas.SunRepeatedPeriodsA62e","lemmas.SunWideColumnsA62e","lemmas.SunShiftedSupplyA639","lemmas.SunPrimitiveObstructions","lemmas.SunSharpResidualA639","lemmas.SunSuppliedWindowsA639"]
SOURCE_PATHS = ["lemmas/SunDigitPeelingA639.lean","lemmas/SunDigitPeelingCompositionA639.lean","lemmas/SunCoreCapacityA639.lean","lemmas/SunPeelingCertificateA639.lean","verification/pointwise-representability/session-a639/core-survivors/wrappers/SunPeelingCertificateA639.lean","lemmas/SunCoreAxesA62e.lean","lemmas/SunCoreCRTA62e.lean","lemmas/SunCoreMixedCRTA62e.lean","lemmas/SunCoreLiftA62e.lean","lemmas/SunCoreDataBridgeA62e.lean","lemmas/SunCoreSurvivorsA639.lean","lemmas/SunPeelingIteration87e9.lean","lemmas/SunPeelingSchedule87e9.lean","lemmas/SunDigitDecoderA62e.lean","lemmas/SunDigitDecoderConcreteA62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticGuardsA62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticStatesA62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock00A62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock05A62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock10A62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock15A62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock20A62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticBlock25A62e.lean","verification/pointwise-representability/session-a62e/arithmetic-accepted/SunDigitArithmeticDataA62e.lean","lemmas/SunPeelingIntegration87e9.lean","lemmas/SunDigitArithmeticA62e.lean","lemmas/SunPrimeOrderData062e.lean","lemmas/SunPrimeTableTransportA639.lean","lemmas/SunPrimeOrder062e.lean","lemmas/SunPrimeOrderBridge062e.lean","lemmas/SunPrimeOrderApplication062e.lean","lemmas/SunThreeColumnsA639.lean","lemmas/SunColumnResidualsA639.lean","lemmas/SunFinitePrimeResidualsA639.lean","lemmas/SunFullPeriodA639.lean","lemmas/SunSieveCapacity.lean","lemmas/SunSieveWindows.lean","lemmas/SunParitySieveCell.lean","lemmas/PrimitiveOrderStep.lean","lemmas/SunGlobalOffsetInjection.lean","lemmas/SunParitySieveCount.lean","lemmas/SunRepeatedPeriodsA62e.lean","lemmas/SunWideColumnsA62e.lean","lemmas/SunShiftedSupplyA639.lean","lemmas/SunPrimitiveObstructions.lean","lemmas/SunSharpResidualA639.lean","lemmas/SunSuppliedWindowsA639.lean"]
GIT_BLOBS = ["925148f7370baccb6462eda6c03a0ba145653bdd","2a8d5644bc89394222f6fc45bf3abfc38eca7f77","6051b4aaed6da6dff3dc43c63834c9f6b0984c54","31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f","011223b1eb4f5e8d8f1953785924dd1857d566ed","f7682e81dbb7d63da868da1e4e123f845f0818cf","ad336c70851a004727a4dbad749517d72187e16f","ffad615fb150539138ec6bfd53eee0de1759b74b","174d25b2e6d0d5ed0aa4d2fe65cd6b38250d72ae","bca362e59235e537ee3ebda3cacdbd055290b382","ff34714f10366d619a70e8034de4ef64ca12eb01","da99df8737351012fa712fe91e5dd9c8e77e5d38","45d922f6624fdc180be15b4edda7c27d6bc4bd22","dda9ae4a3d6255bca1f11571800087def906a071","b9a6a2fa1bc99dcf8e3a5ec17928ab21c7ab3e2b","d18dd9a3d23f3f0017f758c53963eab769462e5b","fc6bd90d69a6cff0c8fc9f38393f8abea41606bf","0d92651fd7538a943ac3ad0595f2bffa4aec811c","7dcf11eaddc999c4b26b79ef905b2de6754313c4","28a2c60f59e8aa8e8ca457c3f14e04f240ef521a","6fab888cd1e782a8bdc4a3cdcbe3e49e5e8d580f","a26337873d2583e9189c28fe69bbd5ea44979b11","89f92561f3f18e72de14a8f5f45f0be431f93186","b9affbbd9bbd01a2739cfd0fcf2a12fb88455247","5ee70c1dec61a618da41c01d2226855bed9776fd","310faee71e2fbc7cc520513837dfb358edee5799","dcd4e5f6c2aaace4c4afd55d47598cde20c3def4","30ceb858e9a5cac7239f00288d944b02322ef55e","cb0329c9e6f483493c6dd2351eadaa1282d1dd12","4e5e2ada5971eca9ea29414ef3f0b567a2e8720b","19b46c56066f4934e7cd3e4648457f7eabf3978c","94583576b3ab80f5ae834238effc0b4e64af036f","2c642b97fd8bc3b54511372d00d9cdff508f06dd","76adb7199a31e6a30c85dace8d315b99d2b84d35","c89c72c6e8a88aabac0194c6d80fcd1fcda37838","d5a2a454b078aca56f7edc769b929923babef51f","d4e0c251e8e6bee833b93343e5ede42f9a966523","f7424bccfea611ed001d7f9fcb81f791bae848fd","fe959b326443952305311bcb8e18db9ff9e98589","6ed20806de1fd8fb9180163f104589c9045148ea","cfd74f3439ee47f6d2251f5c50b3e8ff667cfd6f","49451bf928f983fbb6e5105267e46049ac5a09b5","c563b82ec0b7e38328ecfa90ca81ab0a71834cd2","337dd3ef24e37f7b796b89123ca944fdfae81733","bbef6f6f9396bf0daa1b6ef6e955a0c2b0590586","49552de269844efd2668a9a0b9ee0bae6e12ba30","1e71e1f9fbe6f941353d7b9a3ec7b6e0a70b70cd"]
EXPECTED_TABLE = 'f36a72842f39d139d1b9e34d32cc31282b3f86a9a2e8fbf9d93728acf89f3e23'

def audit(data, digest, size):
    require(len(data) == size and sha(data) == digest, 'artifact size or SHA256')
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        names = [n for n in z.namelist() if not n.endswith('/')]
        require(len(names)==len(set(names)), 'duplicate ZIP member')
        require(all(not n.startswith('/') and '..' not in n.split('/') for n in names), 'unsafe path')
        contents = {n:z.read(n) for n in names}
    raw = contents
    members = {n:dict(bytes=len(b), sha256=sha(b), git_blob=blob(b)) for n,b in sorted(raw.items())}
    sums = raw['SHA256SUMS'].decode().splitlines()
    expected = [sha(b)+'  '+n for n,b in raw.items() if n!='SHA256SUMS']
    require(sorted(sums)==sorted(expected),'artifact SHA256SUMS coverage')
    r = json.loads(raw['receipt.json'])
    q = json.loads(raw['request.json'])
    require(r['state']=='accepted','receipt did not accept')
    require(r['source_commit']==SOURCE and r['source_tree']==SOURCE_TREE, 'commit/tree')
    require(r['session']==q['session']=='sess-20261210-0037-a639','session')
    require(r['source_checkpoint']==q['source_checkpoint']=='3df21a1730dba373967872766b35877221d475f0','checkpoint')
    require(all(r[k] is False for k in ['official_checker_run','registered_problem_solved','external_verifier']), 'scope')
    require(sha(raw['request.json'])==r['request_sha256']==REQUEST_HASH, 'request hash')
    require(raw['committed-request.stdout']==raw['request.json'], 'committed request')
    require(blob(raw['committed-harness.stdout'])==r['harness_git_blob']=='caa1603c9cec4be285e5e6818ce06b3eb240aa0f', 'harness hash')
    require(sha(raw['committed-harness.stdout'])==r['harness_sha256'],'runner digest')
    require(raw['source-commit.stdout'].decode().strip()==SOURCE and raw['source-tree.stdout'].decode().strip()==SOURCE_TREE, 'raw Git outputs')
    runtime = r['runtime']
    require(runtime['formal']==q['formal']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53','Formal Conjectures pin')
    require(runtime['mathlib']==q['mathlib']==PINS['mathlib'],'Mathlib pin')
    require(runtime['package_pins']==PINS,'dependency pins')
    require(runtime['manifest_sha256']=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9','lake manifest')
    require(raw['formal-commit.stdout'].decode().strip()==runtime['formal'],'formal output')
    for key,value in PINS.items():
        require(raw['package-'+key+'.stdout'].decode().strip()==value,'pinned '+key)
    require('version 4.33.1,' in runtime['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in runtime['lean_version'],'Lean version')
    require(raw['lean-version.stdout'].decode().strip()==runtime['lean_version'],'Lean output')
    require(runtime['lean_release_sha256']=='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235','release hash')
    native = {pathlib.PurePosixPath(line.split()[-1]).name:line.split()[0] for line in raw['native-binaries.sha256'].decode().splitlines()}
    require(native['lean']==runtime['lean_binary_sha256'] and native['leanchecker']==runtime['leanchecker_binary_sha256'],'native executables')
    require(raw['mathlib-cache.exit'].strip()==b'0' and b': OK' in raw['toolchain-archive-check.log'],'toolchain/cache')
    commands = {c['stdout'].removesuffix('.stdout'):c for c in r['commands']}
    require(len(commands)==len(r['commands'])==112,'unexpected command census')
    require(len(set(GIT_BLOBS))==len(SOURCE_PATHS)==47,'source identity count')
    require(r['kind']=='sun_supplied_windows','receipt kind')
    for key,c in commands.items():
        require(c['exit_code']==0, 'failed '+key)
        for side in ['stdout','stderr']:
            require(c[side]==key+'.'+side and sha(raw[c[side]])==c[side+'_sha256'], 'stream mismatch '+key)
    require(r['compiler_flags']==FLAGS and r['windows_additional_flags']==BINDERS,'compiler options')
    def compile_output(label,path,extras=()):
        c=commands[label]
        args=c['command']
        require(pathlib.PurePosixPath(args[0]).name=='lean' and args[1:-2]==FLAGS+list(extras)+['--root=.','-o'], 'compiler args '+label)
        obj=path.removesuffix('.lean')+'.olean'
        require(args[-2].endswith('/'+obj) and args[-1]==path, 'object path '+label)
        require('project/'+obj in raw,'missing object '+obj)
        messages=[json.loads(line) for line in raw[c['stdout']].splitlines() if line.strip()]
        require(all(m['severity']=='information' for m in messages),'compiler diagnostic '+label)
        require(not raw[c['stderr']],'nonempty compiler stderr '+label)
        return messages
    require(len(r['sources'])==len(q['sources'])==47,'source count')
    require(r['reachable_source_modules']==sorted(MODULES),'source reachability')
    totals, tables, inline, graph = [], [], {}, {}
    for idx,(s,req) in enumerate(zip(r['sources'],q['sources']),1):
        require(all(s[k]==v for k,v in req.items()), 'request binding '+str(idx))
        path=s['staged_path']
        require(s['module']==MODULES[idx-1] and s['path']==SOURCE_PATHS[idx-1] and path==s['module'].replace('.','/')+'.lean','module path')
        b=raw['project/'+path]
        require(b==raw['committed-source-'+str(idx)+'.stdout'],'source bytes')
        require(len(b)==s['bytes'] and sha(b)==s['sha256'] and blob(b)==s['git_blob']==GIT_BLOBS[idx-1], 'source hash')
        require(s['state']=='accepted_in_fresh_contract_closure' and s['compile']=='passed','module verdict')
        code=re.sub(r'/-(?s:.*?)-/|--[^\n]*',' ',b.decode())
        public=[s['namespace']+'.'+name for name in re.findall(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|protected)\s+)?(?:theorem|lemma)\s+([\w']+)",code)]
        private=[s['namespace']+'.'+name for name in re.findall(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*private\s+(?:theorem|lemma)\s+([\w']+)",code)]
        require(public==s['public_theorems'] and private==s['private_theorems'],'census '+path)
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b',code),'forbidden token')
        require(re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',code)==s['imports'],'source imports '+path)
        graph[s['module']]=set(s['imports']).intersection(MODULES)
        require(graph[s['module']]<=set(MODULES[:idx-1]),'bad import order')
        if idx in (4,27):
            block=re.search(r'\bdef rows\s*:[^=]*=\s*\[([^\]]*)\]',code)[1]
            pairs=[[int(x),int(y)] for x,y in re.findall(r'\((\d+),\s*(\d+)\)',block)]
            require(len(pairs)==575 and sha(json.dumps(pairs,separators=(',',':')).encode())==EXPECTED_TABLE,'literal table')
            tables.append(pairs)
        msgs=compile_output('compile-'+str(idx),path,BINDERS if idx in (11,28,32,33,34,35,44,46,47) else [])
        require(len(msgs)=={29:7,30:7,31:4,36:1,37:2,40:3}.get(idx,0),'incorrect inline count')
        for m in msgs:
            line=m['pos']['line']
            src=b.decode().splitlines()[line-1]
            require(m['pos']['column']==0 and m['fileName']==path and src.startswith('#print axioms '),'inline position')
            token=src.split()[-1]
            name=token if '.' in token else s['namespace']+'.'+token
            key=s['module']+':'+str(line)
            require(key not in inline and (name in public or idx==37 and name=='SunSieveWindows.escape_window'),'inline name')
            normalized=' '.join(m['data'].split())
            normalized=normalized.replace("'"+token+"'","'"+name+"'",1)
            inline[key]=dict(name=name,report=normalized)
            require(normalized==' '.join(r['named_axioms'][name]['report'].split()),'inline mismatch')
        totals.append((len(public),len(private)))
        for fname,h in s['objects'].items():
            require(sha(raw['project/'+fname])==h and h==r['compiled_objects'][fname],'module object')
    queue=[MODULES[-1]]
    reached=set()
    while queue:
        mod=queue.pop()
        if mod in reached: continue
        reached.add(mod)
        queue.extend(graph[mod])
    require(reached==set(MODULES),'module closure')
    require(len(inline)==24 and len(set(z["name"] for z in inline.values()))==23 and inline==r['inline_reports'],'inline reports')
    require(totals==[(9,2),(9,3),(14,3),(15,29),(0,0),(17,0),(13,0),(8,0),(8,0),(7,0),(3,5),(31,0),(24,3),(12,0),(8,0),(5,0),(0,0),(5,0),(5,0),(5,0),(5,0),(5,0),(4,0),(2,1),(15,1),(11,0),(4,602),(3,0),(7,0),(7,0),(4,0),(6,2),(4,4),(2,1),(2,1),(1,12),(1,1),(2,1),(3,3),(3,3),(3,4),(8,0),(6,0),(3,1),(2,2),(3,4),(4,2)] and len(tables)==2 and tables[0]==tables[1],'theorem totals or literal table comparison')
    converted=[]
    for prime in range(7,9240,4):
        if any(prime%d==0 for d in range(3,int(prime**0.5)+1,2)):
            continue
        residue, order=9%prime,1
        while residue!=1 and order<prime:
            residue=(residue*9)%prime
            order+=1
        require(residue==1,'independent order calculation')
        converted.append([prime,order])
    require(converted==tables[0],'independent table comparison')
    contract=r['contract']
    require(contract['module']==CONTRACT and contract['state']=='accepted','contract status')
    require(sha(raw['project/'+CONTRACT+'.lean'])==contract['source_sha256']==q['contract_sha256']==CONTRACT_DIGEST,'contract hash')
    require(sha(raw['project/'+CONTRACT+'.olean'])==contract['olean_sha256'],'contract object')
    compile_output('exact-contract-compile',CONTRACT+'.lean',BINDERS)
    objects={n[8:]:sha(b) for n,b in raw.items() if n.startswith('project/') and ('.olean' in n or n.endswith(('.ilean','.ir')))}
    require(objects==r['compiled_objects'],'all objects')
    audited=[name for s in q['sources'] for name in s['public_theorems']]+[CONTRACT+'.'+n for n in ['counted','triple','wide','many_obstructions']]
    require(audited==q['audit_names']==r['audit_names']==list(r['named_axioms']) and len(set(audited))==322,'named audit coverage')
    lines=raw['project/'+AUDIT].decode().splitlines()
    messages=compile_output('named-theorem-audit',AUDIT,BINDERS)
    require(len(messages)==644,'named output count')
    seen=set()
    for msg in messages:
        line=msg['pos']['line']
        require(line not in seen and msg['pos']['column']==0 and msg['fileName'].endswith(AUDIT),'message location')
        seen.add(line)
        decl=lines[line-1]
        name=decl.split('_root_.')[-1]
        require(name in audited,'audit name')
        actual=msg['data']
        item=r['named_axioms'][name]
        if decl=='#check @_root_.'+name:
            require(actual==item['type'] and actual.split(' :',1)[0].lstrip('@')==name,'type report')
        else:
            require(decl=='#print axioms _root_.'+name and actual.strip()==item['report'],'axiom report')
            if actual.strip()=="'"+name+"' does not depend on any axioms":
                axioms=[]
            else:
                match=re.fullmatch(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",actual.strip())
                require(match,'axiom output format')
                axioms=sorted(v.strip() for v in match[1].split(',') if v.strip())
            require(axioms==item['axioms'] and set(axioms)<={'propext','Classical.choice','Quot.sound'},'prohibited axiom')
    kernel=commands['complete-closure-fresh-kernel']
    require(kernel==r['commands'][-1] and pathlib.PurePosixPath(kernel['command'][0]).name=='leanchecker','kernel executable')
    require(kernel['command'][1:]==['--fresh','--verbose',CONTRACT],'kernel arguments')
    require('replaying '+CONTRACT+' with --fresh' in raw[kernel['stdout']].decode() and not raw[kernel['stderr']],'kernel marker')
    summary=dict(source_commit=SOURCE,source_tree=SOURCE_TREE,source_blobs=GIT_BLOBS,source_modules=MODULES,
        artifact_sha256=digest,artifact_bytes=len(data),artifact_git_blob=blob(data),zip_members=len(members),
        sha256sums_complete=True,member_crcs_checked=True,all_raw_command_streams_verified=True,
        receipt_sha256=sha(raw['receipt.json']),receipt_git_blob=blob(raw['receipt.json']),
        public_source_theorems=318,private_source_theorems=690,inline_reports_verified=len(inline),contracts=contract['theorems'],
        approved_named_type_axiom_pairs=len(audited),verified_project_objects=len(objects),
        rows=575,distinct_moduli=len(set(y for x,y in converted)),ordered_pair_sha256=EXPECTED_TABLE,
        independent_prime_and_minimal_order_check=True,runtime=runtime,command_count=len(commands),
        all_commands_exit_zero=True,full_fresh_replay=kernel['command'],external_verifier=False,
        registered_problem_solved=False,official_checker_run=False,
        commands=[dict(label=key,exit_code=c['exit_code'],seconds=c['seconds']) for key,c in commands.items()])
    return summary,members,contents

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('archive',type=pathlib.Path)
    parser.add_argument('--sha256',required=True)
    parser.add_argument('--bytes',type=int,required=True)
    args=parser.parse_args()
    summary,members,_=audit(args.archive.read_bytes(),args.sha256,args.bytes)
    print(json.dumps(summary,indent=2))
