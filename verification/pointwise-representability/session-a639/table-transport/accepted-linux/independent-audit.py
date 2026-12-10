"""Independent audit of the exact Sun prime-table transport artifact."""
import argparse, hashlib, io, json, os, pathlib, re, zipfile

def require(ok, why):
    if not ok:
        raise ValueError(why)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

PINS = {"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474","plausible":"b7eb3304aeae834b12dda98993a37f6a41f6f0bb","LeanSearchClient":"5f4d51b81cbd3f6b32b156bfad9056621a040404","importGraph":"16f02aa7642864af59f1ff0e384a015994db9118","proofwidgets":"4be2e3d5087eeb272cf5a8853b8f9dd025ef5957","aesop":"3448c0bcc5ce01b2d1546e483ec3620e32df3d0e","Qq":"92c15be17b7caf78c2ad767ec40f89052d908d81","batteries":"4488d40d070b9700d4d5a6aa342f0d40c31b2a2d","Cli":"6130a47896ce867c6a4a55373441e59e565bad0f"}
SOURCE = 'ce2a90f8e932f900125e5394dc3395c4ae4e6cbf'
SOURCE_TREE = 'c1e18d170622d6d5b67e207eb03fc59e78055c99'
REQUEST_HASH = '07e208fab5c6c811b0bad8ccf75f719fc628b4498b5b5009ff37e84ace929f83'
CONTRACT_DIGEST = '3efe1e87e0632556c2bceb8e8aa035ad33288208e7636f1ab831ba776fafb49e'
CONTRACT = 'SunPrimeTableTransportA639Contract'
AUDIT = 'SunPrimeTableTransportA639Audit.lean'
FLAGS = ['-j1','-DwarningAsError=true','-DElab.async=false','-DmaxHeartbeats=4000000','-DmaxRecDepth=4096','--json']
BINDERS = ['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
MODULES = ['lemmas.SunPeelingCertificateA639','lemmas.SunPrimeOrderData062e','lemmas.SunPrimeTableTransportA639']
GIT_BLOBS = ['31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f','dcd4e5f6c2aaace4c4afd55d47598cde20c3def4','30ceb858e9a5cac7239f00288d944b02322ef55e']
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
    require(r['source_checkpoint']==q['source_checkpoint']=='c60118feece4640a207a4b502596449fe76670ba','checkpoint')
    require(all(r[k] is False for k in ['official_checker_run','registered_problem_solved','external_verifier']), 'scope')
    require(sha(raw['request.json'])==r['request_sha256']==REQUEST_HASH, 'request hash')
    require(raw['committed-request.stdout']==raw['request.json'], 'committed request')
    require(blob(raw['committed-harness.stdout'])==r['harness_git_blob']=='da5653cb571f5bd6492abccf2c6b6ff1d7ed0740', 'harness hash')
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
    require(len(commands)==len(r['commands']),'duplicate command')
    for key,c in commands.items():
        require(c['exit_code']==0, 'failed '+key)
        for side in ['stdout','stderr']:
            require(c[side]==key+'.'+side and sha(raw[c[side]])==c[side+'_sha256'], 'stream mismatch '+key)
    require(r['compiler_flags']==FLAGS and r['transport_additional_flags']==BINDERS,'compiler options')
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
    require(len(r['sources'])==len(q['sources'])==3,'source count')
    require(r['reachable_source_modules']==sorted(MODULES),'source reachability')
    totals, tables = [], []
    for idx,(s,req) in enumerate(zip(r['sources'],q['sources']),1):
        require(all(s[k]==v for k,v in req.items()), 'request binding '+str(idx))
        path=s['staged_path']
        require(s['module']==MODULES[idx-1] and path==s['path']==s['module'].replace('.','/')+'.lean','module path')
        b=raw['project/'+path]
        require(b==raw['committed-source-'+str(idx)+'.stdout'],'source bytes')
        require(len(b)==s['bytes'] and sha(b)==s['sha256'] and blob(b)==s['git_blob']==GIT_BLOBS[idx-1], 'source hash')
        require(s['state']=='accepted_in_fresh_contract_closure' and s['compile']=='passed','module verdict')
        code=re.sub(r'/-(?s:.*?)-/|--[^\n]*',' ',b.decode())
        public=[s['namespace']+'.'+name for name in re.findall(r"(?m)^\s*theorem\s+([\w']+)",code)]
        private=[s['namespace']+'.'+name for name in re.findall(r"(?m)^\s*private\s+theorem\s+([\w']+)",code)]
        require(public==s['public_theorems'] and private==s['private_theorems'],'census')
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b',code),'forbidden token')
        require(re.findall(r'(?m)^\s*import\s+([\w.]+)',code)==s['imports'],'source imports')
        if idx==3:
            require(s['imports']==MODULES[:2],'final closure')
        else:
            block=re.search(r'\bdef rows\s*:[^=]*=\s*\[([^\]]*)\]',code)[1]
            pairs=[[int(x),int(y)] for x,y in re.findall(r'\((\d+),\s*(\d+)\)',block)]
            require(len(pairs)==575 and sha(json.dumps(pairs,separators=(',',':')).encode())==EXPECTED_TABLE,'literal table')
            tables.append(pairs)
        compile_output('compile-'+str(idx),path,BINDERS if idx==3 else [])
        totals.append((len(public),len(private)))
        for fname,h in s['objects'].items():
            require(sha(raw['project/'+fname])==h and h==r['compiled_objects'][fname],'module object')
    require(totals==[(15,29),(4,602),(3,0)] and tables[0]==tables[1],'theorem totals or table identity')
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
    audited=[name for s in q['sources'] for name in s['public_theorems']]+[CONTRACT+'.'+n for n in ['rows_eq','mem_rows_iff','avoids_rows_iff']]
    require(audited==q['audit_names']==r['audit_names']==list(r['named_axioms']) and len(set(audited))==25,'named audit coverage')
    lines=raw['project/'+AUDIT].decode().splitlines()
    messages=compile_output('named-theorem-audit',AUDIT,BINDERS)
    require(len(messages)==50,'named output count')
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
        public_source_theorems=22,private_source_theorems=631,contracts=contract['theorems'],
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
