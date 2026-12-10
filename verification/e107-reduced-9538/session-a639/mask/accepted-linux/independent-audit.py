"""Authenticate the exact E107 Lean artifact and recompute its source, stream and object digests."""
import argparse, hashlib, io, json, re, zipfile
from pathlib import Path, PurePosixPath

def sha(b):
    return hashlib.sha256(b).hexdigest()

def git(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def require(ok, why):
    if not ok: raise ValueError(why)

def approved(name, msg, doc):
    report=msg.strip()
    if report=="'"+name+"' does not depend on any axioms":
        deps=[]
    else:
        match=re.fullmatch(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",report)
        require(match,'malformed axiom record')
        deps=sorted(item.strip() for item in match[1].split(',') if item.strip())
    require(set(deps)<={"Quot.sound","propext","Classical.choice"} and
            deps==doc['axioms'] and report==doc['report'],'unapproved or misbound axioms '+name)

def verify(archive, expected_size, expected_sha256):
    require(len(archive)==expected_size and sha(archive)==expected_sha256,'archive identity')
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        names=[n for n in z.namelist() if not n.endswith('/')]
        require(len(names)==len(set(names)) and all('..' not in n.split('/') and not n.startswith('/') for n in names),'unsafe or duplicate entry')
        files={n:z.read(n) for n in names}
    members={n:dict(sha256=sha(b),bytes=len(b),git_blob=git(b)) for n,b in sorted(files.items())}
    rows=[sha(b)+'  '+n for n,b in files.items() if n!='SHA256SUMS']
    require(sorted(files['SHA256SUMS'].decode().splitlines())==sorted(rows),'SHA256SUMS')
    rec=json.loads(files['receipt.json'])
    q=json.loads(files['request.json'])
    require(rec['state']=='accepted' and not rec['registered_problem_solved'] and not rec['official_checker_run'],'scope')
    require(rec['source_commit']=='536994b74b97e81db8b102fe9384bad99d4284c3' and rec['source_tree']=='dab91acef8273d5871f07737da5b414745388d78','immutable head')
    require(rec['source_checkpoint']==q['source_checkpoint']=='6e28d313f4ede97ddd1762a24fd16005851df922' and
            rec['foundation_checkpoint']==q['foundation_checkpoint']=='ddec13d33805301c9c8eb07ee3b8b56e9f60dc1f','source pin')
    require(git(files['runner.py'])==rec['harness_git_blob']=='62787a830c2a58160d939c026e1bee0e62ee996b','runner binding')
    require(sha(files['runner.py'])==rec['harness_sha256'] and
            git(files['request.json'])=='1b7a03366c32abac7f78269e35b8fa31ca667e45' and sha(files['request.json'])==rec['request_sha256'],'manifest')
    require(rec['kind']=='e107_mask' and rec['session']==q['session']=='sess-20261210-0037-a639','session')
    require('version 4.33.1,' in rec['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in rec['lean_version'],'toolchain')
    require(rec['release_sha256']=='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' and
            b': OK' in files['toolchain-archive-check.log'],'release digest')
    native={PurePosixPath(x.split()[1]).name:x.split()[0] for x in files['native-binaries.sha256'].decode().splitlines()}
    require(native['lean']==rec['lean_binary_sha256'] and native['leanchecker']==rec['leanchecker_binary_sha256'],'binary digest')
    require(rec['indices']==q['indices']==[13,21,22,25,26],'index set')
    require(rec['contract']['statement']=='∀ i ∈ ([13, 21, 22, 25, 26] : List Nat), E107Copy91.Refuted i','exact contract')
    require(rec['lean_version']==files['lean-version.txt'].decode().strip(),'version file')
    modules=['ChunkCore']+['Block'+str(i) for i in range(49)]+['Symbolic','Bridge','BoundCore','CopyCore']+["E107MaskCutA639","E107MaskSampleA639"]
    target=modules[-1]
    contract=target+'Contract'
    audit=target+'Audit'
    checks=rec['commands']
    steps={c['label']:c for c in checks}
    require(len(steps)==len(checks)==63+len(modules),'command count')
    head=rec['source_commit']+':verification/e107-reduced-9538/session-a639/mask/'
    setup={'source-commit':['git','rev-parse','HEAD'], 'source-tree':['git','rev-parse','HEAD^{tree}'],
           'pin-request.json':['git','rev-parse',head+'request.json'], 'pin-runner.py':['git','rev-parse',head+'runner.py'],
           'lean-version':['/home/runner/work/_temp/lean-4.33.1-linux/bin/lean','--version'],
           'source-index':['git','ls-tree','-r','--full-tree','HEAD','--']+[s['path'] for s in q['sources']]}
    require(all(steps[n]['command']==v for n,v in setup.items()),'setup commands')
    order=list(setup)
    for i,name in enumerate(modules):
        order.append('compile-'+name)
        if i<54: order.append('replay-'+name)
    require(list(steps)==order+['compile-'+contract,'compile-'+audit,'complete-fresh-kernel'],'command order')
    for name,c in steps.items():
        require(c['exit_code']==0,'exit code '+name)
        for k in ('stdout','stderr'):
            require(c[k]=='streams/'+name+'.'+k and sha(files[c[k]])==c[k+'_sha256'],'stream digest '+name)
        require(not files[c['stderr']],'unexpected stderr')
    def output(label):
        return files[steps[label]['stdout']].decode().strip()
    require(output('source-commit')==rec['source_commit'] and output('source-tree')==rec['source_tree'],'raw head')
    require(output('pin-runner.py')==git(files['runner.py']) and output('pin-request.json')==git(files['request.json']),'raw pins')
    require(output('lean-version')==rec['lean_version'],'version stdout')
    tracked={l.split('\t',1)[1]:l.split()[2] for l in output('source-index').splitlines()}
    flags=['--root=.','-j1','-s65536','-M3500','-DElab.async=false','-DwarningAsError=true','--json']
    binders=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    require(rec['compiler_flags']==flags and rec['new_flags']==binders,'compile options')
    def compile_msgs(module, new):
        key='compile-'+module
        cmd=steps[key]['command']
        require(PurePosixPath(cmd[0]).name=='lean' and cmd[1:]==flags+(binders if new else [])+['-o',module+'.olean',module+'.lean'],'command '+key)
        messages=[json.loads(x) for x in output(key).splitlines() if x.strip()]
        require(all(x['fileName']==module+'.lean' and x['severity']=='information' and x['pos']['column']==0 for x in messages),'output '+module)
        return sorted(messages,key=lambda x:x['pos']['line'])
    require([z['module'] for z in rec['sources']]==modules and len(q['sources'])==len(modules),'module order')
    graph={}
    inline=[]
    for i,(src,want) in enumerate(zip(rec['sources'],q['sources'])):
        require(all(src[k]==v for k,v in want.items()),'source request mismatch')
        name=modules[i]
        path=src['staged_path']
        b=files['project/'+path]
        require(path==name+'.lean' and len(b)==src['bytes'] and sha(b)==src['sha256'] and
                git(b)==src['git_blob']==tracked[src['path']],'source '+name)
        require(src['state']=='accepted_in_fresh_contract_closure' and sha(files['project/'+name+'.olean'])==src['olean_sha256'],'object '+name)
        imports=re.findall(r'(?m)^[ \t]*import[ \t]+([\w.]+)[ \t]*$',b.decode())
        require(imports==src['imports'] and all(m=='Init' or m in graph for m in imports),'order '+name)
        graph[name]=imports
        msgs=compile_msgs(name,i>=54)
        require(len(msgs)==len(src['inline_reports']),'diagnostic count')
        for msg,decl in zip(msgs,src['inline_reports']):
            require(b.decode().splitlines()[msg['pos']['line']-1].startswith('#print axioms '),'report site')
            approved(decl,msg['data'],rec['inline_reports'][decl])
            inline.append(decl)
        if i<54:
            key='replay-'+name
            cmd=steps[key]['command']
            require(PurePosixPath(cmd[0]).name=='leanchecker' and cmd[1:]==['-v',name] and
                    output(key)=='replaying '+name and src['ordinary_replay']=='passed','ordinary '+name)
    reached=set()
    pending=[target]
    while pending:
        name=pending.pop()
        if name=='Init' or name in reached: continue
        reached.add(name)
        pending+=graph[name]
    require(reached==set(modules) and sorted(reached)==rec['reachable_source_modules'],'reachability')
    require(set(inline)==set(rec['inline_reports']) and len(set(inline))==len(inline)==52,'inline names')
    require(sha(files['project/'+contract+'.lean'])==rec['contract']['source_sha256']==q['contract_sha256']=='c9454109ce57357cb2e7eecb03fc9fbb11545fb4dc2fe8b8e7712e8df41b9c16','contract identity')
    require(rec['contract']['state']=='accepted' and sha(files['project/'+contract+'.olean'])==rec['contract']['olean_sha256'],'contract object')
    require(not compile_msgs(contract,True),'contract output')
    reports=compile_msgs(audit,True)
    auditlines=files['project/'+audit+'.lean'].decode().splitlines()
    names=q['audit_names']
    require(names==rec['audit_names']==list(rec['named_axioms']) and len(reports)==2*len(names),'named coverage')
    require(names==['E107MaskCutA639.finalize','E107MaskSampleA639.refuted','E107MaskSampleA639Contract.refuted'],'exact names')
    require(auditlines==['import '+contract,'']+sum([['#check @_root_.'+n,'#print axioms _root_.'+n] for n in names],[]),'audit file')
    types=[' '.join(r['data'].lstrip('@').split()).split(' : ',1)[-1] for r in reports[2::2]]
    require(len(types)==2 and types[0]==types[1] and 'E107Copy91.Refuted' in types[0],'contract and sample types')
    for n,t,v in zip(names,reports[::2],reports[1::2]):
        require(auditlines[t['pos']['line']-1]=='#check @_root_.'+n and auditlines[v['pos']['line']-1]=='#print axioms _root_.'+n,'declaration binding')
        require(t['data']==rec['named_axioms'][n]['type'] and ' '.join(t['data'].lstrip('@').split()).startswith(n+' : '),'type '+n)
        approved(n,v['data'],rec['named_axioms'][n])
    objects={k[8:]:sha(b) for k,b in files.items() if k.startswith('project/') and ('.olean' in k or k.endswith(('.ir','.ilean')))}
    require(objects==rec['compiled_objects'],'object graph')
    require(set(objects)=={n+'.olean' for n in modules+[contract,audit]},'all and only expected objects')
    expect={'native-binaries.sha256','lean-version.txt','toolchain-archive-check.log','receipt.json','request.json','runner.py','SHA256SUMS'}
    expect.update('project/'+n+ext for n in modules+[contract,audit] for ext in ('.lean','.olean'))
    expect.update(c[k] for c in checks for k in ('stdout','stderr'))
    require(set(files)==expect,'archive file list')
    last=checks[-1]
    require(PurePosixPath(last['command'][0]).name=='leanchecker' and last['command'][1:]==['--fresh','--verbose',contract] and
            output('complete-fresh-kernel')=='replaying '+contract+' with --fresh','full fresh kernel')
    summary=dict(source_commit=rec['source_commit'],source_tree=rec['source_tree'],toolchain=rec['lean_version'],contract=rec['contract'],
        archive_sha256=sha(archive),archive_bytes=len(archive),archive_git_blob=git(archive),members_checked=len(members),
        source_modules=len(modules),compiled_objects=len(objects),command_count=len(checks),all_exit_zero=True,
        raw_stream_digests_checked=2*len(checks),ordinary_replays=54,inline_reports=len(inline),named_audits=rec['named_axioms'],
        fresh=last,zip_crcs_checked=True,receipt_sha256=sha(files['receipt.json']),registered_problem_solved=False,official_checker_run=False)
    return summary,members,files

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('archive',type=Path)
    parser.add_argument('--bytes',required=True,type=int)
    parser.add_argument('--sha256',required=True)
    args=parser.parse_args()
    result,_,_=verify(args.archive.read_bytes(),args.bytes,args.sha256)
    print(json.dumps(result,indent=2))
