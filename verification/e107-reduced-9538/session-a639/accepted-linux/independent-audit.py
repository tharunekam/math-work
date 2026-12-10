"""Verify the original E107 bounded projection run, without importing its code."""
from pathlib import Path
import hashlib,json,re,sys,zipfile
if not __debug__: raise SystemExit('enable Python assertions')
TARGET='E107Bounded373A639'
CONTRACT=TARGET+'Contract'
AUDIT=TARGET+'Audit'
MODULES=['ChunkCore']+['Block'+str(i) for i in range(49)]+['Symbolic','Bridge','BoundCore','CopyCore',TARGET]
ALLOW={'propext','Classical.choice','Quot.sound'}
FLAGS=['--root=.','-j1','-s65536','-M3500','-DElab.async=false','-DwarningAsError=true','--json']
BINDERS=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def reports(name,data):
    text=data.strip()
    if text=="'"+name+"' does not depend on any axioms": return []
    m=re.fullmatch(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",text)
    assert m, name
    ax=sorted(v.strip() for v in m[1].split(',') if v.strip())
    assert set(ax)<=ALLOW
    return ax
def verify(path,digest,size):
    assert path.stat().st_size==size and sha(path.read_bytes())==digest
    z=zipfile.ZipFile(path)
    names=[i.filename for i in z.infolist() if not i.is_dir()]
    assert z.testzip() is None and len(names)==len(set(names))
    assert not any(n.startswith('/') or '..' in Path(n).parts for n in names)
    hashes={n:sha(z.read(n)) for n in names}
    sums={s[66:]:s[:64] for s in z.read('SHA256SUMS').decode().splitlines() if s}
    assert sums=={k:v for k,v in hashes.items() if k!='SHA256SUMS'}
    r=json.loads(z.read('receipt.json'))
    q=json.loads(z.read('request.json'))
    assert r['state']=='accepted' and r['kind']=='e107_bounded_373' and r['index']==373
    assert r['source_commit']=='05b367b79c07455e1c0ee8c7143c1a927686b624'
    assert r['source_tree']=='24e999c7c83269b63bccca5e2892d76684a1afed'
    assert r['session']==q['session']=='sess-20261210-0037-a639'
    assert r['source_checkpoint']==q['source_checkpoint']=='96507dd9e800626cf7950a2bfe23185f2ffe3b61'
    assert r['foundation_checkpoint']==q['foundation_checkpoint']=='ddec13d33805301c9c8eb07ee3b8b56e9f60dc1f'
    assert not any((r['official_checker_run'],r['external_verifier'],r['registered_problem_solved'],q['registered_problem_solved']))
    assert r['release_sha256']=='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
    assert r['request_sha256']==hashes['request.json']=='29e052bf027b6173480e60dd1b9865e49cdc7877b6d8c09d4af7cd49e2785062'
    assert r['harness_sha256']==hashes['runner.py']
    assert blob(z.read('runner.py'))==r['harness_git_blob']=='6079464469dc4e1f93a3e06ddea93fbd4f5c4448'
    assert blob(z.read('request.json'))=='3c2d4132d334b7f2f349f581534a888f214e5f80'
    assert r['compiler_flags']==FLAGS and r['new_flags']==BINDERS
    assert len(r['commands'])==118
    commands={c['label']:c for c in r['commands']}
    assert len(commands)==118 and all(c['exit_code']==0 for c in r['commands'])
    for k,c in commands.items():
        for field in ['stdout','stderr']:
            assert c[field]=='streams/'+k+'.'+field
            assert hashes[c[field]]==c[field+'_sha256']
        assert not z.read(c['stderr'])
    def out(k): return z.read(commands[k]['stdout']).decode().strip()
    def args(k): return commands[k]['command']
    assert out('source-commit')==r['source_commit'] and out('source-tree')==r['source_tree']
    assert out('pin-request.json')==blob(z.read('request.json'))
    assert out('pin-runner.py')==r['harness_git_blob']
    assert out('lean-version')==r['lean_version'] and 'version 4.33.1,' in r['lean_version']
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in r['lean_version']
    binaries={Path(s.split()[1]).name:s.split()[0] for s in z.read('native-binaries.sha256').decode().splitlines()}
    assert binaries['lean']==r['lean_binary_sha256'] and binaries['leanchecker']==r['leanchecker_binary_sha256']
    lean=args('lean-version')[0]
    checker=str(Path(lean).with_name('leanchecker'))
    assert args('lean-version')==[lean,'--version']
    assert args('source-commit')==['git','rev-parse','HEAD']
    assert args('source-tree')==['git','rev-parse','HEAD^{tree}']
    for k in ['request.json','runner.py']:
        assert args('pin-'+k)==['git','rev-parse',r['source_commit']+':verification/e107-reduced-9538/session-a639/'+k]
    assert args('source-index')==['git','ls-tree','-r','--full-tree','HEAD','--']+[u['path'] for u in q['sources']]
    tracked={x.split('\t')[1]:x.split()[2] for x in out('source-index').splitlines()}
    assert len(tracked)==55
    assert [s['module'] for s in r['sources']]==[s['module'] for s in q['sources']]==MODULES
    def compile_notes(mod,strict):
        k='compile-'+mod
        assert args(k)==[lean,*FLAGS,*(BINDERS if strict else []),'-o',mod+'.olean',mod+'.lean']
        assert hashes['project/'+mod+'.olean']!=sha(b'')
        messages=[json.loads(l) for l in out(k).splitlines() if l.strip()]
        for msg in messages:
            assert msg['severity']=='information' and msg['fileName']==mod+'.lean' and msg['pos']['column']==0
        return sorted(messages,key=lambda m:m['pos']['line'])

    assert set(binaries)=={'lean','lake','leanchecker'}
    assert z.read('lean-version.txt').decode().strip()==r['lean_version']
    assert z.read('toolchain-archive-check.log').decode().strip().endswith('/lean-4.33.1-linux.tar.zst: OK')
    graph={}
    inline={}
    order=['source-commit','source-tree','pin-request.json','pin-runner.py','lean-version','source-index']
    for idx,(s,expected) in enumerate(zip(r['sources'],q['sources'])):
        mod=s['module']
        assert all(s[k]==v for k,v in expected.items())
        assert s['state']=='accepted_in_fresh_contract_closure' and s['staged_path']==mod+'.lean'
        raw=z.read('project/'+mod+'.lean')
        assert len(raw)==s['bytes'] and sha(raw)==s['sha256']
        assert blob(raw)==s['git_blob']==tracked[s['path']]
        assert s['olean_sha256']==hashes['project/'+mod+'.olean']
        imports=re.findall(r'(?m)^[ \t]*import[ \t]+([A-Za-z0-9_.]+)[ \t]*$',raw.decode())
        assert imports==s['imports'] and all(k=='Init' or k in MODULES[:idx] for k in imports)
        graph[mod]=imports
        notes=compile_notes(mod,mod==TARGET)
        order.append('compile-'+mod)
        assert len(notes)==len(s['inline_reports'])
        lines=raw.decode().splitlines()
        for decl,msg in zip(s['inline_reports'],notes):
            words=lines[msg['pos']['line']-1].strip().split()
            assert words[:2]==['#print','axioms'] and words[-1] in [decl,decl.split('.')[-1]]
            assert decl not in inline
            inline[decl]=dict(axioms=reports(decl,msg['data']), report=msg['data'].strip())
        if mod!=TARGET:
            k='replay-'+mod
            assert s['ordinary_replay']=='passed' and args(k)==[checker,'-v',mod] and out(k)=='replaying '+mod
            order.append(k)
    reach={TARGET}
    for mod in MODULES[::-1]:
        if mod in reach: reach.update(graph[mod])
    assert reach==set(MODULES)|{'Init'} and r['reachable_source_modules']==sorted(MODULES)
    assert inline==r['inline_reports'] and len(inline)==52 and 'E107Copy91.certified' in inline
    assert 'OMA.E107CompactProof.packedRows_eq' in inline
    assert not compile_notes(CONTRACT,True)
    assert q['contract_sha256']==hashes['project/'+CONTRACT+'.lean']
    assert r['contract']==dict(module=CONTRACT,source_sha256=q['contract_sha256'],
        olean_sha256=hashes['project/'+CONTRACT+'.olean'],statement='E107Copy91.Refuted 373',state='accepted')
    c=z.read('project/'+CONTRACT+'.lean').decode()
    assert c.startswith('import '+TARGET+'\n') and 'theorem refuted : E107Copy91.Refuted 373 :=\n  '+TARGET+'.refuted\n' in c
    names_checked=[TARGET+'.refuted',CONTRACT+'.refuted']
    assert q['audit_names']==r['audit_names']==list(r['named_axioms'])==names_checked
    notes=compile_notes(AUDIT,True)
    assert [m['pos']['line'] for m in notes]==[3,4,5,6]
    lines=['import '+CONTRACT,'']
    for idx,name in enumerate(names_checked):
        lines+=['#check @_root_.'+name,'#print axioms _root_.'+name]
        typ,rep=[m['data'] for m in notes[2*idx:2*idx+2]]
        assert ' '.join(typ.lstrip('@').split())==name+' : E107Copy91.Refuted 373'
        assert r['named_axioms'][name]==dict(type=typ,report=rep.strip(),axioms=reports(name,rep))
    assert z.read('project/'+AUDIT+'.lean').decode()=='\n'.join(lines)+'\n'
    last='complete-fresh-kernel'
    assert args(last)==[checker,'--fresh','--verbose',CONTRACT] and out(last)=='replaying '+CONTRACT+' with --fresh'
    order.extend(['compile-'+CONTRACT,'compile-'+AUDIT,last])
    assert order==list(commands)
    objects={k[8:]:v for k,v in hashes.items() if k.startswith('project/') and not k.endswith('.lean')}
    assert objects==r['compiled_objects']
    assert set(x[:-6] for x in objects if x.endswith('.olean'))==set(MODULES+[CONTRACT,AUDIT])
    assert set(k for k in hashes if k.startswith('streams/'))=={'streams/'+k+'.'+which for k in order for which in ['stdout','stderr']}
    return dict(session=r['session'],index=373,source_commit=r['source_commit'],source_tree=r['source_tree'],
        artifact_sha256=digest,artifact_bytes=size,artifact_git_blob=blob(path.read_bytes()),
        archive_member_count=len(hashes),archive_digests_validated=len(sums),
        raw_receipt_sha256=hashes['receipt.json'],lean_version=r['lean_version'],release_sha256=r['release_sha256'],
        native_binary_hashes=binaries,commands_zero_exit_empty_stderr=len(order),streams_checked=2*len(order),
        staged_modules_in_fresh_closure=len(MODULES),external_imports=['Init'],ordinary_replays=len(MODULES)-1,
        strict_compiles=[TARGET,CONTRACT,AUDIT],objects_checked=len(objects),
        inline_reports=len(inline),named_reports=r['named_axioms'],final_fresh_command=args(last),
        final_fresh_stdout=out(last),registered_problem_solved=False,official_checker_run=False,
        status='accepted research check for E107Copy91.Refuted 373')
if __name__=='__main__':
    print(json.dumps(verify(Path(sys.argv[1]),sys.argv[2],int(sys.argv[3])),indent=2))
