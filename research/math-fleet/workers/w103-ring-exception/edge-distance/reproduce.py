"""Rebuild every pure source in an empty directory and freshly import every named theorem."""
import hashlib,json,os,pathlib,re,shutil,subprocess,tempfile
here=pathlib.Path(__file__).resolve().parent
default=here.parents[4]/'checker-runtime/lean/bin/lean'
lean=os.environ.get('LEAN') or (str(default) if default.is_file() else shutil.which('lean') or 'lean')
compiler=subprocess.check_output([lean,'--version'],text=True).strip()
assert 'version 4.33.1' in compiler and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in compiler
manifest=json.loads((here/'sources.json').read_text())
digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
result={'compiler':compiler,'source_manifest':manifest,'objects':{},'source_logs':{}}
with tempfile.TemporaryDirectory(prefix='full-ring-') as tmp:
    root=pathlib.Path(tmp)
    env={**os.environ,'LEAN_PATH':str(root)}
    for name,info in manifest.items():
        src=here/(name+'.lean')
        assert digest(src)==info['sha256']
        dest=root/src.name
        shutil.copyfile(src,dest)
        obj=dest.with_suffix('.olean')
        r=subprocess.run([lean,'-j1','-M1400','-o',obj.name,dest.name],cwd=root,env=env,capture_output=True,text=True)
        log=r.stdout+r.stderr
        if r.returncode or 'error:' in log or 'sorryAx' in log or 'warning:' in log:
            raise RuntimeError(name+'\n'+log)
        assert obj.stat().st_size>0
        result['objects'][name]={'size':obj.stat().st_size,'sha256':digest(obj)}
        result['source_logs'][name]=log
    declarations=[n for v in manifest.values() for n in v['theorems']]
    probe=''.join('import '+n+'\n' for n in manifest)+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in declarations)
    process=subprocess.run([lean,'-j1','-M1400','--stdin'],cwd=root,env=env,input=probe,capture_output=True,text=True,check=True)
    log=process.stdout+process.stderr
    result['fresh_log']=log
    result['declarations']={n:sorted(s.strip() for s in axs.split(',') if s.strip()) for n,axs in
        re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)}
    assert len(declarations)==len(set(declarations))==len(result['declarations'])
    assert set(declarations)==set(result['declarations'])
    assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in result['declarations'].values())
    assert 'sorryAx' not in log and 'error:' not in log and 'warning:' not in log
result['verdict']='accepted'
print(json.dumps(result,indent=2))
