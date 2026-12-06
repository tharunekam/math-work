import hashlib,json,re,subprocess,shutil
from pathlib import Path
root=Path.cwd()
source=root.parent/'work-src'
def proc(argv):
    p=subprocess.run(argv,capture_output=True,text=True,encoding='utf-8')
    return dict(command=argv,exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
r={'worker':'9a2ad45e6cffde1ff568c97843a430fd8f08bd0a','official':'c19a4042a56fdda055111a6b806c66ae058392d4','mathlib':proc(['git','rev-parse','HEAD']),'lean':proc(['lean','--version']),'cache_modules':1570,'modules':{}}
for name,decls in json.loads((source/'manifest.json').read_text()).items():
    path=Path(name+'.lean')
    shutil.copyfile(source/path,path)
    obj=Path('.lake/build/lib/lean')/(name+'.olean')
    compile=proc(['lake','env','lean','-DautoImplicit=false','-DwarningAsError=true','-o',str(obj),str(path)])
    row=dict(source_blob=proc(['git','hash-object',str(path)])['stdout'].strip(),source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),compile=compile,passed=False)
    if compile['exit_code']==0 and obj.is_file():
        audit=Path('W863LocalAudit.lean')
        audit.write_text('import '+name+'\n'+''.join('#print axioms '+d+'\n' for d in decls))
        response=proc(['lake','env','lean','-DwarningAsError=true',str(audit)])
        row['audit']=response
        lines=re.findall(r"^'([^\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",response['stdout'],re.M)
        row['axioms']={n:[x.strip() for x in labels.split(',') if x.strip()] for n,labels in lines}
        row['passed']=(response['exit_code']==0 and len(lines)==len(decls) and set(row['axioms'])==set(decls) and all(set(xs)<={'propext','Classical.choice','Quot.sound'} for xs in row['axioms'].values()))
    r['modules'][name]=row
    print('NATIVE_MODULE',name,compile['exit_code'],row['passed'],flush=True)
r['passed']=all(x['passed'] for x in r['modules'].values())
serialized=json.dumps(r,ensure_ascii=True,separators=(',',':'))
(root.parent/'native-results/first.json').write_text(serialized+'\n')
print('W863_LOCAL_NATIVE '+serialized,flush=True)
