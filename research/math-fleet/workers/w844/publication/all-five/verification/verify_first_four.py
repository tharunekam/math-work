from pathlib import Path
import hashlib, json, zipfile
here=Path(__file__).resolve().parent
zpath=here/'original.zip'
hash_of=lambda b:hashlib.sha256(b).hexdigest()
with zipfile.ZipFile(zpath) as z:
    raw=z.read('prefix/modules.json'); modules=json.loads(raw)
    assert len(modules)==12
    results=[]
    for mod in modules:
        n=mod['module'];assert mod['exit']==0
        p='prefix-objects/'+n+'.olean'
        h=hashlib.sha256()
        with z.open(p) as obj:
            for piece in iter(lambda:obj.read(65536),b''):h.update(piece)
        assert h.hexdigest()==mod['olean_sha256']
        logfile=z.read('prefix/'+n+'.log');log=logfile.decode()
        assert 'sorryAx' not in log and 'error:' not in log
        results.append({'module':n,'object_path':p,'bytes':z.getinfo(p).file_size,'verified_olean_sha256':h.hexdigest(),'source_sha256':mod['source_sha256'],'log_sha256':hash_of(logfile),'original_command':mod['command'],'exit':mod['exit'],'started':mod['started'],'finished':mod['finished'],'axioms':[s for s in log.splitlines() if 'depends on axioms:' in s],'warnings':sum('warning:' in s for s in log.splitlines())})
    report={'run':47703579018,'job':146252882227,'artifact_id':16021458151,'original_artifact_name':'w844-four-prefix-47703579018-1','artifact_bytes':zpath.stat().st_size,'artifact_sha256':hash_of(zpath.read_bytes()),'native_version':z.read('lean-version.txt').decode().strip(),'mathlib':z.read('mathlib.sha').decode().strip(),'formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','original_modules_sha256':hash_of(raw),'prewarm':json.loads(z.read('prewarm.json')),'source_modules':results,'theorem':'W844AllPrefix.first_four','endpoint_ranks':[[28006150079,1217243858],[204778727327,8190661670],[555157672301,21351698638],[11092009835083,382482495196]],'conditional_registered':'W844AllPrefix.registered consumes only OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H4, the fifth absolute-bound condition.','credits':'Khai-Hoan Nguyen-Dang found the counterexample. @VestigeClub registered the endpoint problem. @tushargupta-hy supplied the modular and segmented-sieve foundations. @tharunekam encoded and checked these four exact rank certificates.'}
    assert report['artifact_sha256']=='71447db0f015614505dc78e6ba8d8bf699b7f5ca14854cd8bbad4f2f1b729b52'
    assert results[-1]['module']=='W844AllPrefix' and len(results[-1]['axioms'])==2
    (here/'verified-four-ranks.json').write_text(json.dumps(report,indent=2)+'\n')
    print(len(results),sum(m['bytes'] for m in results),results[-1]['verified_olean_sha256'],report['artifact_sha256'])
