from pathlib import Path
import hashlib,zipfile,json,io,re
H=lambda x:hashlib.sha256(x).hexdigest()
def audit(raw):
    expected='adf29e5b89b2bf1edfa3bb760a9593eff4fa1b626d1860a76d9b7f193c1638ca'
    assert len(raw)==7479077 and H(raw)==expected
    archive=zipfile.ZipFile(io.BytesIO(raw))
    def read(name):return json.loads(archive.read(name))
    ledger=read('modules.json'); acc=read('accepted-every-original-two-pentagon-face.json'); reg=read('sparse-face-registry.json')
    assert not ledger['errors'] and len(ledger['accepted'])==118
    assert acc['native_exit']==0 and acc['workflow_commit']=='7693bd74bfec08b62c766eb97268806f9fb4dcc1'
    assert H(archive.read('sparse-face-registry.json'))==acc['source_registry_sha256']
    index_raw=(Path(__file__).resolve().parent/'face-source-index.json').read_bytes()
    index_path=next(p for p in reg['files'] if p.endswith('/face-source-index.json'))
    assert H(index_raw)==reg['files'][index_path]['sha256']
    index=json.loads(index_raw);assert len(index)==reg['generated_modules']==111
    checked=0; objects={}
    for name,row in ledger['accepted'].items():
        assert read(name+'.json')==row and row['exit']==0
        assert row['command']==['lean','-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean']
        for ext,key in [('lean','source_sha256'),('olean','olean_sha256'),('log','stdout_sha256')]:
            assert H(archive.read(name+'.'+ext))==row[key], (name,key)
        if name in reg['native_sources']:
            path=reg['native_sources'][name]; expected=reg['files'][path]['sha256']
        else:
            path=None;expected=index[name]['sha256']
            assert len(archive.read(name+'.lean'))==index[name]['bytes']
        if name in acc['corrections']:
            err=acc['corrections'][name];assert err['path']==path and err['original_sha256']==expected
            expected=err['corrected_sha256']
        assert expected==row['source_sha256']
        log=archive.read(name+'.log').decode()
        for theorem,axioms in row['axioms'].items():
            assert set(axioms)<={'Classical.choice','propext','Quot.sound'}
            m=re.search("'"+re.escape(theorem)+"' depends on axioms: \\[([^\\]]*)\\]",log)
            assert (m and sorted(x.strip() for x in m.group(1).split(','))==sorted(axioms)) or (not axioms and theorem in log),(name,theorem)
            checked+=1
        if name in acc['rechecked']:objects[name]=row
    assert acc['native_root']==ledger['accepted']['FaceHalfComplete']
    expected_native={'command':['lean','-j1','-DautoImplicit=false','-o','FaceHalfComplete.olean','FaceHalfComplete.lean'],'exit':0,'source_sha256':'827b7c888f3e7e357e5d9e82463db3d170c7f66b263e7bedfde2cda837dcbe5f','olean_sha256':'b051175cb558cb68ab7af7197b04fc7d0f555b25a1fda554958f009f3c1b92a4','stdout_sha256':'f540d892cadb744eb37ba88c64969b8f20c9a17305446ac7e1e7a2d66444b2f9','axioms':{'VegaFaceHalves.Physical.every_two_pentagon_face':['Classical.choice','Quot.sound','propext']}}
    assert acc['native_root']==expected_native
    assert [acc[k] for k in ['recovered','unordered_faces','typed_diagonals','subtriangles_on_distinct_faces']]==[114,2145,66,2147]
    assert acc['rechecked']==['BilinearTransfer','GraphBilinearTransfer','FaceHalfPhysical','FaceHalfComplete']
    return dict(run=47710420264,attempt=1,job=146274575788,artifact=16020668418,archive_sha256=H(raw),archive_bytes=len(raw),
       head=acc['workflow_commit'],accepted_modules=118,errors={},source_object_log_checks=354,original_axiom_reports=checked,
       recovered=114,face_count=2145,typed_diagonals=66,triangles=2147, fresh=objects)
if __name__=='__main__':
    import sys
    root=Path(__file__).resolve().parent
    if len(sys.argv)>1:
        data=Path(sys.argv[1]).read_bytes()
    else:
        manifest=json.loads((root/'archive.parts.json').read_text())
        parts=[]
        for part in manifest['parts']:
            raw=(root/part['path']).read_bytes()
            assert len(raw)==part['bytes'] and H(raw)==part['sha256']
            assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==part['git_blob']
            parts.append(raw)
        data=b''.join(parts)
    print(json.dumps(audit(data),sort_keys=True,indent=2))

