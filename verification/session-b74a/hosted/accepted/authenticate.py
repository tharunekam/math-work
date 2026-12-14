import urllib.request, pathlib, hashlib, zipfile, io, json, base64
root=pathlib.Path('/workspace/scratch/8c9bf1b7f525/root-b74a/stock-49225625586')
root.mkdir(parents=True,exist_ok=True)
data=(root/'artifact.zip').read_bytes()
assert len(data)==9511
assert hashlib.sha256(data).hexdigest()=='33515919aa02061969f7bc73fbc744325d24e4a14637724d2d7b1bfa28a4e8d9'
(root/'artifact.zip').write_bytes(data)
files={}
manifest=[]
with zipfile.ZipFile(io.BytesIO(data)) as z:
    for item in z.infolist():
        name=item.filename
        if item.is_dir(): continue
        assert not name.startswith('/') and '..' not in pathlib.PurePosixPath(name).parts
        raw=z.read(name)
        path=root/'raw'/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(raw)
        files[name]=raw.decode('utf-8')
        manifest.append({'path':name,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()})
v=json.loads(files['verdict.json'])
assert v['verdict']=='accepted' and v['ok'] and v['errors']==[]
assert v['target']=='OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H2'
assert files['check.exit']=='0\n'
assert files['check.stdout']==''
assert files['tested-commit'].strip()=='7abe78a596bee65781c95404ca83c6fc4aaeb474'
assert files['tested-tree'].strip()=='70f06a596594bb456cafe3e9858db690e8b2753c'
assert files['upstream-base'].strip()=='24fedec82bc020201fea87c8e85c475297c4132f'
assert files['prooflen.stdout']=='shorter 967 1201\n'
assert files['prooflen.stderr']==''
assert hashlib.sha256(files['submission.lean'].encode()).hexdigest()=='4d37ca92af769846b03fb42bb937bbafb93576c032f817e1f976ce0329cb7c6c'
packet={'files':files,'manifest':manifest,'zip_base64':base64.b64encode(data).decode(),'zip_sha256':hashlib.sha256(data).hexdigest(),'zip_bytes':len(data)}
(root/'authenticated-packet.json').write_text(json.dumps(packet,indent=2))
print('B74A_PACKET_BEGIN')
print(json.dumps(packet,ensure_ascii=True))
print('B74A_PACKET_END')
