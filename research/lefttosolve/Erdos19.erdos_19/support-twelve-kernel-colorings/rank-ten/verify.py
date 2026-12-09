from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json,re
d=Path(__file__).resolve().parent
p=d/'original.zip'
digest=lambda b: sha256(b).hexdigest()
assert digest(p.read_bytes())=='8004c6138d137dbbc666a66163151072e8be6fd5d37da3b3122d3f688a5fc9c0'
with ZipFile(p) as z:
    version=z.read('lean-version.txt').decode('utf-8-sig').strip()
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    commit=z.read('commit.txt').decode('utf-8-sig').strip()
    assert commit=='f2bf8a51adf95c009795451324c13d0e902168c5'
    entries=json.loads(z.read('completed.json'))
    assert len(entries)==85
    n=0; declarations=[]
    for e in entries:
        m=e['module']
        assert e['rows']==[n,min(n+64,5401)]
        n=e['rows'][1]
        assert digest(z.read(m+'.lean'))==e['sha256'] and z.getinfo(m+'.olean').file_size>0
        receipt=json.loads(z.read(m+'.receipt.json'))
        assert receipt['exit']==0 and '-DwarningAsError=true' in receipt['argv'] and not z.read(m+'.stderr')
        logs=[json.loads(line) for line in z.read(m+'.stdout').splitlines()]
        assert len(logs)==len(e['declarations'])
        for name,msg in zip(e['declarations'],logs):
            assert msg['severity']=='information'
            assert msg['data']=="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            declarations.append(name)
    assert n==5401 and len(declarations)==len(set(declarations))==169
    normalized=lambda key: ('\n'.join(z.read(key).decode().splitlines())+'\n').encode()
    assert digest(normalized('codes.txt'))=='40519919475c9aa9758f1e1d06896cc6b788e9182ee0e786c136436abfdb018d'
    assert digest(normalized('models.txt'))=='088db84796d41a660a1d9af036378a12677513ba063c74bb6387958ba5bc47b2'
    assert 'models=5401 colored=5401 greedy_failures=0 incidence_blocks=298222' in z.read('greedy.stdout').decode()
    packed=d/'sources-and-complete-checker-receipts.zip'
    with ZipFile(packed) as archive:
        members=[name for name in z.namelist() if not name.endswith('.olean')]
        assert archive.namelist()==members
        for name in members:
            assert archive.read(name)==z.read(name),name
    document=dict(run=48173448962,job=147857130964,artifact=16231744234,source_commit=commit,
        original_sha256=digest(p.read_bytes()),original_bytes=p.stat().st_size,original_members=len(z.infolist()),
        models=n,line_assignments=298222,strict_kernel_chunks=len(entries),audited_theorems=len(declarations),
        proof_palette=13,lean=version,exit_status=0,
        archived_sources_and_receipts_sha256=digest((d/'sources-and-complete-checker-receipts.zip').read_bytes()),
        complete_original_manifest=[dict(name=i.filename,bytes=i.file_size,sha256=digest(z.read(i.filename))) for i in z.infolist()])
    assert document==json.loads((d/'integrity.json').read_bytes())
    print('VERIFIED',n,len(entries),len(declarations),len(z.infolist()),(d/'sources-and-complete-checker-receipts.zip').stat().st_size)
