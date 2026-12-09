from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json,re
d=Path(__file__).resolve().parent
p=d/'original.zip'
digest=lambda b: sha256(b).hexdigest()
assert digest(p.read_bytes())=='060ffd938f4a7d6c7410ca1c78a821c670b454a558cecaa0fd8dd38ed79c8e60'
with ZipFile(p) as z:
    version=z.read('lean-version.txt').decode('utf-8-sig').strip()
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    commit=z.read('commit.txt').decode('utf-8-sig').strip()
    assert commit=='2dadf29cf13d7134c67c2860d319d319a0a0ebf7'
    entries=json.loads(z.read('completed.json'))
    assert len(entries)==39
    n=0; declarations=[]
    for e in entries:
        m=e['module']
        assert e['rows']==[n,min(n+64,2494)]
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
    assert n==2494 and len(declarations)==len(set(declarations))==78
    normalized=lambda key: ('\n'.join(z.read(key).decode().splitlines())+'\n').encode()
    assert digest(normalized('codes.txt'))=='e1d79d76f6883bba826e164a5bd8fcbfb535aee605cce168a50995cd2df14e55'
    assert digest(normalized('models.txt'))=='3a3cfc5ff298698c0d280c71e6bb932e6d4a0e42d8c502201ca25382e8da3832'
    assert 'models=2494 colored=2494 greedy_failures=0 incidence_blocks=139664' in z.read('greedy.stdout').decode()
    packed=d/'sources-and-complete-checker-receipts.zip'
    with ZipFile(packed) as archive:
        members=[name for name in z.namelist() if not name.endswith('.olean')]
        assert archive.namelist()==members
        for name in members:
            assert archive.read(name)==z.read(name),name
    document=dict(run=48176294640,job=147867079457,artifact=16231448163,source_commit=commit,
        original_sha256=digest(p.read_bytes()),original_bytes=p.stat().st_size,original_members=len(z.infolist()),
        models=n,line_assignments=139664,strict_kernel_chunks=len(entries),audited_theorems=len(declarations),
        proof_palette=13,lean=version,exit_status=0,
        archived_sources_and_receipts_sha256=digest((d/'sources-and-complete-checker-receipts.zip').read_bytes()),
        complete_original_manifest=[dict(name=i.filename,bytes=i.file_size,sha256=digest(z.read(i.filename))) for i in z.infolist()])
    assert document==json.loads((d/'integrity.json').read_bytes())
    print('VERIFIED',n,len(entries),len(declarations),len(z.infolist()),(d/'sources-and-complete-checker-receipts.zip').stat().st_size)
