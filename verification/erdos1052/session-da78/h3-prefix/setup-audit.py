import datetime as dt, hashlib, json, os, re, sys, tarfile, tempfile, zipfile
from pathlib import Path
baseline={"tools/check.sh":{"bytes":23768,"git_blob":"84414348e06261a37e47ac0973cc387e8e8ec182","sha256":"8ef391e77a1382cbb5089ff726b5632add236bfc97e76b48f471bd4329cffa98"},"tools/lint.py":{"bytes":36509,"git_blob":"1de1860775096b64aa201a05483e73a5b8309d61","sha256":"177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f"},"tools/proof_checkout.py":{"bytes":2185,"git_blob":"a76434322d636a059bee6892d474ebcd23d03242","sha256":"138598dcd3775f86855808a73f195787438758b8ad52289a773706e3bde853b1"},"tools/oma_stage.lean":{"bytes":3990,"git_blob":"e0e6064c6c70e6e184a9186571a4a4131bfc128b","sha256":"ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4"},"tools/oma_guard.lean":{"bytes":7009,"git_blob":"b706f59bb5a3532a0bbff16dc0ca4003d4095aa2","sha256":"026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f"},"tools/oma_audit.lean":{"bytes":2563,"git_blob":"9015b86e89b0de2725b18088f46a3bdc330b3a7b","sha256":"d473a98797e10a52126c5960dcdd64c54fe1fb85124b8c4abecb6428d8da820f"},"data/catalog.json":{"bytes":3585891,"git_blob":"9c9b1d20803851094031450fef9edfa7c1ff393a","sha256":"c7302b2a3c6110f884b380a4d9b26743a9e88dd47e6b8e3829fd575f4083e015"},"reductions/Erdos1052.erdos_1052.R1.lean":{"bytes":16852,"git_blob":"10c01c7ff558c9e08596993653aaa0a764ad4189","sha256":"d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.lean":{"bytes":94922,"git_blob":"9a775dfe13dc1cb9b6a25ce9198272af8b55f882","sha256":"7c7d824d3e16d1aabfba8378f1c9ad49c91321e5cdfcf2f92221226ff99aac9a"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean":{"bytes":51126,"git_blob":"bdba04464ad637038212f8662c190f08cdf74077","sha256":"6976abc847d992b868eb04c6ec08f8b6918b1959843fa3ba1c9fd1a548ed23ef"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean":{"bytes":85121,"git_blob":"680f66c71e57ae14821569f8d404fff379496404","sha256":"bf25d5c712ed8dee7115eb570e46a89879e9d7288b8ba4aeea1e76425bb392e6"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean":{"bytes":179768,"git_blob":"45693c5e2406ee85567c60885f15dfabfb05308c","sha256":"39fa14c262ea48d2ab7e52b28eed252c77dbfb40037d4b140a1631b91eddd847"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean":{"bytes":21934,"git_blob":"6749b7d479104e1cb4ce76997a4b44c17f0fc9e1","sha256":"080072bb553096324ffb086160728b4ce687525f605d333e2f083eb34302902a"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean":{"bytes":63989,"git_blob":"7557a36b223217b7e4f5e979d16827ab9dac20a4","sha256":"4d4ba82a1da9c53f22255ca5fa310a2a9e4f3b34848ce3d9c7394bbe14d70b71"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.lean":{"bytes":19741,"git_blob":"aa7d9c0cbbeb3fe7db2bcb7aa70a9763d624a7e9","sha256":"23e0c7415d4a7987eafa048c48f54d435aac927b9fe0454adbfaed89ae1dff9a"},"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean":{"bytes":8133,"git_blob":"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a","sha256":"708988dcadb83915d26350370cdff2562b5d67608e1d9f5b2580059d718a7df4"}}
pins={"official_base":"679604ac18d66967a381c1e89c5b0d2c67712bf9","reference_checked_commit":"315678bc25db214915abf4dfe85d5440c4ffdcd9","expected_checked_tree":"846df36de296f46a9c2b66673709da23f4107d16","candidate_file":"proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean","candidate_git_blob":"9e292f19a977978d8dc4a9fc75222d7b44f4ad1a","candidate_sha256":"8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399","candidate_bytes":497371,"formal_commit":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","lean_commit":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6","lake_config_sha256":"94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c","prime_cases_sha256":"95dbd2e036f3d7138917cdccda5b55e67d4cd44eb6dcc065d9ea8241a645676f","packages":{"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474","plausible":"b7eb3304aeae834b12dda98993a37f6a41f6f0bb","LeanSearchClient":"5f4d51b81cbd3f6b32b156bfad9056621a040404","importGraph":"16f02aa7642864af59f1ff0e384a015994db9118","proofwidgets":"4be2e3d5087eeb272cf5a8853b8f9dd025ef5957","aesop":"3448c0bcc5ce01b2d1546e483ec3620e32df3d0e","Qq":"92c15be17b7caf78c2ad767ec40f89052d908d81","batteries":"4488d40d070b9700d4d5a6aa342f0d40c31b2a2d","Cli":"6130a47896ce867c6a4a55373441e59e565bad0f"},"ancestors":[{"source":"reductions/Erdos1052.erdos_1052.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1","git_blob":"10c01c7ff558c9e08596993653aaa0a764ad4189"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1","git_blob":"9a775dfe13dc1cb9b6a25ce9198272af8b55f882"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1","git_blob":"bdba04464ad637038212f8662c190f08cdf74077"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1","git_blob":"680f66c71e57ae14821569f8d404fff379496404"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1","git_blob":"45693c5e2406ee85567c60885f15dfabfb05308c"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1","git_blob":"6749b7d479104e1cb4ce76997a4b44c17f0fc9e1"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2","git_blob":"7557a36b223217b7e4f5e979d16827ab9dac20a4"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1","git_blob":"aa7d9c0cbbeb3fe7db2bcb7aa70a9763d624a7e9"},{"source":"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean","module":"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1","git_blob":"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a"}],"checker_files":["tools/check.sh","tools/lint.py","tools/proof_checkout.py","tools/oma_stage.lean","tools/oma_guard.lean","tools/oma_audit.lean","data/catalog.json"],"unchanged_stock_limits":{"stage_seconds":60,"import_build_seconds":1200,"candidate_seconds":1800}}
code={"verification/erdos1052/witeg-forest/numeric-primes-58f9/stock.sh":"c0ee2365e089b4fc817aaf2cfe96b7b7f44366a1","verification/erdos1052/witeg-forest/numeric-primes-58f9/preserve.py":"e33ba3cf2bb0f336b9ee600c81cad6a0c654ad8c","verification/erdos1052/witeg-forest/numeric-primes-58f9/sample.py":"4934b501e81f7718bf521f3fa48579786754301d",".github/workflows/erdos1052-h3-numeric-primes.yml":"376ca6da9c4a5a20c6a380a28f595914ecfa78af"}
run=48455811204
head='31cb3dfba82049870d3888f0f481a53fa7cedf49'
target=pins['candidate_file']

def sha(data): return hashlib.sha256(data).hexdigest()
def obj(kind,data): return hashlib.sha1((kind+' '+str(len(data))+'\0').encode()+data).hexdigest()
def commit_bytes(checked, start, stop):
    # Reconstruct the runner's Git object only on an exact digest match.
    for stamp in range(start,stop+1):
        identity=f"Proof checker <checker@localhost> {stamp} +0000"
        data=(f"tree {pins['expected_checked_tree']}\nparent {pins['official_base']}\n"
              f"author {identity}\ncommitter {identity}\n\n"
              "[problem-Erdos1052.erdos_1052][sess-20261209-2323-e6b4] checkpoint: clean numeric H3 replay | remaining sorrys: 0 (candidate)\n").encode()
        if obj('commit',data)==checked: return data.decode()

def audit(zpath,meta):
    if not __debug__: raise RuntimeError("No optimized Python")
    with open(zpath,'rb') as stream: digest=hashlib.file_digest(stream,'sha256').hexdigest()
    assert meta['digest']=='sha256:'+digest and meta['size_in_bytes']==os.path.getsize(zpath)
    assert meta['workflow_run']['id']==run and meta['workflow_run']['head_sha']==head
    assert meta['name']==f'numeric-h3-setup-{run}-1' and not meta['expired']
    with zipfile.ZipFile(zpath) as z:
        assert sorted(z.namelist())==['SHA256SUMS','setup-manifest.json','setup-payload.tar']
        checks={s.split('  ')[1]:s.split('  ')[0] for s in z.read('SHA256SUMS').decode().splitlines()}
        manifest=z.read('setup-manifest.json')
        assert sha(manifest)==checks['setup-manifest.json']
        info=json.loads(manifest)
        assert info['research_commit']==head and info['checked_tree']==pins['expected_checked_tree']
        assert info['official_base']==pins['official_base'] and info['stock_verdict']=='not run at setup checkpoint'
        got={}; data={}
        with tempfile.TemporaryFile() as f:
            d=hashlib.sha256()
            with z.open('setup-payload.tar') as payload:
                for b in iter(lambda:payload.read(1048576),b''):
                    d.update(b); f.write(b)
            assert d.hexdigest()==checks['setup-payload.tar']
            f.seek(0)
            with tarfile.open(fileobj=f, mode='r:') as t:
                for m in t:
                    p=m.name
                    assert m.isfile() and p not in got and not p.startswith('/') and '..' not in p.split('/'),p
                    with t.extractfile(m) as stream:
                        if p.startswith('formal/.lake/') and not p.endswith('.trace'): h=hashlib.file_digest(stream,'sha256').hexdigest()
                        else:
                            data[p]=stream.read()
                            assert len(data[p])==m.size
                            h=sha(data[p])
                    got[p]={'bytes':m.size,'sha256':h}
    assert data.pop('setup-manifest.json')==manifest
    del got['setup-manifest.json']
    assert got==info['payload_files']
    def text(name):return data['result/'+name].decode().strip()
    binding=json.loads(text('exact-source-binding.json'))
    assert all(binding[k]==v for k,v in pins.items()) and binding['actual_source_files']==baseline
    for p,record in baseline.items():
        b=data['official/'+p]
        assert {'bytes':len(b),'git_blob':obj('blob',b),'sha256':sha(b)}==record,p
    for p,h in code.items():assert obj('blob',data['candidate/'+p])==h,p
    proof=data['official/'+target]
    assert len(proof)==pins['candidate_bytes'] and sha(proof)==pins['candidate_sha256'] and obj('blob',proof)==pins['candidate_git_blob']
    assert proof==data['candidate/lemmas/numeric-primes-58f9/Registered.lean']
    assert data['formal/PrimeCases.lean']==data['candidate/lemmas/numeric-primes-58f9/PrimeCases.lean']
    assert sha(data['formal/PrimeCases.lean'])==pins['prime_cases_sha256'] and sha(data['formal/lakefile.toml'])==pins['lake_config_sha256']
    assert text('diff.txt')=='A\t'+target and text('research-commit.txt')==head and text('upstream-commit.txt')==pins['official_base']
    checked=text('checked-commit.txt')
    assert checked==binding['observed_checked_commit']==info['checked_commit'] and re.fullmatch('[a-f0-9]{40}',checked)
    assert text('ancestor-warm-exit.txt')=='0' and pins['lean_commit'] in text('lean-version.txt')
    lint=json.loads(text('lint.json'))
    assert lint['ok'] is True and lint['errors']==[] and lint['file']==target and lint['theorem']=='OMA.solution'
    assert lint['target']==pins['ancestors'][-1]['module'].replace('OMAReductions.','OMA.')+'.H3'
    reports=' '.join(text('prime-cases-axioms.log').split())
    for n in ('seven','tagBounds'):
        assert f"'Erdos1052.NumericPrimeCases.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in reports
    native=json.loads(text('ancestor-native-manifest.json'))
    names={r['path'] for r in native}
    assert len(names)==len(native)==info['native_records']
    for r in native:
        assert got['formal/'+r['path']]=={'bytes':r['bytes'],'sha256':r['sha256']}
    for r in pins['ancestors']:
        rel=r['module'].replace('.','/')
        assert data['formal/'+rel+'.lean']==data['official/'+r['source']]
        base='.lake/build/lib/lean/'+rel
        assert {rel+'.lean',base+'.olean',base+'.trace'}<=names
        assert json.loads(data['formal/'+base+'.trace'])['synthetic'] is False
    expected={'result/'+p for p in ('ancestor-native-manifest.json','ancestor-no-build.log','ancestor-stage.log','ancestor-warm-exit.txt','ancestor-warm-resources.txt','ancestor-warm.log','cache.log','checked-commit.txt','diff.txt','exact-source-binding.json','lean-version.txt','lint.json','prime-cases-axioms.log','prime-cases-compile.log','prime-cases-kernel.log','research-commit.txt','runner-resources.txt','sha256.txt','upstream-commit.txt')}
    expected.update('formal/'+p for p in names)
    expected.update('formal/'+p for p in ('lakefile.toml','PrimeCases.lean','PrimeCases.olean','AuditPrimeCases.lean'))
    expected.update('candidate/'+p for p in (*code,'lemmas/numeric-primes-58f9/Registered.lean','lemmas/numeric-primes-58f9/PrimeCases.lean'))
    expected.update('official/'+p for p in (*baseline,target))
    assert info['schema']=='h3-setup-payload-v1' and set(got)==expected, sorted(set(got)^expected)
    assert got['formal/PrimeCases.olean']['bytes']>0
    assert data['formal/AuditPrimeCases.lean'].count(b'#print axioms Erdos1052.NumericPrimeCases.')==2
    for p in names:
        assert any(p==a['module'].replace('.','/')+'.lean' or any(p.startswith(base+a['module'].replace('.','/')+'.') for base in ('.lake/build/lib/lean/','.lake/build/ir/')) for a in pins['ancestors']),p
    stop=int(dt.datetime.fromisoformat(meta['created_at'].replace('Z','+00:00')).timestamp())+60
    header=commit_bytes(checked,stop-14400,stop)
    return dict(schema='independent-h3-setup-v1',run=run,head=head,artifact_id=meta['id'],zip_sha256=digest,zip_bytes=os.path.getsize(zpath),
                tar_sha256=checks['setup-payload.tar'], manifest_sha256=sha(manifest),payload_files=len(got),native_records=len(names),
                genuine_traces=9,verified_canonical_inputs=len(baseline),checked_commit=checked,verified_commit_object=header,
                commit_evidence=('independently reconstructed and rehashed' if header else 'runner reported only'),
                checked_tree=pins['expected_checked_tree'],candidate_sha256=sha(proof),prime_case_reports=reports,
                result='setup packet authenticated only; not a stock verdict',stock_acceptance_assessed=False)
if __name__=='__main__':
    print(json.dumps(audit(sys.argv[1],json.loads(Path(sys.argv[2]).read_text())),indent=2))
