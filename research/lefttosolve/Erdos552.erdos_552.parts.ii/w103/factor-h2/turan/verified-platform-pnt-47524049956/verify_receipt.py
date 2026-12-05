"""Check the original GitHub artifact, all reported logs and the complete source dependency closure."""
from hashlib import sha1,sha256
from pathlib import Path
import json,re,sys,tarfile,zipfile
here=Path(__file__).resolve().parent
raw,portable,adapter,out=(Path(x) for x in sys.argv[1:])
H=lambda data:sha256(data).hexdigest()
G=lambda data:sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
artifact='6255d5273d1afa38f46908056a1b9da21a0e7c7a6aa783767fccafc5d5fa6d63'
base='af0479467c1e98a0d005b847fab816337673765bc1a092254d73508ad5579942'
allowed={'propext','Classical.choice','Quot.sound'}
target='Ramsey552.RegularTuran.ratio_tends_to_one'
assert H(raw.read_bytes())==artifact and raw.stat().st_size==22449
assert H(portable.read_bytes())==base and G(portable.read_bytes())=='1b94f63ee58b8cdb10e9452b6776f454f1a058da'
ad=adapter.read_bytes();assert G(ad)=='06cd0404bf7bf198c304e294c4cadaa6f46a5e57'
with zipfile.ZipFile(raw) as z:
    assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==59
    files={n:z.read(n) for n in z.namelist()}
assert set(files)=={n for n in files if '/' not in n and not n.startswith('.')}
compiler='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
head='bb191fc5510b33705992da4841a6deb8554224c1'
pnt='55270df807213fc3584523d09e0311d7dc073ff5'
math='0df444a360eaa60ab8c11dca51a86af692955474'
for n,v in {'lean-version.txt':compiler,'source-commit.txt':head,'pnt-commit.txt':pnt,'mathlib-commit.txt':math}.items():
    assert files[n].decode().strip()==v
assert G(files['lake-manifest.json'])=='56b869d1fbf77c52804bee8ae50df57520a7d334'
manifest=json.loads(files['lake-manifest.json'])
assert [p['rev'] for p in manifest['packages'] if p['name']=='mathlib']==[math]
pbuild=files['pnt-build.log'].decode()
assert 'Build completed successfully (3725 jobs).' in pbuild
rows=json.loads(files['modules.json'])
pattern=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
reports={}
names=[i['module'] for i in rows]
assert len(set(names))==len(names)==52 and names[0]=='ExternalPrime' and names[-1]=='Reimport'
with tarfile.open(portable) as tar:
    original=json.load(tar.extractfile('verdict.json'))
    assert original['target']==target
    assert list(original['dependencies'])==names[1:-1]
    source_bindings={};raw_graph_sources={}
    processed=set()
    for row in rows:
        n=row['module']
        log=files[n+'.log'];text=log.decode()
        assert row['passed'] and row['exit']==0 and H(log)==row['log_sha256']
        assert 'sorryAx' not in text and "declaration uses 'sorry'" not in text and ': error:' not in text
        parsed={decl:sorted(x.strip() for x in ax.split(',') if x.strip()) for decl,ax in pattern.findall(text)}
        assert parsed==row['axiom_reports'] and all(set(ax)<=allowed for ax in parsed.values())
        assert text.count('warning:')==row['warnings']
        for decl,ax in parsed.items():
            if decl in reports:assert reports[decl]==ax
            reports[decl]=ax
        if n in original['dependencies']:
            d=original['dependencies'][n]
            orig=tar.extractfile('sources/'+n+'.lean').read();new=ad if n=='RelativePrimes' else orig
            assert H(orig)==d['source_sha256']==row['original_sha256'] and H(new)==row['sha256']
            assert set(d['local_imports'])<=processed
            processed.add(n)
            source_bindings[n]={'sha256':H(new),'git_blob':G(new),'original_sha256':H(orig),'local_imports':d['local_imports']}
            raw_graph_sources[n]=new
assert sorted(n for n,rec in source_bindings.items() if rec['sha256']!=rec['original_sha256'])==['RelativePrimes']
fresh=rows[-1]['axiom_reports']
assert set(fresh)=={'prime_between','Ramsey552.RelativePrimes.intervals',target}
assert all(set(ax)==allowed for ax in fresh.values()) and len(reports)==129
filehashes={n:H(d) for n,d in sorted(files.items())}
out.mkdir(parents=True,exist_ok=True)
(out/'SHA256SUMS').write_text(''.join(v+'  '+k+'\n' for k,v in filehashes.items()))
for n in ('Reimport.log','RegularTuran.log','ExternalPrime.log','RelativePrimes.log','lean-version.txt','modules.json'):
    (out/n).write_bytes(files[n])
data={'verdict':'passed','run':47524049956,'job':145686457747,'artifact':15937881678,'archive_sha256':artifact,
 'archive_size':raw.stat().st_size,'commit':head,'compiler':compiler,'mathlib':math,'pnt':pnt,
 'portable_prior_bundle_sha256':base,'portable_prior_bundle_git_blob':G(portable.read_bytes()),
 'pnt_release_manifest_git_blob':G(files['lake-manifest.json']),'pnt_consequences_source_git_blob':'2d9e5b2240193c17ad5fac6d6768951c8b6d497a',
 'workflow_git_blob':'a50066ea4524b469f4ee09431eb13fea24848aa5', 'checker_git_blob':'94368a76817aacb990f2f8d2e5bb114205a13749',
 'all_archived_file_sha256':filehashes,'source_modules':source_bindings,'distinct_reported_declarations':reports,
 'graph_modules':len(source_bindings),'checks':len(rows),'fresh_reimport':fresh,'verified_member_count':len(files),
 'graph_warning_count':sum(r['warnings'] for r in rows),'graph_module_warnings':{r['module']:r['warnings'] for r in rows if r['warnings']},
 'pnt_build_logged_warnings':pbuild.lower().count('warning:'),'pnt_build_jobs':3725,
 'scope':'The exact regular C4-free Turán ratio limit on the platform Lean/Mathlib pins using the PNT+ v4.33.1 package. Ramsey thresholds, Erdős 552(ii), and Theorem Q(H)=1 for other H are outside this verification.'}
(out/'independent-verdict.json').write_text(json.dumps(data,indent=2)+'\n')
print('PASS',len(files),'archive files;',len(source_bindings),'source modules;',len(reports),'declarations;',len(rows),'checks')
