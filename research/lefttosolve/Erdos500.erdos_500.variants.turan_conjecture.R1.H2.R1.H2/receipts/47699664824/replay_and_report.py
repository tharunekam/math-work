"""Replay the original seed and three authenticated census archives against the frozen scanner."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

root = Path(__file__).resolve().parent
repo = root / 'worker.git'
path = 'research/lefttosolve/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2'
run = 47699664824
head = '548d64b8636c48603d563cd6cc42438d26188cdd'
current = 'e051be00402236dafa0fbc9a985d75adc2f2b1ec'
artifact_ids = {'start':16016156292, 'first':16016724335, 'terminal':16017777825}
def hashes(raw):
    return {'bytes':len(raw), 'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def git(*args):
    return subprocess.check_output(['git','--git-dir='+str(repo),*args])
def original(file):
    return git('show',head+':'+path+'/verification/'+file)
old=original('resume_w390_heads.py')
assert hashes(old)['git_blob']=='30547cf0f55f040328d190afcf2147b0f27ed32f'
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/'old.py';f.write_bytes(old)
    spec=importlib.util.spec_from_file_location('checked_resume_source',f)
    c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
    c.load_shared(root/'pr_head_paths.py')
seeddata,seed=c.load_seed(root/'native.zip',root/'native-metadata.json')
assert seed['distinct_versions']==len(seeddata)==45000
meta={a['id']:a for a in json.loads((root/'artifacts.json').read_bytes())['artifacts']}
previous={}
evidence=[]
for name,id in artifact_ids.items():
    artifact=meta[id]; archive=root/(name+'.zip')
    digest=hashes(archive.read_bytes())
    assert (artifact['digest'],artifact['size_in_bytes'])==('sha256:'+digest['sha256'],digest['bytes'])
    assert (artifact['workflow_run']['id'],artifact['workflow_run']['head_sha'])==(run,head)
    with ZipFile(archive) as z:
        if name == 'start':
            assert set(z.namelist()) == {'native/native.zip','native/metadata.json','progress/seed.json'}
            assert z.testzip() is None and z.read('native/native.zip') == (root/'native.zip').read_bytes()
            c.check_metadata(json.loads(z.read('native/metadata.json')))
            assert json.loads(z.read('progress/seed.json')) == seed
            previous={'seed.json':hashes(z.read('progress/seed.json'))['sha256']}
            evidence.append({'id':id,'name':artifact['name'],'zip':digest,'native_replay':{'state':c.first_state(seed),'journal_pages':0,'per_phase':{},'distinct_versions':len(seeddata),'distinct_heads':len(seeddata.by_head),'hits':0,'unresolved_on_finished_pages':0},'member_summary':'source seed, metadata and bound input ZIP'})
            continue
        brief=json.loads(z.read('summary.json'))
        assert z.testzip() is None
        journal={n:hashes(z.read(n))['sha256'] for n in z.namelist() if n.startswith('pages/') or n=='seed.json'}
        assert all(journal[n]==sha for n,sha in previous.items())
        previous=journal
    with tempfile.TemporaryDirectory(dir=root) as work:
        out=Path(work);(out/'pages').mkdir()
        c.restore_journal(archive,digest['sha256'],out,seed)
        cache,state,pages,hits,missing,counts=c.replay(out,seed,seeddata)
        assert (brief['stage'], brief['journal_pages'], brief['checked_per_phase'])==(state,pages,counts)
        assert (brief['distinct_cached_versions'],brief['observed_hits'],brief['unresolved'])==(len(cache),list(hits.values()),list(missing))
        assert brief['seed']==seed
        distinct_heads=len(cache.by_head)
        assert all(x is None for x in cache.values())
        evidence.append({'id':id,'name':artifact['name'],'zip':digest,'native_replay':{'state':state,'journal_pages':pages,'per_phase':counts,'distinct_versions':len(cache),'distinct_heads':distinct_heads,'hits':0,'unresolved_on_finished_pages':0}, 'member_summary':brief['reason']})
assert evidence[-1]['native_replay']['journal_pages']==613
assert evidence[-1]['native_replay']['distinct_versions']==53758
stock=json.loads((root/'clean-fork-accepted.json').read_bytes())
assert stock['exit_code']==0 and stock['verdict']['ok'] and stock['checked_commit']==seed['controls']['positive_control']['oid']
proofpath=path+'/verified/'+c.PATH
for rev in (head,current):
    proof=hashes(git('show',rev+':'+proofpath));assert (proof['git_blob'],proof['sha256'],proof['bytes'])==(c.BLOB,stock['proof_sha256'],stock['proof_bytes'])
assert stock['proof_git_blob']==c.BLOB
origsrc={n:hashes(original(n)) for n in ['pr_head_paths.py','check_pr_head_paths.py','resume_w390_heads.py','check_resume_w390_heads.py']}
for name,expected in origsrc.items():
    assert git('rev-parse',current+':'+path+'/verification/'+name).decode().strip()==expected['git_blob']
newsrc={n:hashes((root/n).read_bytes()) for n in origsrc}
for n in ('pr_head_paths.py','check_pr_head_paths.py'):assert origsrc[n]==newsrc[n]
casefiles=['parser-fixtures.json','resume-fixtures.json']
cases={n:json.loads((root/n).read_text()) for n in casefiles}
accepted_old_trace=(root/'original-fixture.log').read_text()
assert 'RuntimeError: GraphQL returned no data:' in accepted_old_trace and 'D80A:2AA887:244D8A0:2762E3D:6B15FDF1' in accepted_old_trace
assert all(t['status']=='passed' for t in cases.values())
record={'scope':'Read-only, single registered root file in authenticated immutable PR heads. This is independent of the Lean proof verdict.','run':run,'job':146240575979,'code_head':head,'current_worker':current,'raw_job_log':hashes((root/'job.log').read_bytes()),'seed_artifact':{'id':c.ARTIFACT,'run':c.RUN,'head':c.SOURCE,'zip':hashes((root/'native.zip').read_bytes()),'head_count':seed['distinct_heads'],'version_count':seed['distinct_versions']},'archives':evidence,'terminal_status':'partial; last complete merged page 7. Later merged rows and both update phases have not been enumerated. Zero confirmed target hits among the 53,758 immutable (PR,base,head) versions; no claim about unread pages.','failure':{'layer':'GraphQL transport at HTTP 200, no parsed data','message':'Something went wrong while executing your query on 2026-12-07T00:29:46Z.','request_id':'D80A:2AA887:244D8A0:2762E3D:6B15FDF1','call':'Remote.lookup -> Remote.get -> pr_head_paths.response_data','outcome':'No unverified path, new cursor or completed verdict was accepted. Final archive preserves 613 pages.'},'proof':{'worker_path':proofpath,'fork_path':c.PATH,'checked_fork_commit':stock['checked_commit'],'native_run':stock['run'],'receipt_blob':hashes((root/'clean-fork-accepted.json').read_bytes())['git_blob'],'original_stock_result':stock['verdict']['ok'],'source_hashes':proof,'official_signed_entry':51395},'original_source':origsrc,'proposed':newsrc,'tests':{'python_version':sys.version,'commands':['python -I check_pr_head_paths.py pr_head_paths.py','python -I check_resume_w390_heads.py resume_w390_heads.py','python -I replay_and_report.py'],'old_exact_error_fixture':'reproduced the real transport error against the unmodified runner','checks':{n:{'count':len(v['cases']),'status':v['status'],'receipt':hashes((root/n).read_bytes())} for n,v in cases.items()},'archive_validation':'Executed the original load_seed against the seed ZIP and original restore_journal/replay against the early and final progress ZIPs. All stored prior page bytes match in each later archive.'},'continuation':{'journal_artifact_id':16017777825,'journal_sha256':evidence[-1]['zip']['sha256'],'workflow_restore_semantics':'The existing restored run refreshes the open roster from its beginning and reuses the authenticated 53,758-version cache. No failing page cursor is advanced.'}}
out=root/'audited-resume-receipt.json';out.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'source':newsrc['resume_w390_heads.py'],'tests':newsrc['check_resume_w390_heads.py'],'receipt':hashes(out.read_bytes()),'states':[(e['id'],e['native_replay']['distinct_versions'],e['native_replay']['distinct_heads'],e['native_replay']['journal_pages']) for e in evidence],'proof':proof},indent=2))
