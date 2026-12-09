"""Read a pinned Actions artifact and verify raw records without invoking Lean or the owner's scripts."""
import hashlib
import io
import json
import re
import tarfile
from collections import Counter
from pathlib import Path
from zipfile import ZipFile

base = Path(__file__).resolve().parent
pinned = base / 'pinned'
metadata = json.loads((pinned / 'run-metadata.json').read_text())
zip_path = base / 'artifact.zip'
sha = lambda b: hashlib.sha256(b).hexdigest()
git = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
def require(condition, message):
    if not condition:
        raise ValueError(message)

require(zip_path.stat().st_size == metadata['artifact']['bytes'], 'artifact size')
require('sha256:' + sha(zip_path.read_bytes()) == metadata['artifact']['digest'], 'artifact digest')
z = ZipFile(zip_path)
require(len(set(z.namelist())) == len(z.namelist()), 'duplicate archive members')
require(z.testzip() is None, 'archive CRCs')
read = z.read
def doc(path):
    return json.loads(read(path))
def blobref(x):
    data = read(x['path'])
    require(len(data) == x['bytes'] and sha(data) == x['sha256'], x['path'])
def stash_json(name, value):
    (base / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

receipt = doc('research-helper-receipt.json')
request = doc('helper-request.json')
ledger = doc('compile-ledger.json')
generated = doc('generated-manifest.json')
coverage = doc('audit-coverage.json')
post = doc('post-validation.json')
pre = doc('source-validation.json')
manifest = json.loads((pinned / 'MANIFEST.json').read_text())
require(metadata['run'] == 47422269576 and metadata['job']['id'] == 145353592077, 'run/job')
require(metadata['conclusion'] == metadata['job']['conclusion'] == 'success', 'job status')
require(receipt['evidence_commit'] == pre['evidence_commit'] == metadata['head'] ==
        'aa613ffbd9ef33b0ab94d2bd4fc0bbf2bb11e9e3', 'commit')
require(not metadata['artifact']['expired'], 'expired on inspection')
require(all(x['conclusion'] == 'success' for x in metadata['job']['steps']), 'job step status')
fork = doc('research-helper-receipt.before-finalizer.json')
require({k for k in set(fork) | set(receipt) if fork.get(k) != receipt.get(k)} == {'created_utc'}, 'finalization')
for key in ('compile_ledger_file', 'declaration_inventory_file', 'complete_audit_coverage_file', 'final_audit_record_file'):
    blobref(receipt[key])
require(set(receipt['source_sha256']) == {x['name'] for x in request['modules']}, 'source inventory')
require(request['pins'] == pre['pins'] == receipt['pins'], 'pin agreement')
pins = request['pins']
require(pre['canonical_bindings_before'] == post['canonical_bindings_after'], 'canonical sources before/after')
require(not pre['statement_imported_by_probe_modules'] and not post['official_checker_run'], 'scope')
require(sha(read('lake-manifest.json')) == pins['manifest_sha256'], 'lake manifest')
deps = dict(line.split('\t') for line in read('dependency-heads.tsv').decode().splitlines())
require(deps == ledger['dependency_heads'] and deps['mathlib'] == pins['mathlib_commit'], 'dependency heads')
require({p['name']:p['rev'] for p in doc('lake-manifest.json')['packages']} == deps, 'lockfile revisions')
require(pins['lean_commit'] in read('lean-version.txt').decode() and pins['lean_toolchain'].split(':v')[1] in read('lean-version.txt').decode(), 'Lean release')
require(read('lean-archive.sha256').decode().split()[0] == pins['lean_archive_sha256'], 'Lean tarball recorded hash')
require(sha(read('pinned-statement.lean')) == pins['statement_sha256'] and git(read('pinned-statement.lean')) == pins['statement_blob'], 'registered statement')
require(read('execution.exit').strip() == read('helper.exit').strip() == b'0', 'execution exit')
require(sha(read('helper-request.json')) == receipt['request_sha256'] == pre['request_sha256'], 'request hash')
packet_files = {r['path']:r for r in metadata['packet_files']}
def verified_published(name, data):
    require(len(data) == packet_files[name]['bytes'] and git(data) == packet_files[name]['git_sha'], name)
for fn in ('MANIFEST.json', 'source-provenance.json', 'STATIC_REVIEW.json', 'replay.yml'):
    verified_published(fn, (pinned / fn).read_bytes())
for fn in ('helper-request.json','source-provenance.json','run_full_atomic.py','build_atomic_certificate.py','build_certificate.py','run_hosted.py','run_hosted.sh','fetch_previous.py'):
    verified_published(fn, read(fn))
workflow = (pinned / 'c3333-catalog-full-atomic.yml').read_bytes()
require(git(workflow) == metadata['workflow_blob'] and workflow == (pinned/'replay.yml').read_bytes(),'workflow')
for k in ('canonical_commit','formal_commit','source_commit'):
    require(('ref: '+pins[k]).encode() in workflow, 'workflow checkout '+k)
for path, key in [('run_full_atomic.py','atomic_driver_sha256'),('build_atomic_certificate.py','atomic_generator_sha256'),('run_hosted.py','driver_sha256'),('run_hosted.sh','shell_sha256'),('fetch_previous.py','fetcher_sha256')]:
    require(sha(read(path)) == pre[key], path)
require(sha(read('generated-manifest.json')) == request['generation']['manifest_sha256'] == manifest['generated_manifest_sha256'], 'generated manifest')
ref_rename = {'CatalogRupCore.lean':'source/CatalogRupCore.lean','CatalogRup35Review.lean':'source/CatalogRup35Review.lean','passed-probe-artifact-integrity.json':'inherited-evidence/artifact-integrity.json','passed-probe-receipt.json':'inherited-evidence/research-helper-receipt.json','passed-atomic-pilot-receipt.json':'calibration-receipt.json'}
for entry in manifest['files']:
    n = Path(entry['path']).name
    mapped = ref_rename.get(n,n)
    data = read(mapped) if mapped in z.namelist() else (pinned/n).read_bytes()
    require(len(data)==entry['bytes'] and sha(data)==entry['sha256'] and git(data)==entry['sha'], n)
for name, binding in manifest['generated_source_inventory'].items():
    data = read('source/'+name)
    require(len(data)==binding['bytes'] and sha(data)==binding['sha256'], 'generated '+name)

reuse = request['reuse']
old_receipt = doc('inherited-evidence/research-helper-receipt.json')
require(sha(read('inherited-evidence/research-helper-receipt.json')) == reuse['receipt_sha256'] and old_receipt['helper_check_passed'], 'prior receipt')
old_ledger = {r['module']:r for r in doc('inherited-evidence/compile-ledger.json')['modules']}
payload = {m['name']:m for m in request['modules']}
expected = [n for m in request['modules'] for n in m['declarations']]
ns = 'Packing35.CatalogRupReview.'
steps = [ns + f'atomic_step_{i:05}' for i in range(19836)]
groups = [ns + f'atomic_group_{i:03}' for i in range(78)]
root = ns+'catalog_refutation'
policy = request['audit_policy']
final_names = policy['final_declarations']
require(len(final_names)==len(set(final_names))==91 and set(groups+[root]) <= set(final_names), 'final names')
require(len(expected) == len(set(expected)) == 19927 and set(expected) == set(steps+final_names), 'unique inventory')
require(read('required-declarations.txt').decode().splitlines() == expected, 'inventory content')
all_records = [*ledger['modules'], *ledger['group_audits'], ledger['audit']]
require(len(all_records) == len({r['module'] for r in all_records}) == 166, 'module/audit count')
record_rows = []
for r in all_records:
    n = r['module']
    require(r == doc(f'records/{n}.json'), n+' ledger binding')
    s = read(('source/' if n in payload else '')+n+'.lean')
    out = read(n+'.jsonl')
    err = read(n+'.stderr.log')
    obj = read('build/'+n+'.olean')
    require(all((sha(s)==r['source_sha256'], sha(out)==r['stdout_sha256'], sha(err)==r['stderr_sha256'],
                 len(obj)>0, sha(obj)==r['olean_sha256'], r['kernel_compile_success'], not r['stopped_for'],
                 not r['compiler_errors'], not r['json_parse_error_lines'])), n+' source/log/object')
    if n in payload:
        require(len(s)==payload[n]['bytes'] and sha(s)==payload[n]['sha256']==receipt['source_sha256'][n], n+' request source')
        imports = re.findall(r'^import (\S+)',s.decode(),re.M)
        require(imports==payload[n]['imports'] and not any(x.startswith('OMAStatements') for x in imports),n+' import')
    if n in reuse['module_names']:
        require(not r['fresh_kernel_compilation_performed'] and r['exit_code'] is None and not r['command'],n+' inherited')
        require(r['prior_exit_code']==old_ledger[n]['exit_code']==0 and r['olean_sha256']==old_ledger[n]['olean_sha256']==reuse['olean_sha256'][n],n+' origin')
    else:
        require(r['exit_code']==0 and r['fresh_kernel_compilation_performed'] and '-o' in r['command'] and r['command'][-2]=='/out/build/'+n+'.olean',n+' compile')
    messages=[json.loads(row) for row in out.splitlines()]
    require(not any(a['severity']=='error' for a in messages),n+' raw error')
    record_rows.append({'module':n,'kind':'inherited' if n in reuse['module_names'] else ('proof' if n in payload else 'audit'),
                        'exit':r['exit_code'],'source_sha256':sha(s),'object_sha256':sha(obj),
                        'raw_stdout_sha256':sha(out),'raw_stderr_sha256':sha(err),'messages':len(messages),
                        'warnings':sum(a['severity']=='warning' for a in messages)})
require(set(p.stem for p in map(Path,z.namelist()) if p.parent==Path('records'))=={r['module'] for r in all_records},'exact record inventory')
require(len(payload)==87 and Counter(x['kind'] for x in record_rows)=={'proof':79,'audit':79,'inherited':8},'fresh counts')
def parse_reports(audit):
    values={}
    checks={}
    src=read(audit+'.lean').decode().splitlines()
    for line in read(audit+'.jsonl').splitlines():
        msg=json.loads(line)
        require(msg['severity']=='information',audit+' non-information audit row')
        text=msg['data']
        cmd=src[msg['pos']['line']-1]
        if cmd.startswith('#print axioms '):
            name=cmd.removeprefix('#print axioms ')
            pattern=r"'([^']+)' depends on axioms: \[([^\]]+)\]$"
            m=re.fullmatch(pattern,text)
            if m:
                require(name == m[1], audit+' axiom name')
                axioms=m[2].split(', ')
            else:
                require(text==f"'{name}' does not depend on any axioms",audit+' malformed axiom report')
                axioms=[]
            require(name not in values and set(axioms) <= {'propext','Classical.choice','Quot.sound'},audit+' unallowed/repeated axiom')
            values[name]=axioms
        else:
            require(cmd.startswith('#check '),audit+' unexpected output')
            name=cmd.removeprefix('#check ')
            require(name not in checks and text.startswith(name+' '),audit+' invalid check')
            checks[name]=text
    require(list(checks)==list(values),audit+' check/axiom mismatch')
    return values,checks

seen=Counter()
for i,g in enumerate(request['proof_groups']):
    n=f'CatalogAtomicGroup{i:03}';audit=f'CatalogAtomicAudit{i:03}'
    require(g['module']==n and g['number']==i and g['start']==i*256 and g['dense_start']==56519+i*256 and g['count']==min(256,19836-i*256),'group extent')
    rows=steps[g['start']:g['start']+g['count']]+[groups[i]]
    reports,types=parse_reports(audit)
    require(list(reports)==rows==payload[n]['declarations'],n+' declared order/count')
    shard_ref=receipt['group_audit_receipts'][i];blobref(shard_ref)
    shard=doc(shard_ref['path']);blobref(shard['compiler_record']);blobref(shard['audit_record'])
    require(shard['group']==g and shard['axioms']==reports and shard['group_check_passed'] and shard['required_declarations']==rows,n+' shard')
    for j,name in enumerate(rows):
        d=g['dense_start']+(j if j<g['count'] else 0)
        count=1 if j<g['count'] else g['count']
        want=f'{name} : Packing35.CatalogRupCore.scan (Packing35.CatalogRupReview.step Packing35.CatalogRupReview.catalogDB Packing35.CatalogRupReview.catalogHints) {d} {count} = true'
        require(' '.join(types[name].split())==want, name+' concrete theorem type')
    seen.update(reports.keys())
final,final_types=parse_reports('A214294IndependentHelperAudit')
require(list(final)==final_names and final==receipt['final_axioms'],'final declarations')
seen.update(final.keys())
require(sum(seen.values())==20005 and len(seen)==19927,'complete report coverage')
require({x for x,v in seen.items() if v==2}==set(groups) and max(seen.values())==2,'78 summary duplicates')
require(set(coverage['observed_unique_names'])==set(seen) and coverage['complete_coverage_passed'] and set(seen)==set(expected),'coverage file')
require(' '.join(final_types[root].split())==root+' : Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519','final root type')

summary={'outcome':'verified complete concrete catalog refutation','repository':metadata['repo'],'commit':metadata['head'],'run':metadata['run'],'job':metadata['job']['id'],'artifact':metadata['artifact'],'zip_members':len(z.namelist()),
         'pins':pins,'sha256':{p:sha(read(p)) for p in ['research-helper-receipt.json','helper-request.json','compile-ledger.json','required-declarations.txt','audit-coverage.json','generated-manifest.json','source/CatalogAtomicRefutation35.lean','build/CatalogAtomicRefutation35.olean','A214294IndependentHelperAudit.jsonl']},'receipt_bytes':len(read('research-helper-receipt.json')),
         'counts':{'payload_modules':len(payload),'fresh_payload_modules':79,'inherited_payload_modules':8,'fresh_group_audits':78,'fresh_final_audits':1,'fresh_compiler_processes':158,'archived_object_record_pairs':166,'compiler_warning_messages_in_current_records':sum(r['warnings'] for r in record_rows),'individual_steps':len(steps),'group_summaries':len(groups),'root_theorems':1,'all_distinct_declarations':len(seen),'raw_axiom_reports':sum(seen.values()),'repeated_group_summaries':78,'final_audit_reports':len(final)},
         'checked_type':' '.join(final_types[root].split()),'root_axioms':final[root],
         'scope':'Unsatisfiability of 56,519 concrete catalog input clauses; geometric/physical interpretation, the full packing theorem, official checking and upstream acceptance are separate obligations.',
         'official_checked':receipt['official_checked'],'full_root_accepted':receipt['full_root_accepted'],'publication_ready':receipt['publication_ready']}
require(receipt['concrete_catalog_refutation_kernel_checked'] and receipt['helper_check_passed'] and not any(summary[k] for k in ('official_checked','full_root_accepted','publication_ready')),'verdict')
stash_json('record-inventory.json',record_rows)
(base/'research-helper-receipt.json').write_bytes(read('research-helper-receipt.json'))

# Decode the Lean terms independently of both upstream generators. NatTrie.get uses
# successive low bits: at depth d the right child fixes bit d to one.
def unpack_trie(filename, number, width):
    data=read('source/'+filename+'.lean').decode()
    body=data.split(':=\n',1)[1].split('\n\nend ',1)[0]
    tokens=re.compile(r'\(\.fork|\(\.leaf|0x[0-9a-f]+|\)|\s+')
    lex=iter(tokens.finditer(body))
    pos=0
    def take():
        nonlocal pos
        for t in lex:
            require(t.start()==pos,filename+' invalid token')
            pos=t.end()
            if not t[0].isspace():
                return t[0]
        return None
    slots={}
    mask=(1<<width)-1
    def parse(index,stride):
        op=take()
        if op=='(.fork':
            parse(index,2*stride)
            parse(index+stride,2*stride)
        else:
            require(op=='(.leaf' and index not in slots,filename+' invalid leaf')
            encoded=int(take(),16)
            size=encoded & 65535
            encoded >>= 16
            row=[]
            for _ in range(size):
                row.append(encoded&mask)
                encoded >>= width
            require(encoded==0, filename+' packed high bits')
            slots[index]=row
        require(take()==')',filename+' term boundary')
    parse(0,1)
    require(take() is None and pos==len(body) and set(slots)==set(range(number)),filename+' coverage')
    return [slots[i] for i in range(number)]

archive=read('catalog-certificate-source.tar.gz')
archive_meta=manifest['required_existing_archive']
require(git(archive)==archive_meta['blob'] and sha(archive)==archive_meta['sha256'] and len(archive)==archive_meta['bytes'],'raw input archive')
with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
    cnf=tar.extractfile('catalog-proof.cnf').read()
    lrat=tar.extractfile('catalog-proof.lrat').read()
require(sha(cnf)==generated['cnf_sha256'] and sha(lrat)==generated['lrat_sha256'],'certificate member hashes')
def decode_clause(row):
    return [(item>>1) if item&1 else -(item>>1) for item in row]
clauses=[decode_clause(row) for row in unpack_trie('CatalogInput35',56519,13)]
derived=[decode_clause(row) for row in unpack_trie('CatalogDerived35',19836,13)]
hints=unpack_trie('CatalogHints35',19836,17)
cnf_rows=cnf.splitlines()
require(cnf_rows.pop(0)==b'p cnf 2308 56519' and len(cnf_rows)==len(clauses),'CNF header')
for i,line in enumerate(cnf_rows):
    row=[int(v) for v in line.split()]
    require(row==[*clauses[i],0] and all(0<abs(v)<=2308 for v in clauses[i]),'CNF row '+str(i))
live={i+1:i for i in range(len(clauses))}
num=0
last=56519
for line in lrat.splitlines():
    words=line.split()
    if not words or words[0]==b'c':
        continue
    if words[1]==b'd':
        require(words[-1]==b'0','deletion terminator')
        for old in words[2:-1]:
            del live[int(old)]
        continue
    nums=list(map(int,words))
    orig=nums[0]
    split=nums.index(0,1)
    clause=nums[1:split]
    reasons=nums[split+1:-1]
    require(orig>last and nums[-1]==0 and all(0<abs(v)<=2308 for v in clause),'LRAT structure')
    require(clause==derived[num] and [live[x] for x in reasons]==hints[num], 'compiled row differs from LRAT at '+str(num))
    assignment={abs(lit):lit<0 for lit in clause}
    require(all(assignment[abs(lit)]!=(lit>0) for lit in clause),'tautological addition')
    require(bool(reasons) and all(h>0 for h in reasons),'nonpositive or empty hint')
    for nreason,prior in enumerate(hints[num],1):
        old=clauses[prior]
        unknown=[lit for lit in old if abs(lit) not in assignment]
        require(not any(assignment.get(abs(lit))==(lit>0) for lit in old if abs(lit) in assignment),'satisfied hint')
        if nreason==len(reasons):
            require(not unknown,'last hint is not a conflict')
        else:
            require(len(unknown)==1,'non-unit propagation')
            unit=unknown[0]
            assignment[abs(unit)]=unit>0
    live[orig]=len(clauses)
    clauses.append(clause)
    last=orig
    num+=1
require(num==19836 and len(clauses)==76355 and clauses[-1]==[] and last==95902,'final empty clause')
require(sum(map(len,hints))==1183030,'hint count')
for group in request['proof_groups']:
    s,c=group['start'],group['count']
    require(sum(map(len,hints[s:s+c]))==group['hints'],'group hint count')
summary['independent_numeric_replay']={'method':'decoded all three compiled Lean NatTrie sources at every in-range key, compared each row with DIMACS or LRAT-derived active dense IDs, replayed unique-unit propagation and a final conflict for every addition','input_clause_count':56519,'variables':2308,'positive_additions':num,'total_backward_hints':sum(map(len,hints)),'first_dense':56519,'last_dense':len(clauses)-1,'final_original_id':last,'final_clause':clauses[-1],'archive_sha256':sha(archive),'cnf_sha256':sha(cnf),'lrat_sha256':sha(lrat)}
summary['validation_script_sha256']=sha(Path(__file__).read_bytes())
stash_json('review.json',summary)
print(json.dumps(summary,indent=2))
