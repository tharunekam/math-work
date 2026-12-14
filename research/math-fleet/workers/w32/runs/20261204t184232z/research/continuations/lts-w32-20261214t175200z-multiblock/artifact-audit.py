import json,zipfile,hashlib,pathlib,collections,re,sys
p=pathlib.Path(sys.argv[1]);z=zipfile.ZipFile(p)
r=json.loads(z.read('research-receipt.json'));m=json.loads(z.read('manifest.json'));msgs=[json.loads(line) for line in z.read('lean-messages.jsonl').splitlines() if line.strip()]
reports=[x for x in msgs if 'depends on axioms' in x.get('data','') or 'does not depend on any axioms' in x.get('data','')]
assert [re.match(r"^'([^']+)'",x['data']).group(1) for x in reports]==m['declarations']
assert len(reports)==len(m['declarations'])
assert r['success'] and not z.read('lean-stderr.log')
assert hashlib.sha256(z.read('Erdos661Helpers.lean')).hexdigest()==m['source_sha256']==r['source_sha256']
assert hashlib.sha256(z.read('Erdos661HelpersAudit.lean')).hexdigest()==r['audit_sha256']
assert hashlib.sha256(z.read('lake-manifest.json')).hexdigest()==r['lake_manifest_sha256']
assert all(x.get('severity') not in ('warning','error') for x in msgs)
for x in reports:
    a=re.search(r'depends on axioms:\s*\[([\s\S]*?)\]',x['data'])
    if a: assert set(y.strip() for y in a.group(1).split(','))<=set(['propext','Classical.choice','Quot.sound'])
    else: assert 'does not depend on any axioms' in x['data']
print(json.dumps({'zip_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'zip_bytes':p.stat().st_size,'testzip':z.testzip(),'entry_count':len(z.namelist()),'source_sha256':r['source_sha256'],'audit_sha256':r['audit_sha256'],'receipt_sha256':hashlib.sha256(z.read('research-receipt.json')).hexdigest(),'manifest_sha256':hashlib.sha256(z.read('manifest.json')).hexdigest(),'lean_messages_sha256':hashlib.sha256(z.read('lean-messages.jsonl')).hexdigest(),'manifest_count':len(m['declarations']),'actual_axiom_reports':len(reports),'exact_order_match':True,'axiom_free':sum('does not depend on any axioms' in x['data'] for x in reports),'severities':dict(collections.Counter(x['severity'] for x in msgs)),'stderr_bytes':len(z.read('lean-stderr.log')),'lean_exit':z.read('lean.exit').decode().strip(),'research_exit':z.read('research.exit').decode().strip(),'formal_commit':r['formal_commit'],'mathlib_commit':r['mathlib_commit'],'lean_version':r['lean_version'],'success':r['success'],'evidence_commit':z.read('evidence-commit.txt').decode().strip(),'statement_olean_sha256':z.read('statement-olean.sha256').decode().split()[0]},indent=2))
