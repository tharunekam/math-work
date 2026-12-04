"""Verify a downloaded successful standalone sponsor evidence ZIP without re-running Lean."""
import hashlib,json,pathlib,sys,zipfile
f=pathlib.Path(sys.argv[1]);commit,expected_hash=sys.argv[2:4]
h=lambda b:hashlib.sha256(b).hexdigest()
assert h(f.read_bytes())==expected_hash
with zipfile.ZipFile(f) as z:
 ns=z.namelist(); assert len(ns)==len(set(ns))
 get=lambda n:json.loads(z.read(n+'.json'))
 sums={n.removeprefix('./'):d for d,n in (l.split(None,1) for l in z.read('SHA256SUMS').decode().splitlines())}
 assert set(ns)==set(sums)|{'SHA256SUMS'}
 for n,d in sums.items():assert h(z.read(n))==d
 r,req=get('result'),get('request')
 assert r['github_sha']==r['evidence_commit']==commit and r['sponsor_commit']=='9cf48d591785a51168f591c763de379ae7bb22b6'
 assert r['sponsor_research_kernel_checked'] and r['same_site_definition_guard']
 assert r['official_sponsor_prize_verdict']==r['official_oma_verdict']==None and not r['full_target_proved'] and not r['upstream_merged']
 assert get('compiler')['binaries_sha256']['lean']=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
 assert get('compiler')['release_archive_sha256']=='7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d'
 assert get('runtime-before')==get('runtime-after') and get('inputs-before')==get('inputs-after')
 gs=z.read('AuditGuard.lean').decode().splitlines();out=[json.loads(l) for l in z.read('axiom-audit.stdout.log').decode().splitlines() if l];assert all(l.get('severity')!='error' for l in out)
 assert any('cell t ((k : Int) - u) ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell u ((k : Int) - u)' in l and 'Iff.rfl' in l for l in gs)
 expected_sets={
  '511aaf91f6b79a31d93a08f5ce54b1d0ab00b84531a42431906b591bd288f78b':{'fixed_lag_band','all_late_past_hit','all_late_past_hamming'},
  '6ffbbae5b8d4d43309ffbdc3345dbbb7f2fd37fa093f22b17681a79c15a25caa':{'fixed_lag_band','all_late_past_hit','all_late_past_hamming','visible_epoch_windows_distinct'},
 }
 expected=expected_sets[h(z.read('request.json'))]
 assert {v.rsplit('.',1)[1] for v in r['checked_worker_declarations']}==expected
 reps=get('axiom-reports');assert len(reps)==len(req['declarations'])==len({d['nonce'] for d in reps})==2+len(expected)
 for a,d in zip(reps,req['declarations']):
  assert a['type_guard_compiled'] and a['name']==d['name'] and a['expected_type']==d['expected_type']
  assert 'example : ('+d['expected_type']+') := @_root_.'+d['name'] in gs
  assert gs[a['report_line']-1]=='#print axioms _root_.'+d['name'] and a['marker_line']<a['report_line']
  def key(m,line):return m.get('severity')=='information' and m.get('pos',{}).get('line')==line
  assert len([m for m in out if key(m,a['marker_line']) and m['data']==a['nonce']])==1
  assert len([m for m in out if key(m,a['report_line']) and m['data'].rstrip()==a['raw_report'].rstrip()])==1
  assert set(a['axioms'])<={'Classical.choice','Quot.sound','propext'}
 assert set(r['checked_worker_declarations'])=={d['name'] for d in req['declarations'] if d['origin']=='worker_wrapper'}
 assert set(r['checked_existing_sponsor_prerequisites'])=={d['name'] for d in req['declarations'] if d['origin']=='sponsor_prerequisite'}
 assert 'MathFleetW21Rule30.SponsorBands.all_late_past_hamming' in r['checked_worker_declarations']
 for m in req['modules']:assert h(z.read('sources/'+m['source_path']))==m['sha256']
 compiled=0;exits=0
 for n in ns:
  if n.endswith('.invocation.json'):
   inv=json.loads(z.read(n));assert inv['exit_code']==0 and not inv['timed_out'] and not inv['aggregate_rss_limit_hit'];exits+=1
   if n.startswith('dependency-') or n.startswith('sponsor-dep-'):compiled+=1
 deps=get('sponsor-import-closure');assert len(deps)==len({m['module'] for m in deps})==25
 ret={'original_files':len(ns),'checked_manifest_entries':len(sums),'all_recorded_commands_passed':exits,'sponsor_source_modules':len(deps),'worker_modules':len(req['modules']),'worker_declarations':r['checked_worker_declarations'],'antecedents':r['checked_existing_sponsor_prerequisites'],'source_commit':commit,'sponsor_pin':r['sponsor_commit'],'lean_version':r['lean_version'],'zip_sha256':expected_hash,'same_site_guard_checked':True,'axioms':r['axiom_union'],'root_proved':False}
 print(json.dumps(ret))
