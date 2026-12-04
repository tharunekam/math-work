#!/usr/bin/env python3
"""Focused read-only proof-delta/receipt verifier, with optional review output."""
import argparse, ast, difflib, hashlib, importlib.util, json, re, sys
from pathlib import Path
sys.dont_write_bytecode = True
P = Path(__file__).resolve().parent
W = P.parent
OLD = W / 'c3333-cross-fold-preparation-v2'
RAW = '11982f86712043144233f8c4f24aa3870c2adb467b17ed488651f67244e1d0ac'
NEW = '2522ef6ac67d3b6db7b626a0a0dd471ecf942150528f63aa2bad95c8f8f4f4ac'
PRIOR = '203ac223a69f21ec7f6bb9ad732e4d1619be3b3f5cc74c1096ef7272fcb927b9'
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f): return json.loads(f.read_text())
def mf(folder):
    rows=read(folder/'MANIFEST.json')['files']; names=set()
    for x in rows:
        rel=Path(x['path']); assert not rel.is_absolute() and '..' not in rel.parts and x['path'] not in names
        names.add(x['path']); f=folder/rel; assert f.is_file() and not f.is_symlink() and f.stat().st_size==x['bytes'] and sha(f)==x['sha256']
    assert {str(f.relative_to(folder)) for f in folder.rglob('*') if f.is_file()}==names|{'MANIFEST.json'}
    return {'sha256':sha(folder/'MANIFEST.json'),'bound_files':len(names)}
def main():
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--output',type=Path); ap.add_argument('--check-manifest',action='store_true'); args=ap.parse_args(); c={}
    for f in P.rglob('*.json'):read(f)
    ast.parse(Path(__file__).read_text()); f=P/'CrossFold35Review.lean'; o=P/'reference/CrossFold35Review.v2.lean'
    assert sha(f)==NEW and sha(o)==PRIOR and f.stat().st_size==11003 and o.stat().st_size==10989
    assert o.read_bytes()==(OLD/'CrossFold35Review.lean').read_bytes()
    needle=b'          rw [parts.1, ih (bound + 2) rest parts.2]\n'
    assert o.read_bytes().count(needle)==1 and f.read_bytes()==o.read_bytes().replace(needle,needle+b'          rfl\n',1)
    assert sha(P/'source.diff')=='6b0bf836798df736f701498a696c2871103b7746e38ee21c22bcd036a4820eca'
    assert (P/'source.diff').read_text()==''.join(difflib.unified_diff(o.read_text().splitlines(True),f.read_text().splitlines(True),fromfile='CrossFold35Review.v2.lean',tofile='CrossFold35Review.v3.lean'))
    c['exact_one_fourteen_byte_rfl_line_all_other_source_bytes_unchanged']='PASS'
    driver=W/'hosted-lean-cross-fold-v3/run_hosted.py'; assert sha(driver)=='3d8c2d95a3b85e8e7242ae621f0a2628f9ec4e61b4e65001db9ae99691cf6e3b'
    spec=importlib.util.spec_from_file_location('fold_v3_pinned_policy',driver);d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    inv=read(P/'theorem-inventory.json')['theorems'];assert len(inv)==len(set(inv))==13 and d.source_policy(f)['declared_theorems']==d.source_policy(o)['declared_theorems']==inv
    assert (P/'theorem-inventory.json').read_bytes()==(OLD/'theorem-inventory.json').read_bytes()
    assert re.findall(r'^#print axioms (\S+)$',f.read_text(),re.M)==[n.rsplit('.',1)[1] for n in inv]
    c['same13_statements_definitions_data_imports_options_audit_and_source_policy']='PASS'
    rp=P/'reference/failed-cross-fold-v3-helper-receipt.json';assert sha(rp)==RAW and rp.stat().st_size==31267
    r=read(rp);assert r['evidence_commit']=='e9825e01f4ef448eedb895a9b91c0338109ba2bd' and r['request_sha256']==sha(W/'hosted-lean-cross-fold-v3/helper-request.json')
    assert r['helper_check_passed'] is False and r['kernel_compile_success'] is False and r['pinned_inputs_verified'] is True
    assert r['observed_axiom_report_count']==74 and r['diagnostic_audit_scope']=='successful_modules_only' and r['diagnostic_failed_modules']==['CrossFold35Review'] and r['diagnostic_skipped_modules']==[]
    row=r['compile_ledger']['modules'][-1];assert row['source_sha256']==PRIOR and row['exit_code']==1 and row['stopped_for'] is None and row['elapsed_seconds']==4.003649664999983 and row['timeout_seconds']==180
    assert row['json_parse_error_lines']==[] and len(row['compiler_errors'])==1; e=row['compiler_errors'][0]
    assert e['kind']=='Tactic.unsolvedGoals' and e['pos']=={'column':23,'line':155} and e['endPos']=={'column':51,'line':161} and e['data'].endswith('⊢ (true && true) = true')
    assert all(int(line.split()[1])==0 for k in ['before','after'] for line in row['cgroup_memory_events_'+k].splitlines())
    c['actual_v3_single_literal_residual_no_binder_errors_timeout_or_memory_events']='PASS'
    ip=P/'reference/failed-cross-fold-v3-artifact-integrity.json'; assert sha(ip)=='e25b80baa272709917ca8ec94901197add60538b2e38c6f586f3ef3fb68d0900'; a=read(ip)
    assert a['integrity_passed'] is True and a['run_id']==47295296843 and a['raw_receipt_sha256']==RAW and a['zip_bytes']==6030730 and a['zip_sha256']=='d11dc1dc8b83a4c0581c0538eb42eb6038c1c4a7fce98e35f700b6ed627d7abc'
    assert a['failed_or_skipped_modules_have_no_olean'] is True and a['axiom_report_count']==74
    c['full_artifact_integrity_verified_text_only']='PASS'
    req=read(W/'hosted-lean-cross-fold-v3/helper-request.json');rows={v['module']:v for v in r['compile_ledger']['modules']}
    for m in req['modules'][:-1]:
        assert rows[m['name']]['kernel_compile_success'] is True and rows[m['name']]['source_sha256']==m['sha256']
        assert all(n in r['axioms'] and set(r['axioms'][n])<=d.ALLOWED_AXIOMS for n in m['declarations'])
    c['seven_exact_dependencies_74_allowed_reports']='PASS'
    prov=read(P/'source-provenance.json');review=P/'SOURCE_REVIEW.json';assert sha(review)==prov['independent_source_review']['sha256'] and review.stat().st_size==prov['independent_source_review']['bytes']
    assert NEW in review.read_text() and RAW in review.read_text()
    assert sha(P/'reference/historical-v2-SOURCE_REVIEW.json')=='e91cedd41dd759079ee75ae1b682524225a854d63ac2c3fe19625ef837580bce'
    assert sha(P/'reference/failed-cross-fold-v3-result-analysis.json')=='463660e56db596284d927801fffb827a3f49b201c87619adcfce3154d34a13e7'
    assert 'wrong' in prov['historical_correction']['observed_result'] and prov['scope']['new_source_uncompiled'] is True and prov['scope']['kernel_checked'] is False
    c['honest_superseding_review_and_source_correction_prior_review_unchanged']='PASS'
    assert mf(OLD)['sha256']==sha(P/'reference/prior-source-MANIFEST.json')=='7b24619f7e1eeb3486c6f8e34d5c8e3914a205bff87256ae55bd8372229278ea'
    for f in P.rglob('*'):
        if f.is_file():assert f.suffix!='.zip' and re.search(rb'Automation_[0-9a-f]{32}',f.read_bytes()) is None
    c['predecessor_integrity_no_zip_or_private_tokens']='PASS'
    out={'status':'ONE_LINE_RFL_REPAIR_STATIC_PASS_UNCOMPILED','revision':3,'source_sha256':NEW,'theorem_count':13,'checks':c,'manifest_checked':mf(P) if args.check_manifest else None,'lean_executed':False,'kernel_checked':False,'controls_rerun':False,'network_requests':0,'official_checked':False,'full_root_accepted':False,'publication_ready':False}
    if args.output:args.output.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
