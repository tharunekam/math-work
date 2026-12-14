#!/usr/bin/env python3
"""Regression against the exact original report-producing AST, not fake proof data."""
import ast
import difflib
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
def binding(p):
    b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
                            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def direct_keys(path):
    tree=ast.parse(path.read_bytes())
    fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='shard_report_and_union')
    return sorted({n.slice.value for n in ast.walk(fn) if isinstance(n,ast.Subscript) and
                   isinstance(n.value,ast.Name) and n.value.id=='report' and
                   isinstance(n.slice,ast.Constant) and isinstance(n.slice.value,str)})
def main():
    producer=HERE.parent/'eligibility/receipt-only-authenticator.py'
    old=HERE/'frozen-v2/authenticate_final_receipt.py'
    new=HERE.parent/'controls/authenticate_final_receipt.py'
    assert binding(producer)['git_blob']=='0c0701aee264452fd47730e7698c1b79136daef2'
    assert binding(old)['sha256']=='02141424e46b0b89b7f1204530a73f072a5ed35687e0fb9cef70107e2dfb4841'
    tree=ast.parse(producer.read_bytes())
    assignments=[n for n in ast.walk(tree) if isinstance(n,ast.Assign) and
                 any(isinstance(t,ast.Name) and t.id=='report' for t in n.targets) and isinstance(n.value,ast.Dict)]
    assert len(assignments)==1
    keys=sorted(ast.literal_eval(k) for k in assignments[0].value.keys)
    before=sorted(set(direct_keys(old))-set(keys));after=sorted(set(direct_keys(new))-set(keys))
    assert before==['named_axiom_targets','strict_compile_kernel_pairs'] and after==[]
    old_text,new_text=old.read_text(),new.read_text()
    fixed_old='report["strict_compile_kernel_pairs"] == 68 and report["named_axiom_targets"] == 404,'
    fixed_new='report["strict_proof_authentication"]["strict_compile_kernel_pairs"] == 68 and\n                      report["strict_proof_authentication"]["named_axiom_targets"] == 404,'
    assert new_text.replace(fixed_new,fixed_old)==old_text
    assert old_text.count(fixed_old)==new_text.count(fixed_new)==1
    compile(new_text,str(new),'exec')
    patch=''.join(difflib.unified_diff(old_text.splitlines(keepends=True),new_text.splitlines(keepends=True),
               fromfile='frozen-v2/authenticate_final_receipt.py',tofile='authenticate_final_receipt.py'))
    patch_path=HERE/'original-shard-schema-fix.patch'
    with patch_path.open('x')as f:f.write(patch)
    report={'schema_version':1,'status':'PASS_EXACT_ORIGINAL_PRODUCER_SCHEMA_REGRESSION',
            'producer':binding(producer),'preserved_previous_reader':binding(old),'corrected_reader':binding(new),
            'producer_report_keys':keys,'old_consumer_missing_keys':before,'new_consumer_missing_keys':after,
            'all_consumer_direct_report_fields_present':True,'exact_two_nested_access_change_only':True,
            'nested_count_values_preserved':[68,404],'unchanged_later_bundle_counts_and_derived_totals':True,
            'patch':binding(patch_path),'reproducer':binding(Path(__file__)),
            'no_synthetic_native_report_created':True,'native_proof_or_artifact_authenticated':False,
            'original_reader_unchanged':True,'lean_executed':False}
    out=HERE/'original-shard-schema-regression.json'
    with out.open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
    print(json.dumps({'status':report['status'],'reader':binding(new),'report':binding(out)},sort_keys=True))
if __name__=='__main__':main()
