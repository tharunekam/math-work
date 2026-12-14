#!/usr/bin/env python3
"""Review the exact module-comment repair without relaxing any proof checks."""
import ast
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = HERE.parents[2]
PRUNED = ROOT / 'h3-work/pruning-independent-review-b3e8'
DOC = '''/-!
# Original contracts for a conditional E1052 prefix

This verification module checks the canonical conditional H3 type, the original
row obligations and counts, and all original literal certificate tables.
It supplies no concrete row closures and does not assert a complete H3 proof.
-/

'''


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def bind(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def header(source):
    nodes = [n for n in ast.parse(source).body if isinstance(n,ast.Assign) and
             any(isinstance(t,ast.Name) and t.id == 'CONTRACT_HEADER' for t in n.targets)]
    require(len(nodes) == 1, 'one explicit contract header')
    return ast.literal_eval(nodes[0].value), ast.get_source_segment(source,nodes[0].value)


def main():
    records = []
    variants = [
        ('base', BASE/'gate-check.py', BASE/'gate-manifest.json',
         BASE/'ConditionalSuffixContractB3e8.lean', HERE/'ConditionalSuffixContractB3e8.lean',
         'ConditionalSuffixContractB3e8.lean', '534a46e45bcab40a9ec9b314ae993fbe7c36b696',
         'eccb058cb97b6c473863e37fbc095b40173fe5b3','09c98bf74eb7df515b1f5da9b7e8babd8bd2ed45'),
        ('pruned', PRUNED/'check.py', PRUNED/'gate-manifest.json',
         PRUNED/'PrunedConditionalContractB3e8.lean', PRUNED/'PrunedConditionalContractDocumentedB3e8.lean',
         'PrunedConditionalContractB3e8.lean','7b841735ab9a24d6ff4cd943e0330eb369cf82c3',
         '61bb40023e9cb152f412a7de971c3e99aa3fc452','858ab6ab7e467a9ce0ab5ee1297f9511d88a45e7'),
    ]
    for label,old_driver_path,old_manifest_path,old_contract_path,new_contract_path,contract_name,ds,ms,cs in variants:
        old_driver = old_driver_path.read_bytes().decode()
        new_driver = (HERE/(label+'-check.py')).read_bytes().decode()
        manifest_bytes = (HERE/(label+'-gate-manifest.json')).read_bytes()
        new_manifest, old_manifest = json.loads(manifest_bytes),json.loads(old_manifest_path.read_bytes())
        old_contract, new_contract = old_contract_path.read_bytes(),new_contract_path.read_bytes()
        require(bind(new_driver.encode())['git_blob'] == ds, 'new immutable driver')
        require(bind(manifest_bytes)['git_blob'] == ms, 'new immutable manifest')
        require(bind(new_contract)['git_blob'] == cs, 'new immutable contract')
        previous_header,old_segment = header(old_driver)
        updated_header,new_segment = header(new_driver)
        first_blank = previous_header.index('\n\n') + 2
        require(updated_header == previous_header[:first_blank]+DOC+previous_header[first_blank:], 'only exact module comment inserted in constructor')
        require(new_driver.count(new_segment) == 1 and new_driver.replace(new_segment,old_segment,1) == old_driver,
                'all driver bytes outside CONTRACT_HEADER unchanged')
        insertion = old_contract.index(b'\n\n') + 2
        require(new_contract == old_contract[:insertion]+DOC.encode()+old_contract[insertion:], 'only exact module comment inserted in contract')
        require(new_contract.replace(DOC.encode(),b'',1) == old_contract, 'byte inverse to prior contract')
        require(len(new_contract)-len(old_contract) == 292, 'exact comment byte cost')
        require(len(re.findall(rb'^theorem ',new_contract,re.M)) == 27 and
                len(re.findall(rb'^#print axioms ',new_contract,re.M)) == 27, 'all original27 declarations/audits preserved')
        changed = json.loads(json.dumps(old_manifest))
        changed['package_files']['check.py'] = bind(new_driver.encode())
        changed['package_files'][contract_name] = bind(new_contract)
        require(changed == new_manifest, 'only driver and contract manifest bindings changed')
        tree = ast.parse(new_driver)
        selected = [n for n in tree.body if (isinstance(n,ast.FunctionDef) and n.name in {'need','literal_contract'}) or
                    (isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in
                     {'TABLES','COUNTS','CONTRACT_NAMESPACE','CONTRACT_HEADER'} for t in n.targets))]
        env = {'re':re,'hashlib':hashlib}
        exec(compile(ast.Module(body=selected,type_ignores=[]),'<source-only original-literal constructor>','exec'),env)
        reproduced,tables,names = env['literal_contract']((ROOT/'h3-inputs/H3Prefix0366.lean').read_bytes())
        require(reproduced == new_contract and len(tables) == 24 and sum(t['length'] for t in tables) == 922,
                'new header reproduces all922 original literal values exactly')
        require(names == new_manifest['required_axiom_reports'][contract_name.removesuffix('.lean')], 'unchanged exact audit names')
        records.append({'variant':label,'driver':bind(new_driver.encode()),'manifest':bind(manifest_bytes),
            'contract':bind(new_contract),'only_module_docstring_added':True,'comment_bytes':292,
            'all_other_driver_bytes_unchanged':True,'all_other_manifest_fields_unchanged':True,
            'all27_theorem_statements_proofs_and_audits_unchanged':True,'new_constructor_reproduced':True})
    report = {'schema':'e1052-contract-module-docstring-independent-review-v1',
        'reviewer':'/root/audit_prs','session_id':'sess-20261214-0606-b3e8',
        'status':'DOC_ONLY_REPAIR_REVIEW_PASSED_ACTUAL_HOSTED_RETRY_PENDING',
        'concrete_failure_addressed':'linter.style.moduleDocstring on the independent contract module in run49241967402',
        'strict_linter_kernel_axiom_resource_controls_unchanged':True,'variants':records,
        'Lean_commands_run':0,'whole_H3_proved':False,'stock_verdict':None,'ref_writes':0}
    (HERE/'docstring-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
