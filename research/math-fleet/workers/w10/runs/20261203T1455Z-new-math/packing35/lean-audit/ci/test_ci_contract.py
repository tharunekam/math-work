"""Synthetic receipt/parser and workflow checks; does not invoke Lean."""
from copy import deepcopy
from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import subprocess
import tempfile

import yaml

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('helper_checker', ROOT/'a214294-helper-check.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


def main():
    ast.parse((ROOT/'a214294-helper-check.py').read_text())
    request = checker.request(ROOT.parent)
    workflow = yaml.safe_load((ROOT/'w10-a214294-helper-check.yml').read_text())
    assert workflow['permissions'] == {'contents':'read'}
    assert workflow['jobs']['verify']['timeout-minutes'] == 90
    expected_packet = 'research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit'
    assert workflow['jobs']['verify']['env']['PACKET'] == expected_packet
    steps = workflow['jobs']['verify']['steps']
    assert set(s['uses'] for s in steps if 'uses' in s) == {
        'actions/checkout@11d5960a326750d5838078e36cf38b85af677262',
        'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02',
    }
    for step in steps:
        if 'run' in step:
            subprocess.run(['bash','-n'],input=step['run'],text=True,check=True)
    compiler_step = next(step['run'] for step in steps if '--network none' in step.get('run',''))
    assert '--read-only' in compiler_step
    assert '-v "$PWD/formal:$PWD/formal:ro"' in compiler_step
    assert '-v "$output:/out:rw"' in compiler_step
    assert 'tools/check.sh' not in compiler_step
    names = [name for module in request['modules'] for name in module['declarations']]
    assert len(names) == len(set(names)) == 47
    baseline_ledger = {
        'modules':[{'module':name,'kernel_compile_success':True} for name in checker.MODULES],
        'all_modules_compiled':True,
        'audit':{'kernel_compile_success':True},
        'runtime_pins_verified':True,
        'dependency_heads':{'mathlib':checker.PINS['mathlib_commit']},
    }
    baseline_messages = [json.dumps({'severity':'information','data':
        "'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"})
        for name in names]
    outcomes = []
    temp_parent = Path('/tmp/w10-180210011b6a-packing/lean-audit')
    temp_parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='ci-contract-',dir=temp_parent) as temporary:
        results = Path(temporary)
        checker.write_json(results/'helper-request.json',request)
        checker.write_json(results/'source-validation.json',{
            'source_pins_passed':True,'pins':checker.PINS,'evidence_commit':'synthetic-test-only',
        })
        scenarios = ['all_valid','nonzero_exit','missing_module','failed_module',
                     'missing_axiom_report','disallowed_axiom','malformed_json',
                     'compiler_error','unverified_runtime']
        for scenario in scenarios:
            ledger = deepcopy(baseline_ledger)
            messages = list(baseline_messages)
            code = 0
            if scenario == 'nonzero_exit':code = 124
            elif scenario == 'missing_module':ledger['modules'].pop()
            elif scenario == 'failed_module':ledger['modules'][2]['kernel_compile_success'] = False
            elif scenario == 'missing_axiom_report':messages.pop()
            elif scenario == 'disallowed_axiom':messages[-1] = messages[-1].replace('Quot.sound','sorryAx')
            elif scenario == 'malformed_json':messages.append('not-json')
            elif scenario == 'compiler_error':messages.append(json.dumps({'severity':'error','data':'synthetic'}))
            elif scenario == 'unverified_runtime':ledger['runtime_pins_verified'] = False
            checker.write_json(results/'compile-ledger.json',ledger)
            (results/'A214294HelperAudit.jsonl').write_text('\n'.join(messages)+'\n')
            report = checker.summarize(results,code)
            assert report['full_root_accepted'] is False
            assert report['research_helpers_only'] is True
            assert report['official_tools_check_sh_run'] is False
            assert report['helper_check_passed'] is (scenario == 'all_valid'),scenario
            outcomes.append({'synthetic_scenario':scenario,'passed':True})
    report = {'scope':'Synthetic receipt, Python/YAML syntax, shell syntax, immutable pins and offline-mount contract only; Lean not run',
              'theorem_count':len(names),'modules':checker.MODULES,'tests':outcomes,
              'static_workflow_checks_passed':True,'actual_helper_compilation_performed':False,
              'full_root_accepted':False,
              'files_sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                              for name in ['a214294-helper-check.py','helper-request.json',
                                           'w10-a214294-helper-check.yml','test_ci_contract.py']}}
    path = ROOT/'preparation-checks.json'
    checker.write_json(path,report)
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
