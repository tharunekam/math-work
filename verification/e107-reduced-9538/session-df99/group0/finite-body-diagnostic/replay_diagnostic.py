#!/usr/bin/env python3
"""Finite-definition diagnostic only; never a canonical or stock verdict.

Copies the literal parent definitions and unchanged Group0 reducer proof body.
Canonical import linkage is deliberately absent and remains a hosted obligation.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / 'baseline'
BUILD = ROOT / 'finite-diagnostic-v2'
BIN = Path('/workspace/scratch/81a636f26174/lean-runtime/elan/toolchains/leanprover--lean4---v4.33.1/bin')
PARENT = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2'
CHILD = PARENT + '_H1_R1'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    assert not BUILD.exists(), 'Use a new output directory for every replay'
    BUILD.mkdir()
    report = {
        'session_id': 'sess-20261214-0410-df99',
        'scope': 'literal finite definitions and new Group0 reducer body only',
        'canonical_import_closure_checked': False,
        'official_stock_accepted': False,
        'group_closed': False,
        'registered_target_proved': False,
        'status': 'running',
        'commands': [],
        'sources': {},
    }

    def save():
        (BUILD / 'receipt.json').write_text(json.dumps(report, indent=2) + '\n')

    def emit(module, text, provenance):
        path = BUILD / (module + '.lean')
        path.write_text(text)
        assert not re.search(r'^\s*(?:axiom\s|sorry\b|admit\b)', text, re.M)
        report['sources'][module] = {
            'sha256': sha(path.read_bytes()), 'bytes': path.stat().st_size,
            'provenance': provenance,
        }
        return path

    parent = (INPUT / 'quadrant.lean').read_text()
    marker = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem main :'
    assert parent.count(marker) == 1
    prefix, omitted = parent.split(marker, 1)
    assert prefix.startswith('import OMAReductions.')
    parent_body = prefix.split('\n', 1)[1]
    emit('E107Group0DiagnosticParentDf99',
         'import Init\n' + parent_body + '\nend ' + PARENT + '\n',
         {'input': 'baseline/quadrant.lean', 'input_sha256': sha(parent.encode()),
          'adaptation': 'replace first import with Init; omit original upstream semantic main; close original namespace',
          'preserved_definition_prefix_sha256': sha(parent_body.encode()),
          'omitted_suffix_sha256': sha((marker + omitted).encode())})

    intermediate = (INPUT / 'intermediate.lean').read_text()
    assert sha(intermediate.encode()) == '24390069d405e0cbcfec2df3b608b8f3f2933c05ab4c1b2fc616943fe29ec058'
    assert intermediate.splitlines()[0] == 'import OMAReductions.' + PARENT[len('OMA.'):]
    intermediate_body = intermediate.split('\n', 1)[1]
    emit('E107Group0DiagnosticIntermediateDf99',
         'import E107Group0DiagnosticParentDf99\n' + intermediate_body,
         {'input': 'baseline/intermediate.lean', 'input_sha256': sha(intermediate.encode()),
          'adaptation': 'replace first import with explicitly named diagnostic parent; all other bytes preserved',
          'preserved_body_sha256': sha(intermediate_body.encode())})

    definitions = prefix.split('private def packedCopy', 1)[1].split('\ndef H1 : Prop :=', 1)[0]
    definitions = 'private def packedCopy' + definitions
    contract = 'import E107Group0DiagnosticIntermediateDf99\n\nnamespace E107Group0DiagnosticContractDf99\n'
    contract += definitions
    contract += '''
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem reducer_literal_type :
    (∀ i : Nat, 0 ≤ i → i < 101 → RawRefuted i) →
    (∀ i : Nat, 101 ≤ i → i < 133 → RawRefuted i) →
    (∀ i : Nat, 133 ≤ i → i < 163 → RawRefuted i) →
    (∀ i : Nat, 0 ≤ i → i < 163 → RawRefuted i) := by
  exact @''' + CHILD + '''.main

end E107Group0DiagnosticContractDf99
#print axioms ''' + CHILD + '''.main
#print axioms E107Group0DiagnosticContractDf99.reducer_literal_type
'''
    emit('E107Group0DiagnosticContractDf99', contract,
         {'adaptation': 'independently stated exact literal interval contract using another verbatim copy of parent finite definitions'})

    env = dict(os.environ)
    env['PATH'] = str(BIN) + os.pathsep + env['PATH']
    env['LEAN_PATH'] = str(BUILD)
    report['lean_version'] = subprocess.check_output([str(BIN / 'lean'), '--version'], text=True).strip()
    report['compiler_sha256'] = sha((BIN / 'lean').read_bytes())
    report['kernel_sha256'] = sha((BIN / 'leanchecker').read_bytes())
    save()

    def run(label, command):
        out = BUILD / (label + '.stdout')
        err = BUILD / (label + '.stderr')
        started = time.time()
        with out.open('wb') as stdout, err.open('wb') as stderr:
            result = subprocess.run(command, cwd=BUILD, env=env, stdout=stdout,
                                    stderr=stderr, timeout=600)
        record = {'label': label, 'command': command, 'cwd': str(BUILD),
                  'elapsed_seconds': round(time.time()-started, 6), 'exit_code': result.returncode,
                  'stdout': out.name, 'stderr': err.name,
                  'stdout_sha256': sha(out.read_bytes()), 'stderr_sha256': sha(err.read_bytes())}
        report['commands'].append(record)
        save()
        print(json.dumps(record), flush=True)
        assert result.returncode == 0, label + ' failed; inspect full logs'
        assert not err.read_bytes(), label + ' emitted stderr'
        return out.read_text()

    try:
        for module in report['sources']:
            command = [str(BIN/'lean'), '--root=.', '-j1', '-M8000',
                       '-DElab.async=false', '-DwarningAsError=true',
                       '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '--json',
                       '-o', module+'.olean', module+'.lean']
            output = run(module+'-compiler', command)
            diagnostics = [json.loads(line) for line in output.splitlines() if line.strip()]
            assert all(row.get('severity') == 'information' for row in diagnostics), diagnostics
            if module.endswith('ContractDf99'):
                assert len(diagnostics) == 2
                names = [CHILD + '.main', 'E107Group0DiagnosticContractDf99.reducer_literal_type']
                for row, name in zip(diagnostics, names):
                    message = row.get('data', '')
                    match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", message, re.S)
                    assert match, row
                    axioms = [x.strip() for x in match.group(1).split(',') if x.strip()]
                    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, axioms
                    row['parsed_axioms'] = axioms
                report['axiom_diagnostics'] = diagnostics
            else:
                assert diagnostics == [], diagnostics
            output = run(module+'-kernel', [str(BIN/'leanchecker'), '-v', module])
            assert output.strip() == 'replaying ' + module, output
        report['status'] = 'finite-definition diagnostic passed; canonical gate still required'
    except Exception as error:
        report['status'] = 'diagnostic failed'
        report['failure'] = str(error)
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
