"""Factor a stock-candidate source into kernel-checked modules without changing its proofs."""
import argparse
from pathlib import Path
import re

from analytic_probes import render


def split(canonical, worker, project):
    render(canonical, worker/'lean', project)
    candidate, = (worker/'subgraph'/'proofs').glob('*.lean')
    text = candidate.read_text()
    prefix, database = text.split('\nnamespace W141\n\n\nprivate def cardRow0', 1)
    common = (project/'W141Generic.lean').read_text()
    assert common == ('import W141CanonicalStatement\n'+'\n'.join(prefix.splitlines()[2:])+
                      '\n\n#print axioms W141.completeOfQuotient\n')
    table, proofs = ('private def cardRow0'+database).split('set_option maxRecDepth', 1)
    assert table.count('private def representative (') == 1
    (project/'W141Database.lean').write_text(
        'import W141Generic\n\nnamespace W141\n\n'+
        table.replace('private def representative (','def representative (')+'end W141\n')
    proofs = 'set_option maxRecDepth' + proofs
    separate, combined = proofs.split('private theorem checkedRows ', 1)
    declarations = re.findall(
        r'(set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
        r'private theorem checkedRow(\d+) : quotientOK representative \d+ = true := by decide \+kernel)\n\n',
        separate)
    assert ''.join(d+'\n\n' for d,_ in declarations) == separate
    assert [int(i) for _,i in declarations] == list(range(35))
    imports = []
    for d, i in declarations:
        mod = f'W141CertRow{int(i):02d}'
        imports.append('import '+mod)
        (project/(mod+'.lean')).write_text('import W141Database\n\nnamespace W141\n\n'+
            d.replace('private theorem checkedRow','theorem checkedRow')+'\n\nend W141\n')
    assert combined.count('theorem OMA.solution :') == 1
    imports += ['import Mathlib.Data.Fintype.Basic','import Mathlib.Tactic.FinCases']
    (project/'W141Solution.lean').write_text('\n'.join(imports)+'\n\nnamespace W141\n\n'+
        'private theorem checkedRows '+combined+'\n#print axioms OMA.solution\n')
    print('35 original closed row declarations and the exact source-level theorem body preserved.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for label in ['canonical','worker','project']:
        p.add_argument(label,type=Path)
    args = p.parse_args()
    split(args.canonical,args.worker,args.project)
