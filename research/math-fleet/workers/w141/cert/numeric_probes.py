"""Isolate reflected operations from the submitted certificate for pinned-kernel diagnostics."""
import argparse
from ast import literal_eval
from pathlib import Path
import re


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    text = args.source.read_text()
    chunks = text.split('\n\n')
    declarations = {}
    for chunk in chunks:
        match = re.search(r'(?m)^(?:private )?(?:abbrev|def|structure) ([\w.]+)(?= |\n)',chunk)
        if match:
            declarations[match[1]] = chunk[match.start():]
    required = ['named','Edges','growEdges','linked','neighbors','witnessed','Blockers','blockedIds',
                'allowed','oldChoices','wordLen','wordAt','decodePath','firstId','lastId','cycleWitness',
                'stateKey','QuotientRow','QuotientRow.blocks','relabelNames','copyOK','actionOK','quotientOK']
    row_names = [k for k in declarations if re.fullmatch(r'cardRow\d+', k)]
    assert row_names == [f'cardRow{i}' for i in range(len(row_names))]
    if 'sortedAction' in declarations:
        required.insert(required.index('actionOK'), 'sortedAction')
    required += row_names + ['representatives','representative']
    types = [literal_eval('('+re.search(r'⟨([^\n]*)⟩',declarations[n])[1].replace('#[','[')+')')
             for n in row_names]
    out = args.output
    out.mkdir(exist_ok=True,parents=True)
    intro = ('import Mathlib.Data.Finset.Powerset\nimport Mathlib.Data.Finset.Range\n'
             'import Mathlib.Data.Finset.SDiff\nimport Mathlib.Data.List.Chain\n\n'
             'namespace W141Probe\nopen Finset\n')
    base = '\n\n'.join([intro,*[declarations[n] for n in required],
                         'def rowRef (i : ℕ) : QuotientRow := representative i','end W141Probe'])+'\n'
    (out/'W141Numeric.lean').write_text(base)
    count = 0
    def goal(label, statement):
        nonlocal count
        count += 1
        (out/f'check{count:02d}_{label}.lean').write_text(
            'import W141Numeric\nopen W141Probe\nset_option maxRecDepth 100000 in\n'
            'set_option maxHeartbeats 0 in\nexample : '+statement+' := by decide +kernel\n')
    def subset(bits):
        return '(['+','.join(str(j) for j in range(20) if bits & (1<<j))+'] : List ℕ).toFinset'
    def natural_list(values):
        return '['+','.join('('+str(u)+','+str(v)+')' for u,v in values)+']'
    idx = next(i for i,r in enumerate(types) if r[4] and all(a%2 for _,a,_ in r[4]))
    n, edges, pivot, _, table = types[idx]
    key, action, _ = table[0]
    b = subset(key)
    adjacent = [j for j in range(n) if key&(1<<j)]
    new = [(pivot,j) for j in adjacent+list(range(n,n+4-len(adjacent)))]
    r=f'(rowRef {idx})'
    grown=f'(growEdges {r}.edges {pivot} {n} {b})'
    goal('mask',f'stateKey {b} = {key}')
    goal('grow',f'{grown} = {natural_list(edges+new)}')
    goal('path',f'cycleWitness {n+4-len(adjacent)} {grown} {action//2} = true')
    goal('choices',f'(oldChoices {n} {r}.edges {pivot} {r}.blocks).card = {len(table)}')
    goal('lookup',f'actionOK rowRef {idx} {r} {b} = true')
    j=next(i for i,x in enumerate(types) if any(a%2==0 and f for _,a,f in x[4]))
    key,_,_=next(t for t in types[j][4] if t[1]%2==0 and t[2])
    goal('copy',f'actionOK rowRef {j} (rowRef {j}) {subset(key)} = true')
    goal('complete_row',f'quotientOK rowRef {idx} = true')
    j=max(range(len(types)),key=lambda i:len(types[i][4]))
    goal('largest_row',f'quotientOK rowRef {j} = true')
    group = ['import W141Numeric','import Mathlib.Data.Fintype.Basic','import Mathlib.Tactic.FinCases',
             'open W141Probe','']
    for i in range(len(row_names)):
        group.extend(['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                      f'private theorem checked{i} : quotientOK rowRef {i} = true := by decide +kernel', ''])
    group.extend([f'theorem allNumericRows (i : Fin {len(row_names)}) : quotientOK rowRef i = true := by',
                  '  fin_cases i', *[f'  · exact checked{i}' for i in range(len(row_names))],
                  '', '#print axioms allNumericRows', ''])
    (out/'check09_all_rows.lean').write_text(chr(10).join(group))
    # Each proof has its own elaboration process; the final theorem imports all
    # the resulting constants and covers exactly the same finite index type.
    for i in range(len(row_names)):
        module = f'W141Row{i:02d}'
        (out/(module+'.lean')).write_text(
            'import W141Numeric\nopen W141Probe\nset_option maxRecDepth 100000 in\n'
            'set_option maxHeartbeats 0 in\n'
            f'theorem {module}.verified : quotientOK rowRef {i} = true := by decide +kernel\n')
    combined = [f'import W141Row{i:02d}' for i in range(len(row_names))]
    combined += ['import Mathlib.Data.Fintype.Basic','import Mathlib.Tactic.FinCases', 'open W141Probe',
                 f'theorem allSplitRows (i : Fin {len(row_names)}) : quotientOK rowRef i = true := by',
                 '  fin_cases i', *[f'  · exact W141Row{i:02d}.verified' for i in range(len(row_names))],
                 '#print axioms allSplitRows', '']
    (out/'W141Split.lean').write_text('\n'.join(combined))
    print(f'{len(row_names)} literal rows, {count} targeted checks and one full-database theorem')


if __name__=='__main__':
    main()
