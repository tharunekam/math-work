"""Match the three reduction and eight leaf verdicts to one exact H4 proof tree."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from read_receipt import verify
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / 'ready/manifest.json').read_text())


def namespace(reduction):
    return 'OMA.R_' + reduction.replace('.', '_')


def proof_tree():
    parent = DATA['problem']
    red = parent + '.R1'
    sub = [red + f'.H{j}.R1' for j in (1, 2)]
    cases = [s + f'.H{i}' for s in sub for i in range(1, 5)]
    assert set(r['path'] for r in DATA['reductions']) == {
        'reductions/' + name + '.lean' for name in [red, *sub]}
    assert [r['path'] for r in DATA['proofs']] == ['proofs/' + name + '.lean' for name in cases]
    parent_type = namespace(parent.rsplit('.', 1)[0]) + '.' + parent.rsplit('.', 1)[1]
    return red, sub, cases, parent_type


def statement():
    red, sub, cases, parent_type = proof_tree()
    lines = ['import OMAReductions.' + namespace(s)[4:] for s in sub]
    lines += ['', '/-! Composition of the eight exact case statements for the 16-point H4 signotope. -/', '',
              'theorem W129.eight_cases_suffice']
    for n, case in enumerate(cases, 1):
        s, name = case.rsplit('.', 1)
        lines.append(f'    (case{n} : {namespace(s)}.{name})')
    lines.extend([f'    : {parent_type} :=', '  '+namespace(red)+'.main',
                  '    ('+namespace(sub[0])+'.main case1 case2 case3 case4)',
                  '    ('+namespace(sub[1])+'.main case5 case6 case7 case8)', ''])
    return '\n'.join(lines)


def verify_all(artifacts):
    red, subs, cases, target = proof_tree()
    input_rows = json.loads(artifacts.read_text())
    if set(input_rows) != {str(g) for g in range(5)}:
        raise ValueError("all five original artifact groups are required")
    verified = {}
    for group in range(5):
        meta = input_rows[str(group)]
        archive = artifacts.parent / meta['file']
        stamp = verify(archive, meta['sha256'], group)
        if not stamp['all_accepted']:
            raise ValueError(f'group {group} has an unaccepted file')
        with ZipFile(archive) as z:
            for row in stamp['files']:
                path = Path(row['path'])
                v = json.loads(z.read(path.stem + '/verdict.json'))
                is_reduction = path.parent.name == 'reductions'
                if is_reduction:
                    base, hypothesis, _ = path.stem.rsplit('.', 2)
                    assert v['theorem'] == namespace(path.stem) + '.main'
                    assert len(v['hypotheses']) == (2 if path.stem == red else 4)
                else:
                    base, hypothesis = path.stem.rsplit('.', 1)
                    assert v['theorem'] == 'OMA.solution'
                assert v['target'] == namespace(base) + '.' + hypothesis
                verified[row['path']] = dict(source_sha256=row['sha256'],target=v['target'],theorem=v['theorem'],group=group)
    return {'problem':DATA['problem'],'target':target,'direct_proof':False,
            'distributed_case_proof_accepted':True,'stock_lean_run':47500521802,
            'source_commit':'3853caa01d8f5cfdee2718dd4302b3919ca1aeb7',
            'assembly_sha256':sha256(statement().encode()).hexdigest(),'artifacts':input_rows,'verdicts':verified}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_all(args.artifacts), indent=2) if args.artifacts else statement(),
          end='\n' if args.artifacts else '')
