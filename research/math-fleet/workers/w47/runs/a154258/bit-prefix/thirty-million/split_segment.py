"""Split independent page proofs to keep peak Lean-kernel memory bounded."""
from pathlib import Path
import re

def split_segment(path, record, group_limit=4):
    text = path.read_text()
    tag = path.stem.removeprefix('Segment')
    ns = f'A154258.SegmentedPrimeCover.B{tag}'
    options = 'set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n'
    first = text.index('private theorem check0')
    last = text.index('theorem prime_bits')
    data = f'Segment{tag}Data'
    flags = re.search(r'^def flags : Nat := 0x[0-9a-f]+$',text,re.M).group()
    files = {data: f'import BudgetShiftRows\nnamespace {ns}\n{flags}\nend {ns}\n'}
    checks = re.findall(r'private theorem check(\d+) : ([^\n]+)\n  rw \[trial_eq\d+\]\n  decide \+kernel',text[first:last])
    assert len(checks) == text[first:last].count('private theorem')
    width = int(re.search(r'testPrime flags \d+ (\d+)',text[first:last]).group(1))
    per_group = min(group_limit, 2 if width > 180_000 else 4)
    groups = []
    for i in range(0,len(checks),per_group):
        group = f'Segment{tag}Part{i:02d}'
        groups.append(group)
        head = f'import {data}\nimport TrialDivisors\nnamespace {ns}\n{options}'
        body = ''.join(f'theorem check{n} : {goal}\n  rw [trial_eq{n}]\n  decide +kernel\n' for n,goal in checks[i:i+per_group])
        files[group] = head+body+f'end {ns}\n'
    preface = ''.join('import '+g+'\n' for g in groups)
    name='Checked'+tag
    leaf = f"""theorem covers_inputs : Covers 196443 {record['start']} {record['end']} := by
  intro n lo hi
  exact ⟨{record['origin']},{record['lower']},{record['width']},flags,{record['qs']},shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
"""
    main_text = text[last:].replace('end '+ns, leaf+'end '+ns)
    files[name]=preface+'import CertifiedRange\nnamespace '+ns+'\n'+options+main_text
    for name, src in files.items():
        path.with_name(name+'.lean').write_text(src)
    return list(files)

if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('files',nargs='+',type=Path)
    args=parser.parse_args()
    for path in args.files:
        import json
        records=json.loads((path.parent/'segments.json').read_text())
        record=next(r for r in records if path.stem == 'Segment'+str(r['start']))
        print(' '.join(split_segment(path,record)))
