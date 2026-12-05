"""Replace repeated numeric rewriting with a certified fold and a closed Boolean eligibility check."""
import argparse
from pathlib import Path
import re


def transform(folder, module, destination):
    text = (folder / (module + '.lean')).read_text()
    text = text.replace('module\n', 'module\npublic import ProjectionMaskCache\n', 1)
    text = text.replace('include hc\n', 'include hc\nopen Erdos132.Coverage.ProjectionMaskCache\n', 1)
    rows = re.findall(r'^@\[expose\] def row(\d+) : List .*? := \[(.*?)\]$', text, re.M)
    if not rows:
        raise ValueError('no concrete rows')
    for row, raw in rows:
        refs = re.findall(r'ref(\d+)', raw)
        fold = '(union_empty (blocked cols))'
        for ref in reversed(refs):
            fold = f'(union_cons mask{ref} {fold})'
        pat = rf'^(theorem union{row} : .*? := by)\n(?:  .*\n)+'
        text, count = re.subn(pat, '', text, flags=re.M)
        if count != 1:
            raise ValueError('missing union for row ' + row)
        finishing = f'  rw [union{row}] <;> rfl'
        if text.count(finishing) != 1:
            raise ValueError('missing final coverage equation for row ' + row)
        text = text.replace(finishing, f'  exact ProjectionMaskCache.cover {fold} (by rfl)')
        predicate = rf'^(theorem elig_row{row} : .+? := by)\n((?:  .*\n)+)'
        m = re.search(predicate, text, re.M)
        if not m:
            raise ValueError('missing eligibility data for row ' + row)
        calls = re.findall(r'^    change ProjectionPrefix\.First (.*)$', m[2], re.M)
        if len(calls) != len(refs):
            raise ValueError('missing projection key for row ' + row)
        expression = 'true'
        for call in reversed(calls):
            expression = f'(applicableTo {call} && {expression})'
        replacement = m[1] + '\n  apply applicable_rows\n  change ' + expression + ' = true\n  decide\n'
        text = text[:m.start()] + replacement + text[m.end():]
    destination.mkdir(exist_ok=True, parents=True)
    (destination / (module + '.lean')).write_text(text)
    print(module, len(rows), 'row certificates,', len(text.encode()), 'Lean source bytes')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path)
    p.add_argument('module')
    p.add_argument('destination', type=Path)
    args = p.parse_args()
    transform(args.folder, args.module, args.destination)
