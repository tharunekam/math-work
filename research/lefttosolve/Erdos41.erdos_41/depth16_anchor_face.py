"""Check equality at 13/20 for rank 16 without searching the strict interior again."""
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import subprocess
import time

from depth15_hosted import PROBLEM, RECEIPTS, fingerprint, head, push_file, read_at


def direct(case):
    n, p, q, a_rank, anchor, second = (case[key] for key in
        ('n', 'p', 'q', 'anchor_rank', 'anchor', 'second'))
    row = [0]
    hits = 0
    witness = None

    def visit():
        nonlocal hits, witness
        if len(row) == n:
            hits += 1
            if witness is None:
                witness = row[:]
            return
        rank = len(row) + 1
        cap = p*rank**3//q
        chosen = anchor if rank == a_rank else second if rank == 2 and second >= 0 else None
        candidates = [chosen] if chosen is not None else range(row[-1]+1, cap+1)
        for x in candidates:
            if not row[-1] < x <= cap:
                continue
            row.append(x)
            sums = [sum(t) for t in itertools.combinations_with_replacement(row, 3)]
            if len(set(sums)) == len(sums):
                visit()
            row.pop()
    visit()
    return hits, witness


def main():
    fixtures = json.loads((PROBLEM/'Depth16AnchorFixtures.json').read_text())
    cpp = PROBLEM/'depth16_anchor.cpp'
    assert fingerprint(cpp) == fixtures['cpp_sha256']
    exe = Path(os.environ.get('RUNNER_TEMP', '.'))/'depth16_anchor'
    command = ['c++', '-std=c++17', '-O3', '-Wall', '-Wextra', str(cpp), '-o', str(exe)]
    subprocess.run(command, check=True)
    compiler = subprocess.check_output(['c++', '--version'], text=True).splitlines()[0]

    def invoke(n, p, q, rank, anchor, second, stop):
        argv = [str(exe.resolve()), *map(str, [n, p, q, rank, anchor, second, stop])]
        result = json.loads(subprocess.check_output(argv, text=True))
        assert [result[key] for key in ('n', 'p', 'q', 'anchor_rank', 'anchor', 'second',
                                        'stop_on_solution')] == [n,p,q,rank,anchor,second,stop]
        return result

    for c in fixtures['cases']:
        expect = (c['solutions'], c['first_witness'])
        assert direct(c) == expect
        r = invoke(*[c[x] for x in ('n', 'p', 'q', 'anchor_rank', 'anchor', 'second')], 0)
        assert (r['solutions'], r['first_witness']) == expect
    assert [k for k in range(1,17) if (13*k**3)%20 == 0] == [10]
    base = Fraction(13,20)
    next_price = min(Fraction(13*k**3//20+1,k**3) for k in range(1,17))
    assert next_price == Fraction(2194,3375)
    metadata = {'scope':'Inclusive rank-16 face a_10=650 at price 13/20',
                'source_commit':os.environ['GITHUB_SHA'], 'cpp_sha256':fingerprint(cpp),
                'binary_sha256':fingerprint(exe), 'compiler':compiler, 'compile':command,
                'fixture_cases':len(fixtures['cases']),
                'workflow':'https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID']}
    lower = RECEIPTS/'depth16-strict-13-20-independent-tally.json'
    metadata['strict_interior_receipt'] = str(lower)
    metadata['strict_interior_sha256'] = fingerprint(lower)
    states = []
    for second in range(1,6):
        out = RECEIPTS/f'depth16-anchor-650-second-{second}.json'
        saved = read_at(head(),out)
        if saved is not None:
            assert saved['cpp_sha256'] == metadata['cpp_sha256'] and saved['result']['second'] == second
        else:
            started = time.monotonic()
            result = invoke(16,13,20,10,650,second,1)
            row = result['first_witness']
            assert result['solutions'] in (0,1) and (result['solutions']==1) == (row is not None)
            if row is not None:
                assert len(row)==16 and row==sorted(set(row)) and row[:2]==[0,second] and row[9]==650
                assert max(Fraction(a,i**3) for i,a in enumerate(row,1)) == base
                assert len({sum(t) for t in itertools.combinations_with_replacement(row,3)}) == 816
            saved = dict(metadata, seconds=round(time.monotonic()-started,3), result=result)
            push_file(out,saved,f'Erdos41: inspect rank-16 equality face 650 at second point {second} (root 1 sorry)')
        states.append(saved)
        if saved['result']['solutions']:
            break
    witness = next((t['result']['first_witness'] for t in states if t['result']['solutions']),None)
    assert witness is not None or len(states)==5
    conclusion = 'Exact rank-16 minimum' if witness is not None else 'Strictly improved global rank-16 lower bound'
    bound = base if witness is not None else next_price
    final = dict(metadata, conclusion=conclusion, bound=str(bound), witness=witness,
                 fixed_seconds=[t['result']['second'] for t in states],
                 total_nodes=sum(sum(t['result']['nodes']) for t in states))
    push_file(RECEIPTS/'depth16-anchor-650-result.json',final,
              f'Erdos41: {conclusion.lower()} {bound} via the equality anchor (root 1 sorry)')
    print(json.dumps(final,indent=2),flush=True)


if __name__ == '__main__':
    main()
