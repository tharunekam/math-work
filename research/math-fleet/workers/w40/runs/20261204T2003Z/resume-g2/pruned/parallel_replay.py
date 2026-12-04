"""Check the signed pruned trees against the exact CNFs by simultaneous propagation."""
from pathlib import Path
import hashlib
import json
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'parallel'))
from replay_boards import replay

def positive_order(tokens):
    value = next(tokens)
    if value == 0:
        return [0]
    a, b = positive_order(tokens), positive_order(tokens)
    if value < 0:
        a, b = b, a
    return [abs(value), *a, *b]

def main():
    rows = []
    with tempfile.TemporaryDirectory() as directory:
        for n, name in enumerate(('h1-long.tree', 'h2-long.tree', 'h3-long.tree', 'h4.tree'), 1):
            path = HERE / name
            toks = iter(map(int, path.read_text().split()))
            positive = positive_order(toks)
            assert next(toks, None) is None
            normalized = Path(directory) / name
            normalized.write_text(' '.join(map(str,positive))+'\n')
            record = replay(HERE.parent.parent/'sat'/'canonical-cases'/f'h{n}.cnf',normalized)
            record.update(case=n, signed_tree_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
            rows.append(record)
            print(n, record['leaves'], len(record['cumulative_refuted']),flush=True)
    (HERE/'parallel-replay.json').write_text(json.dumps(rows,indent=2)+'\n')

if __name__ == '__main__':
    main()
