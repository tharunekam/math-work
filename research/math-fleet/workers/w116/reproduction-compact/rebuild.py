"""Rebuild the submitted compact Lean sources from normalized geometric LRAT witnesses."""
import argparse
import base64
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def serial_rows(text):
    start = text.index('set_option maxRecDepth', text.index('private abbrev batch'))
    end = text.index('private theorem core_false', start)
    rows = re.findall(r'private theorem row(\d+) : (batch \d+ \d+ = true) := by decide \+kernel', text[start:end])
    tail = text[end:]
    for index, proposition in rows:
        use = f'  have s{index} := step '
        assert tail.count(use) == 1
        tail = tail.replace(use, f'  have row{index} : {proposition} := by decide +kernel\n' + use)
    return text[:start] + 'set_option maxRecDepth 10000 in\nset_option maxHeartbeats 12000000 in\n' + tail


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output', type=Path)
    ap.add_argument('--support', type=Path, default=HERE.parent/'reproduction')
    ap.add_argument('--parent', type=Path, required=True)
    ap.add_argument('--template', type=Path, required=True)
    ap.add_argument('--extract', type=Path, help='Export the normalized witnesses from an existing Lean packet.')
    args = ap.parse_args()
    support = args.support.resolve()
    sys.path.insert(0, str(support))
    from case_spec import CaseSpec
    from finite_case import generate
    from four_cases import config
    from generate_proof import canonical_orig, endmatter, make_data, preamble, read_template
    from trim_lrat import main as strict_replay
    from verify_payload import check, unpack, unpack_table

    template = read_template(args.template)
    parent_hash = json.loads((support/'sources.json').read_text())['parent_sha256']
    assert sha(args.parent.read_bytes()) == parent_hash
    expected = json.loads((HERE/'manifest.json').read_text())
    original_case = json.loads((support/'w116.json').read_text())
    args.output.mkdir(parents=True, exist_ok=True)
    report = {}
    for i, signs in enumerate(itertools.product([False, True], repeat=2), 1):
        cfg = config(i, signs, original_case)
        working = args.output/f'audit-H{i}'
        working.mkdir(exist_ok=True)
        (working/'case.json').write_text(json.dumps(cfg))
        case = CaseSpec.load(working/'case.json')
        dest = 'proofs/'+case.problem+'.lean'
        known = expected[dest]
        witness_path = HERE/f'H{i}.lrat.json.gz.b64'
        if args.extract:
            source = (args.extract/dest).read_text()
            assert sha(source.encode()) == known['sha256']
            initial, learned, hints = [unpack_table(source,n) for n in ('originalTable','learnedTable','hintTable')]
            originals = [initial(k) for k in range(known['certificate']['original_rules_verified'])]
            steps = []
            for k in range(known['certificate']['learned_rows_verified']):
                lits = [(v>>1)*(1 if v&1 else -1) for v in unpack(learned(k),11)]
                steps.append([lits,list(unpack(hints(k),14))])
            witness_path.write_bytes(base64.b64encode(gzip.compress(json.dumps([originals,steps], separators=(',',':')).encode(),mtime=0))+b'\n')
        originals, steps = json.loads(gzip.decompress(base64.b64decode(witness_path.read_bytes())))
        wanted = set(originals)
        assert len(wanted) == len(originals)
        anchors = [a.key for a in case.anchors]
        matched, count = {}, 0
        for kind, points, lits in generate(case):
            count += 1
            row = dict(kind=kind, points=points, lits=lits)
            key = canonical_orig(row, anchors)
            if key in wanted:
                assert key not in matched
                matched[key] = row
        assert count == 146338 and matched.keys() == wanted
        with (working/'clauses.jsonl').open('w') as meta, (working/'input.cnf').open('w') as cnf:
            print('p cnf', 560, len(originals), file=cnf)
            for n, key in enumerate(originals, 1):
                row = matched[key]
                print(json.dumps(dict(id=n, **row), separators=(',',':')), file=meta)
                print(*row['lits'], 0, file=cnf)
        with (working/'proof.lrat').open('w') as proof:
            for n, (lits, hints) in enumerate(steps, len(originals)+1):
                print(n, *lits, 0, *hints, 0, file=proof)
        strict_replay(working)
        src = serial_rows(preamble(template,case) + make_data(working,case) + endmatter(template,case))
        data = src.encode()
        assert sha(data) == known['sha256'] and len(data) == known['bytes'], dest
        assert check(case, working, src) == known['certificate']
        out = args.output/dest
        out.parent.mkdir(exist_ok=True)
        out.write_bytes(data)
        report[dest] = dict(sha256=sha(data), bytes=len(data), geometric_clauses=count,
                            strict_RUP=json.loads((working/'verification.json').read_text()),
                            witness_sha256=sha(witness_path.read_bytes()))
    subprocess.run([sys.executable, str(support/'build_reduction.py'), str(args.parent), str(args.output/'reductions')], check=True)
    for path, known in expected.items():
        if path.startswith('reductions/'):
            data=(args.output/path).read_bytes()
            assert sha(data)==known['sha256'] and len(data) == known['bytes']
            report[path] = dict(sha256=sha(data), bytes=len(data), parent_sha256=parent_hash)
    assert report.keys()==expected.keys()
    (args.output/'reconstruction.json').write_text(json.dumps(report, indent=2)+'\n')
    print('All five production source SHA-256s matched.', flush=True)

if __name__ == '__main__':
    main()
