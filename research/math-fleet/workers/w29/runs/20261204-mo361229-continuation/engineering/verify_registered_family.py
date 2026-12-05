"""Reconcile complete upstream-checker receipts against the current registered proof family."""
import argparse
import base64
import hashlib
import io
import json
import runpy
import zipfile
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--require-complete', action='store_true',
                     help='Return a nonzero exit when some current files still lack an accepted official receipt.')
    args = cli.parse_args()
    root = Path(__file__).resolve().parents[1]
    candidates = root / 'reduction-candidate'
    receipts = root / 'receipts/official-registration'
    layout = json.loads((candidates / 'filing-layout.json').read_text())
    static = json.loads((receipts / 'fourteen-file-static-lint.json').read_text())['files']
    driver = runpy.run_path(str(root.parents[1] / 'verification-official-tree/driver.py'))
    sources = {f['upstream_path']: f for f in layout['files']}
    root_statement = layout['root_statement']
    ancestors = {}
    children = {}
    for name, row in sources.items():
        entry = static[name]
        lint = entry['stock_lint']
        check(lint['ok'] and not lint['errors'] and lint['file'] == name, 'Unvalidated registration: ' + name)
        check(digest((candidates / row['source']).read_bytes()) == entry['sha256'] == row['sha256'],
              'Stale source or static lint receipt: ' + name)
        chain = []
        current = name
        while current != root_statement:
            check(current in sources and current not in chain, 'Broken ancestor chain: ' + name)
            chain.append(current)
            current = static[current]['stock_lint']['prerequisite']
        ancestors[name] = chain
        children.setdefault(lint['prerequisite'], []).append(name)
    check(len(children.get(root_statement, [])) == 1, 'Expected one root reduction')
    for parent, immediate in children.items():
        if parent == root_statement:
            continue
        linter = static[parent]['stock_lint']
        slots = {linter['problem'] + '.H' + str(n + 1) for n in range(len(linter['hypotheses']))}
        covered = [Path(child).stem.rsplit('.R', 1)[0] if child.startswith('reductions/')
                   else Path(child).stem for child in immediate]
        check(set(covered) == slots and len(covered) == len(slots), 'Missing or repeated branch at ' + parent)
    for name in sources:
        if name.startswith('reductions/'):
            check(name in children, 'Undischarged reduction: ' + name)
    accepted = {}
    stale = []
    for file in sorted(receipts.glob('*/*.json')):
        envelope = json.loads(file.read_text())
        if envelope.get('verdict') != 'accepted':
            continue
        raw = base64.b64decode(envelope['receipt_zip_base64'], validate=True)
        check(digest(raw) == envelope['inner_sha256'], 'Receipt archive hash mismatch: ' + str(file))
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            def read(name):
                return json.loads(archive.read(name))
            for line in archive.read('SHA256SUMS').decode().splitlines():
                sha, key = line.split('  ', 1)
                check(digest(archive.read(key)) == sha, 'Damaged receipt member: ' + key)
            verdict = read('verdict.json')
            result = read('acceptance.json')
            case = read('case.json')
            path = result['path']
            check(verdict['verdict'] == 'accepted' and result['official_checker_exit'] == 0, 'Receipt failed')
            check(case['target'] == verdict['file'] == path and envelope['acceptance'] == result,
                  'Receipt target or acceptance mismatch')
            check(driver['blob_sha'](archive.read('statement.lean')) == layout['root_statement_git_blob'],
                  'Root statement mismatch')
            runtime = read('runtime.json')
            check(runtime['formal_commit'] == driver['FORMAL_COMMIT'] and runtime['packages'] == driver['PACKAGES']
                  and runtime['lake_manifest_sha256'] == driver['MANIFEST_SHA256'], 'Toolchain mismatch')
            check(driver['LEAN_COMMIT'] in read('compiler.json')['version'], 'Lean commit mismatch')
            check(driver['audited_axioms'](verdict, verdict['theorem']) == sorted(result['axioms']), 'Axiom mismatch')
            if path not in sources or set(case['files']) != set(ancestors[path]):
                stale.append(str(file.relative_to(root)))
                continue
            for key, pinned in case['files'].items():
                check(pinned['sha256'] == digest(archive.read('inputs/' + key)), 'Archived source hash mismatch')
            if any(info['sha256'] != sources[key]['sha256'] for key, info in case['files'].items()):
                stale.append(str(file.relative_to(root)))
                continue
            check(result['sha256'] == sources[path]['sha256'] and verdict['theorem'] == static[path]['stock_lint']['theorem'],
                  'Registered declaration or source mismatch')
            accepted[path] = {'receipt': str(file.relative_to(root)), 'run_url': envelope['run_url'],
                              'axioms': result['axioms'], 'source_sha256': result['sha256']}
    missing = sorted(set(sources) - set(accepted))
    print(json.dumps({'statement': root_statement, 'accepted': accepted, 'missing': missing,
                      'accepted_older_inputs': stale, 'all_current_sources_accepted': not missing}, indent=2))
    return int(args.require_complete and bool(missing))


if __name__ == '__main__':
    raise SystemExit(main())
