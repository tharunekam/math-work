"""Compile the actual arithmetic row and its finite terminal-catalog covering proof."""
import argparse
import gzip
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from generate_prune import lean_row

PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
PAYLOAD = '1d7785416d9fe38f65d27128f885800e5e8cd57d014149a67886f914f3acef76'
AXIOMS = '[propext, Quot.sound]'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run_checked(args, cwd, env, module, expected):
    argv = [str(args.lean), '-j1', '-DElab.async=false', '-DwarningAsError=true',
            '-o', module + '.olean', module + '.lean']
    result = subprocess.run(argv, env=env, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    output = result.stdout.splitlines()
    return dict(module=module, source_sha256=digest((cwd/(module+'.lean')).read_bytes()),
                command=argv, stdout=output, exit_code=result.returncode,
                checked=result.returncode == 0 and len(output) == len(expected)
                and all(any(line.endswith(needle) for line in output) for needle in expected))


def check_row(row, args, env, expected, material):
    w = row['w']
    module = f'WitegPruneRow{w}'
    catalog = f'WitegCatalog{w}'
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=f'h3-catalog-{w}-') as scratch:
        cwd = Path(scratch)
        env = {**env, 'LEAN_PATH': str(cwd) + os.pathsep + env['LEAN_PATH']}
        (cwd/(module+'.lean')).write_text(lean_row(row))
        arithmetic = run_checked(args, cwd, env, module,
            [f"'{module}.checked' depends on axioms: [propext]"])
        results = [arithmetic]
        if arithmetic['checked']:
            # The catalog emitter needs only these three exact input fields.
            mini = cwd/'catalog-input.jsonl.gz'
            with gzip.open(mini, 'wt') as stream:
                stream.write(json.dumps({key:row[key] for key in ('w','Z_exp','terminals')})+'\n')
            options = [] if w == 5849 else ['--literal-terms']
            cache = material/f'factors{w}.json'
            if cache.is_file():
                options += ['--factor-cache', str(cache)]
            subprocess.run([sys.executable, str(material/'make_terminallist_proof.py'), str(mini),
                            str(w), str(cwd/(catalog+'.lean')), *options], cwd=cwd, check=True,
                           stdout=subprocess.DEVNULL)
            catalog_file = cwd/(catalog+'.lean')
            donor = (args.module_dir/'WitegDonorFilter.lean').read_text()
            if expected['counts'].get('fermat', 0) and not donor.startswith('module\n'):
                # Lean 4.33 requires legacy-header importers for legacy dependencies.
                # Only the generated import block is adapted; theorem bodies stay intact.
                source = catalog_file.read_text()
                header, body = source.split('@[expose] public section\n', 1)
                assert header.startswith('module\nprelude\n')
                header = header.removeprefix('module\n').replace('public import ', 'import ')
                catalog_file.write_text(header + body)
            required = [f".{catalog}.audit{k}' depends on axioms: {AXIOMS}"
                        for k in range(0, expected['k_max'], 10)]
            required += [f"'{catalog}.prime_mem' depends on axioms: {AXIOMS}"]
            results.append(run_checked(args, cwd, env, catalog, required))
        return dict(w=w, elapsed_seconds=round(time.monotonic()-started,3),
                    checked=len(results) == 2 and all(r['checked'] for r in results),
                    k_max=expected['k_max'], i_max=expected['i_max'],
                    counts=expected['counts'], witness_sha256=expected['witness_sha256'], runs=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('reference', type=Path)
    parser.add_argument('receipts', type=Path)
    parser.add_argument('--lean', required=True, type=Path)
    parser.add_argument('--module-dir', required=True, type=Path)
    parser.add_argument('--shard', type=int, default=0)
    parser.add_argument('--shards', type=int, default=1)
    args = parser.parse_args()
    assert 0 <= args.shard < args.shards
    args.lean = args.lean.resolve()
    args.receipts.mkdir(parents=True, exist_ok=True)
    ref = json.loads(args.reference.read_bytes())
    assert ref['raw_archive_sha256'] == PAYLOAD and len(ref['rows']) == 922
    targets = {row['w']:row for row in ref['rows']}
    source_dir = Path(__file__).resolve().parent
    modules = args.module_dir.resolve()
    env = {**os.environ, 'LEAN_PATH':os.pathsep.join(x for x in (str(modules), os.getenv('LEAN_PATH')) if x),
           'LEAN_NUM_THREADS':'1'}
    version = subprocess.check_output([str(args.lean),'--version'], env=env, text=True).strip()
    assert PIN in version and '4.33.1' in version
    hasher = hashlib.sha256()
    with gzip.open(args.archive,'rb') as stream:
        for chunk in iter(lambda:stream.read(1024*1024),b''):
            hasher.update(chunk)
    assert hasher.hexdigest() == PAYLOAD
    sources = [source_dir/f for f in ('generate_prune.py','make_terminallist_proof.py','check_catalog_rows.py')]
    sources += [modules/f for f in ('WitegPruneArithmetic.lean','WitegDonorFilter.lean','WitegTerminalWitness.lean')]
    meta = dict(lean=version, archive_payload=PAYLOAD, numeric_reference=digest(args.reference.read_bytes()),
                source_hashes={p.name:digest(p.read_bytes()) for p in sources}, shard=args.shard, shards=args.shards)
    manifest = args.receipts/'inputs.json'
    if manifest.is_file(): assert json.loads(manifest.read_bytes()) == meta
    else: manifest.write_text(json.dumps(meta, indent=2)+'\n')
    logfile = args.receipts/'rows.jsonl'
    checked = set()
    if logfile.is_file():
        checked = {r['w'] for r in map(json.loads,logfile.read_text().splitlines()) if r['checked']}
    count = 0
    with gzip.open(args.archive,'rt') as stream, logfile.open('a', buffering=1) as out:
        for index,line in enumerate(stream):
            if index % args.shards != args.shard: continue
            row = json.loads(line)
            w = row['w']
            count += 1
            if w in checked: continue
            result = check_row(row, args, env, targets[w], source_dir)
            out.write(json.dumps(result, separators=(',',':'))+'\n')
            if result['checked']: checked.add(w)
            print(w, 'checked' if result['checked'] else 'failed', result['elapsed_seconds'], flush=True)
    if len(checked) != count: raise SystemExit(1)


if __name__ == '__main__':
    main()
