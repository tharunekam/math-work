"""Exhaust the selected third orbit of W102 sample 227's alternate two-host prefix."""
import argparse
from collections import Counter
import hashlib
import importlib.util
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

BASE = 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
SAMPLE = 'fe064aa237be8335a047762e00efb01165a784888a72163833fedffd4b622bf7'
PREFIX = '1fd3ad6e0b98accddb540e98b5e8d50b902862d700d265a767d9e0758e8043e2'
PARENT = 'sample-227-alternate-two-host.json'
UNSIGNED_PER_CHUNK = 32
HERE = Path(__file__).resolve().parent
INPUTS = (PARENT, 'rigid-bose-screen.json', 'host-existence-scan.json',
          'screen-one-bose-orbit.py', 'bose-hosts.py', 'verify-filtered-bose.py',
          'check-plane-classes.cpp', 'check-partial-hulls.cpp', 'vector-host-availability.hpp')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load_driver(root):
    spec = importlib.util.spec_from_file_location('w102_orbit', root / 'screen-one-bose-orbit.py')
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    return driver


def validate_chunk(saved, identity, orbit, choices, start, end, pg, parent):
    require(saved['identity'] == identity and saved['signed_range'] == [4*start, 4*end],
            'Chunk belongs to a different input, program or interval')
    expected = [[v, a, i, j] for _, _, _, v, a in choices[start:end]
                for i, j in product(range(2), repeat=2)]
    rows = saved['witnesses']
    require([r[:4] for r in rows] == expected, 'Witness rows do not cover the ordered interval')
    outcomes = Counter(f'{r[4]}:{r[5]}' for r in rows)
    require(saved['outcomes'] == dict(outcomes), 'Outcome summary differs from witness rows')
    survivors = saved['survivors']
    passed = [r for r in rows if r[5] == 0]
    require(len(survivors) == len(passed), 'Survivor count differs from witness rows')
    for rec, row in zip(survivors, passed):
        v, a, i, j, stage, _, details = row
        host = {'orbit': orbit, 'vertex_a': list(pg[a]), 'vertex_v': list(pg[v]), 'signs': [i,j]}
        require(stage == 'survived' and rec['host'] == host and rec['global_necessary_checks'] == details
                and rec['independent_local_replay']['vector_hosts'] == 3
                and rec['independent_local_replay']['every_triangle_class_passes_forced_join_test'] is True,
                'Survivor identity or independent replay differs')
    require(saved['starting_local_replay'] == parent['independent_local_replay'],
            'Initial independent local replay differs')
    require(re.fullmatch(r'[0-9a-f]{64}', saved['checker_binary_sha256']) is not None,
            'Missing checker binary digest')


def save(out, name, obj, publish):
    path = out / name
    data = encode(obj)
    if path.exists():
        require(path.read_bytes() == data, f'Conflicting local artifact: {name}')
    else:
        with tempfile.NamedTemporaryFile(dir=out, delete=False) as tmp:
            tmp.write(data)
        Path(tmp.name).replace(path)
    if publish:
        subprocess.run([sys.executable, str(HERE/'publish.py'), str(path)], check=True)


def run(args):
    root, out = args.inputs.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require(sys.flags.optimize == 0 and not os.environ.get('PYTHONOPTIMIZE'),
            'The independent verifier requires Python assertions')
    driver = load_driver(root)
    base = driver.make_base(227)
    parent = driver.read(root/PARENT)
    hosts = driver.read_hosts(root/PARENT, 227, base)
    require(driver.fingerprint(base['catalogue']) == parent['sample_sha256'] == SAMPLE
            and driver.fingerprint(hosts) == PREFIX, 'Unexpected catalogue or alternate prefix')
    table_hashes = {n: sha((root/n).read_bytes()) for n in INPUTS}
    require(sha(encode(table_hashes)) == 'b1125ed1f52defb09570af8a425f7cd9060dc57378db48516639b924f270fd96',
            'Inputs differ from the pinned worker commit')
    compile_cmd = ['g++', '-O1', '-std=c++17', '-shared', '-fPIC']
    cutoff = time.monotonic() + 55*60
    with tempfile.TemporaryDirectory(prefix='w102-hosts-') as td:
        tmp = Path(td)
        plan = tmp/'base.json'
        plan.write_text(json.dumps(base))
        binary = tmp/'check.so'
        subprocess.run([*compile_cmd, str(root/'check-plane-classes.cpp'), '-o', str(binary)], check=True)
        compiler = subprocess.check_output(['g++','--version'], text=True).splitlines()[0]
        tools, candidates = driver.options_after(plan, hosts)
        orbit = min(candidates, key=lambda i: (len(candidates[i]), i))
        choices = sorted(candidates[orbit], key=lambda item: (item[3], item[4]))
        require(len({(c[3],c[4]) for c in choices}) == len(choices), 'Duplicate unsigned placement')
        identity = {'base_commit': BASE, 'sample_index': 227, 'sample_sha256': SAMPLE,
                    'input_host_sha256': PREFIX, 'sources_sha256': table_hashes,
                    'wrapper_sha256': sha(Path(__file__).read_bytes()), 'orbit': orbit,
                    'unsigned_counts': {str(i): len(options) for i,options in candidates.items()},
                    'unsigned_order_sha256': sha(encode([[c[3],c[4]] for c in choices])),
                    'unsigned_per_chunk': UNSIGNED_PER_CHUNK}
        # The canonical checker computes its orbit from options_after. Give it the
        # exact consecutive slice of the globally selected orbit; all checks and
        # survivor reconstruction still execute in its original screen function.
        counts, artifacts, surviving = Counter(), {}, []
        for start in range(0, len(choices), UNSIGNED_PER_CHUNK):
            end = min(start + UNSIGNED_PER_CHUNK, len(choices))
            name = f'placements-{4*start:06d}-{4*end:06d}.json'
            path = out/name
            if path.exists():
                saved = json.loads(path.read_bytes())
                print(f'Resuming from {name}', flush=True)
            else:
                if time.monotonic() >= cutoff:
                    raise SystemExit('Time budget reached with all completed chunks published. Rerun to resume.')
                driver.options_after = lambda _base, _prefix: (tools, {orbit: choices[start:end]})
                chunk = driver.screen(227, root/PARENT, 0, binary)
                require(chunk['enumeration_exhausted'] and chunk['signed_placements_checked'] == 4*(end-start)
                        and chunk['sample_sha256'] == SAMPLE and chunk['input_host_sha256'] == PREFIX,
                        'Canonical checker returned a partial or unrelated slice')
                saved = {k: chunk[k] for k in ('starting_local_replay','outcomes','witnesses','survivors')}
                # Normalize tuple fields to the persisted JSON type before validation.
                saved = json.loads(encode(saved))
                saved.update(identity=identity, signed_range=[4*start,4*end],
                             checker_binary_sha256=chunk['checker_sha256'], compiler=compiler,
                             compile_flags=compile_cmd, source_run_commit=os.environ.get('GITHUB_SHA'),
                             actions_run=os.environ.get('GITHUB_RUN_ID'), attempt=os.environ.get('GITHUB_RUN_ATTEMPT'))
            validate_chunk(saved, identity, orbit, choices, start, end, tools['PG'], parent)
            if not path.exists():
                save(out, name, saved, args.publish)
            artifacts[name] = sha(path.read_bytes())
            counts.update(saved['outcomes'])
            for rec in saved['survivors']:
                surviving.append({'hosts': hosts + [rec['host']], 'receipt': name,
                                  'global_necessary_checks': rec['global_necessary_checks']})
        require(sum(counts.values()) == 4*len(choices), 'Incomplete union of intervals')
        summary = {'identity': identity, 'chunks_sha256': artifacts, 'outcomes': dict(counts),
                   'signed_placements': 4*len(choices), 'signed_placements_checked': sum(counts.values()),
                   'surviving_prefixes': surviving, 'enumeration_exhausted': True,
                   'frozen_assignment_excluded_by_this_orbit': not surviving,
                   'ambient_completion_proved': False}
        save(out, 'summary.json', summary, args.publish)
        print(f'Exhausted {4*len(choices)} signed placements on orbit {orbit}; {len(surviving)} surviving extensions.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs', required=True, type=Path, help='constructions directory from pinned BASE')
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--publish', action='store_true', help='publish immutable receipts to W102')
    run(p.parse_args())
