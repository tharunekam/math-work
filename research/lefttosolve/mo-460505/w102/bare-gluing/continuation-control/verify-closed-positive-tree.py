"""Verify a physically exhausted nested branch of rooted sample 323 from standard W102 records."""
import argparse
import collections
import ctypes
import hashlib
import importlib.util
import itertools
import json
import sys
import subprocess
import tempfile
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('canonical', 'geometry', 'scope', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--root', default='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7')
    parser.add_argument('--overlay', type=Path, action='append', default=[])
    parser.add_argument('--checker', type=Path, help='Recompute every signed canonical result with this pinned checker.')
    parser.add_argument('--compile-from-pinned-source', action='store_true', help='Rebuild the audited checker from pinned source in this environment')
    args = parser.parse_args()
    require(not (args.checker and args.compile_from_pinned_source), 'Select one checker input')
    require(not sys.flags.optimize, 'Run the verifier with normal Python assertion semantics')
    sys.path[:0] = [str(args.geometry.resolve()), str(args.scope.resolve())]
    import extend as engine
    from advance import direct_table
    from verify_wide import replay, source_table

    spec = importlib.util.spec_from_file_location('w102_pinned_driver', args.canonical / 'screen-one-bose-orbit.py')
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    model = driver.make_base(323)
    roots = [*args.overlay, args.scope]
    evidence = {}

    def get(relative, optional=False):
        files = [folder / relative for folder in roots if (folder / relative).is_file()]
        if not files and optional:
            return None
        require(files, 'Missing durable evidence at ' + relative)
        data = files[0].read_bytes()
        evidence[relative] = sha(data)
        return json.loads(data)

    def table_for(hosts):
        table = source_table(args.canonical, 323)
        for h in hosts:
            table = direct_table(table, model['long_orbit_seeds'][h['orbit']], h)
        return table

    lib = None
    build = None
    if args.compile_from_pinned_source:
        source_hashes = {'check-partial-hulls.cpp':'bf54ea39377ebf30be80e0000cea3f6fc944c22a6f588a3b4d084cac99ceee56',
                         'check-plane-classes.cpp':'6aaca81ddd6be01c65102c2003f15a245cf32cbe6768ee42b81ca2875fd4f6bb',
                         'vector-host-availability.hpp':'de7916a759a604eb4aea811691c819db50768d0c51120e90ecb8eadfa7b79234'}
        require(all(sha((args.canonical / f).read_bytes()) == h for f,h in source_hashes.items()), 'Global checker sources differ')
        build_dir = tempfile.TemporaryDirectory()
        binary = Path(build_dir.name) / 'checks.so'
        subprocess.run(['g++','-O1','-std=c++17','-shared','-fPIC',str(args.canonical / 'check-plane-classes.cpp'),'-o',str(binary)],check=True)
        build = {'source_sha256':source_hashes,'binary_sha256':sha(binary.read_bytes()),
                 'compiler':subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
                 'command':'g++ -O1 -std=c++17 -shared -fPIC check-plane-classes.cpp -o checks.so'}
        lib = ctypes.CDLL(str(binary))
    elif args.checker:
        require(sha(args.checker.read_bytes()) == '9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862', 'Checker mismatch')
        lib = ctypes.CDLL(str(args.checker.resolve()))
    processed = set()
    certified = collections.Counter()
    node_rows = []

    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp) / 'base.json'
        base.write_bytes(engine.canonical(model))

        def visit(key, expected=None):
            require(key not in processed, 'Repeated geometric prefix in the claimed tree')
            processed.add(key)
            node = get('nodes/' + key + '.json')
            hosts = node['input_hosts']
            require(engine.ident(hosts) == key and (expected is None or expected == hosts), 'Node host commitment mismatch')
            require(node['source_commit'] == engine.SOURCE and node['roots_commit'] == engine.ROOTS, 'Node from a different research model')
            raw_path = 'receipts/' + key + '.json'
            raw = get(raw_path)
            children = engine.audit(raw, hosts)
            require(node['receipt_sha256'] == evidence[raw_path] and children == node['survivors'], 'Corrupt node receipt')
            require(node['sample'] == 323 and node['ambient_completion_proved'] is False and len(hosts) < 36, 'Unexpected ambient model')
            tools, options = driver.options_after(base, hosts)
            orbit = min(options, key=lambda i: (len(options[i]), i))
            choices = sorted(options[orbit], key=lambda opt: (opt[3], opt[4]))
            require(orbit == raw['selected_orbit_zero_based'] and raw['unsigned_counts_by_unassigned_orbit'] ==
                    {str(i): len(opts) for i, opts in options.items()}, 'Incorrect compulsory orbit')
            all_signed = [(v, a, sa, sv) for _, _, _, v, a in choices for sa, sv in itertools.product(range(2), repeat=2)]
            require(all_signed == [tuple(r[:4]) for r in raw['witnesses']], 'Signed placement order mismatch')
            positives = iter(children)
            base_table = table_for(hosts)
            row_outcome = collections.Counter()
            for case, (row, (v, a, sa, sv)) in enumerate(zip(raw['witnesses'], all_signed), 1):
                stage, code, detail = row[4:]
                row_outcome[stage + ':' + str(code)] += 1
                if code and lib is None:
                    continue
                candidate = {'orbit': orbit, 'signs': [sa, sv], 'vertex_a': list(tools['PG'][a]), 'vertex_v': list(tools['PG'][v])}
                table = direct_table(base_table, model['long_orbit_seeds'][orbit], candidate)
                if lib is not None:
                    physical = (ctypes.c_short * 2187)(*(table.get(i, -1) for i in range(2187)))
                    require(driver.check(lib, physical) == (stage, code, detail), f'Canonical check differs at {key}/{case}')
                if code:
                    continue
                require(candidate == next(positives), 'Survivor differs from the signed ordering')
                child_hosts = hosts + [candidate]
                child = engine.ident(child_hosts)
                proof = get('pruned/' + child + '.json', optional=True)
                if proof is None:
                    saved = get('geometry/' + child + '.json', optional=True)
                    if saved is not None and saved.get('status') == 'EXCLUDED':
                        proof = saved
                if proof is None:
                    visit(child, child_hosts)
                    continue
                require(proof['status'] == 'EXCLUDED' and proof['source_commit'] == engine.SOURCE and
                        proof['wide_commit'] == '43632892ae860022331c6357198d9d4972ce89c4' and
                        proof['input_hosts'] == child_hosts and proof['prefix_sha256'] == child and
                        proof['sample'] == 323 and proof['ambient_completion_proved'] is False, 'Unrelated geometric certificate')
                require(replay(table, proof['certificate']) == proof['obstruction'], 'Physical proof failed on the actual child')
                certified[proof['obstruction']] += 1
            require(row_outcome == raw['outcomes'], 'Global outcomes do not add up')
            node_rows.append({'prefix_sha256': key, 'fixed_depth': len(hosts), 'orbit': orbit,
                              'signed_cases': len(all_signed), 'canonical_positive_count': len(children),
                              'canonical_outcomes': dict(row_outcome)})
            print('Verified', key[:14], len(all_signed), 'signed cases;', len(children), 'nested or directly disproved cases', flush=True)

        visit(args.root)
    result = {'sample': 323, 'root_prefix_sha256': args.root, 'root_fixed_hosts': get('nodes/' + args.root + '.json')['input_hosts'],
              'source_commit': engine.SOURCE, 'independent_rule_replay_commit': '43632892ae860022331c6357198d9d4972ce89c4',
              'all_compulsory_orbits_and_signs_reconstructed': True, 'complete_conditionally_excluded_subtree': True,
              'canonical_rows_recomputed_with_cpp': lib is not None, 'physically_replayed_noncanonical_exclusions': dict(certified),
              'expanded_nodes': node_rows, 'total_signed_placements': sum(x['signed_cases'] for x in node_rows),
              'evidence_sha256': evidence, 'ambient_completion_proved': False}
    if build is not None:
        result['checker_build'] = build
    args.output.write_bytes(engine.canonical(result) + b'\n')
    print('Closed', args.root, 'at', len(node_rows), 'nodes with', sum(certified.values()), 'direct proofs', flush=True)


if __name__ == '__main__':
    main()
