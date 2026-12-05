"""Deterministically enumerate one Bose orbit, optionally stopping after verified survivors.

An input sample is a zero-based index in rigid-bose-screen.json's survivors.
The optional hosts file can contain a list, an older {base,hosts} assignment,
or the output of this driver when a placement survived. A positive output's
hosts field contains the fixed prefix plus the first verified new placement.
"""
import argparse
from collections import Counter
import ctypes
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def fingerprint(value):
    data = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(data).hexdigest()


def make_base(index):
    cases = read(ROOT / 'rigid-bose-screen.json')['survivors']
    accepted = {row['initial_survivor_index'] for row in
                read(ROOT / 'host-existence-scan.json')['trials'] if row['status'] == 0}
    if index not in accepted:
        raise ValueError(f'{index} is not among the bare samples surviving the recorded screens')
    case = cases[index]
    rows, phases = case['rows'], case['phases']
    seeds = [[rows[a]+[phases[a]], rows[b]+[phases[b]], rows[c]+[(phases[c]+1)%3]]
             for a,b,c in case['specification']]
    return {'catalogue': case, 'sidon_rows': rows, 'long_orbit_seeds': seeds}


def read_hosts(path, sample, base):
    if path is None:
        return []
    saved = read(path)
    if isinstance(saved, list):
        return saved
    if 'sample_index' in saved and saved['sample_index'] != sample:
        raise ValueError('The host assignment belongs to a different catalogue sample')
    if 'base' in saved:
        candidate = path.parent / saved['base']
        old = read(candidate if candidate.is_file() else ROOT / saved['base'])
        if old['catalogue'] != base['catalogue']:
            raise ValueError('The saved host assignment and selected sample have different Bose data')
    if 'hosts' not in saved:
        raise ValueError('The input has no positive host assignment')
    return saved['hosts']


def options_after(base_path, fixed):
    tools = runpy.run_path(str(ROOT / 'bose-hosts.py'), init_globals={'fragment_file': base_path})
    pg, options = tools['PG'], tools['options']
    native = 1 << tools['idx']((0,)*6+(1,))
    used, forbidden = tools['base_ns'], 0
    remaining = set(range(36))
    def allowed(i):
        return [t for t in options[i] if not (
            t[0] & (used|native) or t[1] & (used|forbidden) or t[2] & native)]
    for rec in fixed:
        i = rec['orbit']
        if i not in remaining or tuple(rec['signs']) not in tuple(product(range(2), repeat=2)):
            raise ValueError('Duplicate, out-of-range, or malformed frozen host')
        matches = [t for t in allowed(i) if pg[t[3]] == tuple(rec['vertex_v'])
                   and pg[t[4]] == tuple(rec['vertex_a'])]
        if len(matches) != 1:
            raise ValueError(f'Host {i} is inconsistent with the current incidence or cap constraints')
        ns, sh, fs, _, _ = matches[0]
        for p in tools['names'](sh & ~native):
            for q in tools['names'](native):
                forbidden |= tools['restline'](p,q)
        used |= ns
        native |= sh
        forbidden |= fs
        remaining.remove(i)
    if not remaining:
        raise ValueError('All 36 prescribed Bose long orbits already have fixed hosts')
    return tools, {i:allowed(i) for i in sorted(remaining)}


def reconstructed_table(tmp, binary, base_path, hosts):
    frozen = tmp / 'fixed.json'
    frozen.write_text(json.dumps({'base': str(base_path), 'hosts': hosts}))
    table_path = tmp / 'defects.txt'
    result = subprocess.run(
        [sys.executable, str(ROOT/'verify-filtered-bose.py'), str(frozen), str(table_path)],
        env={**os.environ, 'BOSE_HULL_LIBRARY':str(binary)}, capture_output=True, text=True)
    if result.returncode:
        raise ValueError('Independent join reconstruction or local verification failed:\n'+result.stderr)
    table = [-1]*2187
    for line in table_path.read_text().splitlines():
        d,v = map(int,line.split())
        table[d] = v
    receipt = json.loads(result.stdout)
    receipt.pop('source')
    return table, receipt


def check(lib, D):
    C = ctypes
    w = (C.c_int*7)()
    s = (C.c_longlong*3)()
    n = C.c_int()
    status = lib.check_partial(D,w)
    if status: return 'mandatory triangle', status, list(w[:3])
    status = lib.check_host_forcing(D,w,C.byref(n))
    if status: return 'forced host', status, list(w[:4])
    status = lib.possible_vector_hosts(D,w,s,C.byref(n))
    if status: return 'translated planes and host existence', status, list(w)
    return 'survived', 0, {'class_nodes':s[0], 'relations_tested':s[1],
                            'two_known_edge_root_classes':s[2], 'inferred_native':n.value,
                            'least_host_spaces':w[2]}


def screen(sample, host_path, survivor_limit, checker_path=None):
    base = make_base(sample)
    fixed = read_hosts(host_path, sample, base)
    with tempfile.TemporaryDirectory(prefix='one-bose-orbit-') as directory:
        tmp = Path(directory)
        base_path = tmp/'base.json'
        base_path.write_text(json.dumps(base))
        binary = checker_path.resolve() if checker_path else tmp/'checks.so'
        if checker_path is None:
            subprocess.run(['g++','-O1','-std=c++17','-shared','-fPIC',
                            str(ROOT/'check-plane-classes.cpp'),'-o',str(binary)],check=True)
        tools, candidates = options_after(base_path, fixed)
        orbit = min(candidates,key=lambda i:(len(candidates[i]),i))
        unsigned = candidates[orbit]
        count = 4*len(unsigned)
        print(f'Sample {sample}, orbit {orbit}, {count} signed placements', flush=True)
        table, prefix_receipt = reconstructed_table(tmp, binary, base_path, fixed)
        lib = ctypes.CDLL(str(binary))
        Table = ctypes.c_short*2187
        start = check(lib,Table(*table))
        if start[1]:
            raise ValueError(f'The input host prefix already fails a required screen: {start}')
        pg = tools['PG']
        def label(v): return sum(t*3**k for k,t in enumerate(reversed(v)))
        orientations=[(label(v),label(tuple(-x%3 for x in v)))for v in pg]
        outcomes = Counter()
        witnesses, survivors = [], []
        h = tools['holes'][orbit]
        for _,short,_,v,a in sorted(unsigned,key=lambda t:(t[3],t[4])):
            first = tools['line'](h,a) & ~(1<<a)
            second = tools['line'](a,v) & ~(1<<v)
            for signs in product(range(2),repeat=2):
                D = Table(*table)
                for mask,value in [(first,orientations[a][signs[0]]),
                                   (second,orientations[v][signs[1]]),(short,0)]:
                    for p in tools['names'](mask):
                        for d in orientations[p]:
                            assert D[d] in (-1,value)
                            D[d] = value
                stage, status, detail = check(lib,D)
                outcomes[stage+':'+str(status)] += 1
                witnesses.append([v,a,*signs,stage,status,detail])
                if not status:
                    host={'orbit':orbit,'vertex_a':pg[a],'vertex_v':pg[v],'signs':signs}
                    rebuilt, receipt = reconstructed_table(tmp, binary, base_path, fixed+[host])
                    assert list(D)==rebuilt
                    assert check(lib,Table(*rebuilt))==(stage,status,detail)
                    survivors.append({'host':host,'independent_local_replay':receipt,
                                      'global_necessary_checks':detail})
                    if survivor_limit and len(survivors)==survivor_limit: break
            if survivor_limit and len(survivors)==survivor_limit: break
        unique = {tuple(row[:4])for row in witnesses}
        assert len(unique)==len(witnesses)<=count
        complete = len(witnesses)==count
        replay = {'sample_index':sample,'sample_sha256':fingerprint(base['catalogue']),
                  'checker_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),
                  'checker_source_sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                       for name in ('check-plane-classes.cpp','check-partial-hulls.cpp','vector-host-availability.hpp')},
                  'factorization':base['catalogue']['factorization'],'infinity':base['catalogue']['infinity'],
                  'sidon_type':base['catalogue']['type'],'input_hosts':fixed,'input_host_sha256':fingerprint(fixed),
                  'starting_local_replay':prefix_receipt,'selected_orbit_zero_based':orbit,
                  'unsigned_counts_by_unassigned_orbit':{str(i):len(t)for i,t in candidates.items()},
                  'deterministic_order':'vertex_v projective index, vertex_a projective index, signs',
                  'signed_placements':count,'signed_placements_checked':len(witnesses),
                  'enumeration_exhausted':complete,'survivor_limit':survivor_limit,
                  'outcomes':dict(outcomes),'survivors':survivors,'witnesses':witnesses,
                  'frozen_assignment_excluded_by_this_orbit':complete and not survivors,
                  'ambient_completion_proved':False}
        if survivors: replay['hosts'] = fixed+[survivors[0]['host']]
        return replay


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sample',type=int,required=True)
    p.add_argument('--hosts',type=Path,help='Omission starts from the bare sample')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--checker',type=Path,help='Reuse a prebuilt check-plane-classes.cpp shared library, if available')
    p.add_argument('--stop-after-survivors',type=int,default=0,metavar='N',
                   help='Stop early after N surviving placements; zero (default) exhausts the orbit')
    args=p.parse_args()
    if args.stop_after_survivors<0:p.error('The early stop count must be nonnegative')
    result=screen(args.sample,args.hosts,args.stop_after_survivors,args.checker)
    with tempfile.NamedTemporaryFile('w',dir=args.output.parent,delete=False) as f:
        json.dump(result,f,indent=2)
        f.write('\n')
        pending=Path(f.name)
    pending.replace(args.output)
    print(f"Checked {result['signed_placements_checked']}/{result['signed_placements']}, "
          f"survivors {len(result['survivors'])}, exhaustive={result['enumeration_exhausted']}")
