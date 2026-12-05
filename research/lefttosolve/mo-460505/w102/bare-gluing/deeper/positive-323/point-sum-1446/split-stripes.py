"""Split a bare translation-model specimen on the third point of one prescribed pair."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import subprocess
import tempfile


def need(test, message):
    if not test:
        raise ValueError(message)


def canon(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def save(path, value):
    buf = canon(value) + b'\n'
    if path.exists():
        need(path.read_bytes() == buf, 'Existing result differs: ' + str(path))
    else:
        temporary = path.with_suffix('.pending')
        temporary.write_bytes(buf)
        temporary.replace(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('canonical', 'geometry', 'sparse-bank', 'output-directory'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--start',type=int,required=True)
    p.add_argument('--end',type=int,required=True)
    p.add_argument('--compile-from-pinned-source',action='store_true',required=True)
    a = p.parse_args()
    need(0 <= a.start < a.end <= 2187 and a.start % 64 == 0 and (a.end % 64 == 0 or a.end == 2187), 'Invalid range')
    sys.path.insert(0, str(a.geometry.resolve()))
    from verify_wide import add, neg, sub, source_table, replay
    driver = runpy.run_path(str(a.canonical / 'screen-one-bose-orbit.py'))
    hashes = {'check-partial-hulls.cpp':'bf54ea39377ebf30be80e0000cea3f6fc944c22a6f588a3b4d084cac99ceee56',
              'check-plane-classes.cpp':'6aaca81ddd6be01c65102c2003f15a245cf32cbe6768ee42b81ca2875fd4f6bb',
              'vector-host-availability.hpp':'de7916a759a604eb4aea811691c819db50768d0c51120e90ecb8eadfa7b79234'}
    need(all(sha256((a.canonical/f).read_bytes()).hexdigest()==h for f,h in hashes.items()),'Changed global checker source')
    temp=tempfile.TemporaryDirectory()
    a.checker=Path(temp.name)/'checks.so'
    subprocess.run(['g++','-O1','-std=c++17','-shared','-fPIC',str(a.canonical/'check-plane-classes.cpp'),'-o',str(a.checker)],check=True)
    build={'checker_source_sha256':hashes,'checker_sha256':sha256(a.checker.read_bytes()).hexdigest(),
           'compiler':subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
           'command':'g++ -O1 -std=c++17 -shared -fPIC check-plane-classes.cpp -o checks.so'}
    so = ctypes.CDLL(str(a.checker.resolve()))
    table_type = ctypes.c_short * 2187
    base = source_table(a.canonical, 323)
    d = 1446
    need(d not in base and 0 < d < neg(d) < 2187 and len(base) == 218, 'Wrong bare orbit')
    out = a.output_directory
    out.mkdir(parents=True, exist_ok=True)
    bank = json.loads(a.sparse_bank.read_bytes())
    singleton, = [c for c in bank['forbidden_conjunctions'] if c['required_extra_projective_defects'] == [[d, 0]]]
    proof_id = singleton['proof_sha256'][0]
    proof = bank['proof_bank'][proof_id]['certificate']
    need(sha256(canon(proof)).hexdigest() == proof_id, 'Unverified sparse proof')
    chunks, totals, survivors = {}, Counter(), []
    for start in range(a.start, a.end, 64):
        end = min(start + 64, 2187)
        name = f'sums-{start:04}-{end:04}.json'
        part = out / name
        if part.exists():
            piece = json.loads(part.read_bytes())
        else:
            rows = []
            for t in range(start, end):
                third = sub(t, d)
                if third in (0, d):
                    rows.append([t, third, 'repeated point'])
                    continue
                # The line {0,d,third} and all its translates have a common
                # sum t in characteristic 3. Recover the actual signed differences.
                diffs = sorted({sub(x, y) for x in (0, d, third) for y in (0, d, third) if x != y})
                need(d in diffs and set(diffs) == {d, neg(d), third, neg(third), sub(third, d), sub(d, third)},
                     'Invalid translated orbit')
                conflicts = [[v, base[v]] for v in diffs if v in base and base[v] != t]
                if conflicts:
                    rows.append([t, third, 'prescribed line conflict', conflicts])
                    continue
                direct = dict(base)
                direct.update((v, t) for v in diffs)
                if t == 0:
                    obstruction = replay(direct, proof)
                    rows.append([t, third, 'sparse geometric obstruction', proof_id, obstruction])
                    continue
                stage, code, detail = driver['check'](so, table_type(*(direct.get(v, -1) for v in range(2187))))
                rows.append([t, third, stage, code, detail])
            piece = {'sample': 323, 'direction': d, 'sum_range_half_open': [start, end],
                     'case_order': 'integer label of x+y+z for pair x=0, y=1446',
                     'bare_signed_directions': len(base), 'rows': rows,
                     'canonical_source_commit': 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
                     'sparse_proof_sha256': proof_id, 'ambient_completion_proved': False}
            piece['checker_build']=build
            save(part, piece)
        need(piece['sum_range_half_open'] == [start, end] and piece['direction'] == d and
             piece['sparse_proof_sha256'] == proof_id and [row[0] for row in piece['rows']] == list(range(start, end)), 'Bad slice')
        chunks[name] = sha256(part.read_bytes()).hexdigest()
        totals.update(row[2] + (':' + str(row[3]) if row[2] in ('mandatory triangle','forced host','translated planes and host existence','survived') else '') for row in piece['rows'])
        survivors.extend(row[0] for row in piece['rows'] if row[2] == 'survived')
        print('sums', start, end, 'cumulative positives', len(survivors), flush=True)
    if (a.start, a.end) != (0, 2187):
        return
    need(sum(totals.values()) == 2187 and len(set(survivors)) == len(survivors), 'Incomplete split')
    save(out / 'complete.json', {'sample': 323, 'direction': d, 'signed_direction_pair': [d, neg(d)], 'tested_sums': 2187,
                                 'possible_distinct_third_points': 2185, 'outcomes': dict(totals), 'surviving_sum_labels': survivors,
                                 'signed_interval_sha256': chunks, 'single_short_proof_sha256': proof_id,
                                 'bare_specimen_excluded_by_this_split': not survivors, 'ambient_completion_proved': False})


if __name__ == '__main__':
    main()
