#!/usr/bin/env python3
"""Independent finite replay for periods 16..31; string/integer arithmetic only.

No original project modules are imported. All outputs remain beside this file.
"""

import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'source-snapshots'
MU = {'1': '12', '2': '23', '3': '14', '4': '32'}
EXPECTED_PAIRS = {'12', '22', '23', '32', '31', '14', '42', '41', '21'}
EXPECTED_EVEN = {
    '1223', '1232', '1412', '1423', '2312', '2314', '2323', '3212', '3223',
}
EXPECTED_ODD = {
    '2122', '2231', '2232', '2321', '2322', '3122', '3141', '3142',
    '3231', '4122', '4123', '4231', '4232',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def iterate(word, exponent):
    for _ in range(exponent):
        word = ''.join(MU[letter] for letter in word)
    return word


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    # Discover the adjacent-pair language from the known prefix 12, then
    # independently check closure and concrete occurrence witnesses.
    pairs = {'12'}
    closure_stages = [sorted(pairs)]
    while True:
        enlarged = set(pairs)
        for pair in sorted(pairs):
            image = iterate(pair, 1)
            enlarged.update(image[j:j + 2] for j in range(len(image) - 1))
        if enlarged == pairs:
            break
        pairs = enlarged
        closure_stages.append(sorted(pairs))
    require(pairs == EXPECTED_PAIRS, f'Unexpected legal pair language: {sorted(pairs)}')

    prefix = iterate('1', 5)
    pair_witnesses = {pair: prefix.find(pair) for pair in sorted(pairs)}
    require(all(j >= 0 for j in pair_witnesses.values()),
            f'A pair has no occurrence in mu^5(1): {pair_witnesses}')
    require({prefix[j:j + 2] for j in range(len(prefix) - 1)} == pairs,
            'The pair language of mu^5(1) differs from the closure.')

    blocks = {pair: iterate(pair, 6) for pair in sorted(pairs)}
    require(all(len(word) == 128 for word in blocks.values()),
            'A substituted pair does not have length 128.')

    # Every factor of length <= 64 starts at a residue 0..63 in an aligned
    # mu^6 block and is contained in that block and the following block.
    # Conversely every enumerated block occurs, by the pair witnesses.
    def covered_factors(length):
        require(1 <= length <= 64, 'Length exceeds the two-block coverage range.')
        witnesses = {}
        for pair, block in blocks.items():
            for offset in range(64):
                word = block[offset:offset + length]
                require(len(word) == length, 'A candidate slice is truncated.')
                witnesses.setdefault(word, {'pair': pair, 'offset': offset})
        return witnesses

    even = set()
    odd = set()
    for block in blocks.values():
        for offset in range(64):
            (odd if offset % 2 else even).add(block[offset:offset + 4])
    require(even == EXPECTED_EVEN, f'Unexpected even-start factors: {sorted(even)}')
    require(odd == EXPECTED_ODD, f'Unexpected odd-start factors: {sorted(odd)}')
    require(not even & odd, f'Parity separation fails at: {sorted(even & odd)}')

    base_root = iterate('2', 4)
    require(len(base_root) == 16, 'The base root has the wrong length.')
    rotations = {}
    for j in range(16):
        rotations.setdefault(base_root[j:] + base_root[:j], []).append(j)

    rows = []
    original_format_lines = []
    for period in range(16, 32):
        length = 2 * period - 5
        witnesses = covered_factors(length)
        accepted = []
        for word in sorted(witnesses):
            if not all(word[j] == word[j + period]
                       for j in range(length - period)):
                continue
            root = word[:period]
            require(period == 16,
                    f'Forbidden period {period}: word={word}, witness={witnesses[word]}')
            require(root in rotations,
                    f'Forbidden period-16 root: word={word}, root={root}, '
                    f'witness={witnesses[word]}')
            accepted.append({
                'word': word,
                'root': root,
                'rotation_offsets': rotations[root],
                'witness': witnesses[word],
            })
        roots = sorted({entry['root'] for entry in accepted})
        if period == 16:
            require(len(roots) == 6, f'Expected six accepted roots; found {roots}')
        rows.append({
            'period': period,
            'factor_length': length,
            'distinct_factor_count': len(witnesses),
            'accepted_factor_count': len(accepted),
            'distinct_root_count': len(roots),
            'accepted': accepted,
        })
        original_format_lines.append(
            f"{period} {len(witnesses)} {len(roots)} {','.join(roots)}\n"
        )

    replay_bytes = ''.join(original_format_lines).encode('ascii')
    original_log = SOURCE / 'near-period-base.log'
    require(replay_bytes == original_log.read_bytes(),
            'The independently computed rows do not match the original log byte-for-byte.')
    replay_log = HERE / 'near-period-replay.log'
    replay_log.write_bytes(replay_bytes)

    source_files = [
        SOURCE / 'near-period-base.py',
        SOURCE / 'near-period-base.log',
        SOURCE / 'factors.py',
        SOURCE / 'circulants.md',
    ]
    report = {
        'result': 'PASS',
        'method': 'Independent exact string enumeration; no project imports',
        'substitution': MU,
        'pair_closure_stages': closure_stages,
        'legal_pairs': sorted(pairs),
        'pair_witness_prefix': prefix,
        'pair_witness_prefix_exponent': 5,
        'pair_witness_positions': pair_witnesses,
        'enumeration_block_exponent': 6,
        'enumeration_offsets_inclusive': [0, 63],
        'candidate_slots_per_length': len(pairs) * 64,
        'periods_inclusive': [16, 31],
        'factor_length_formula': '2 * period - 5',
        'base_root': base_root,
        'even_start_length_four_factors': sorted(even),
        'odd_start_length_four_factors': sorted(odd),
        'parity_sets_are_disjoint': True,
        'original_log_matches_byte_for_byte': True,
        'source_snapshot_directory': 'source-snapshots',
        'sources_sha256': {path.name: sha256(path) for path in source_files},
        'replay_code_sha256': sha256(Path(__file__)),
        'replay_log_sha256': sha256(replay_log),
        'rows': rows,
    }
    report_path = HERE / 'near-period-replay.json'
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n',
                           encoding='utf-8')
    accepted_rotations = sorted({j for entry in rows[0]['accepted']
                                 for j in entry['rotation_offsets']})

    lines = [
        'PASS: independent deficient-period finite-base replay',
        'Arithmetic: integer indexing and exact strings only',
        f'Legal adjacent pairs: {" ".join(sorted(pairs))}',
        f'Pair occurrence witnesses in mu^5(1): {pair_witnesses}',
        'Coverage: nine mu^6(pair) blocks; every offset 0..63; lengths 27,29,...,57',
        'Each factor length has 576 candidate slots before deduplication',
        f'Even-start length-four factors ({len(even)}): {" ".join(sorted(even))}',
        f'Odd-start length-four factors ({len(odd)}): {" ".join(sorted(odd))}',
        'The parity factor sets are disjoint',
        f'mu^4(2): {base_root}',
        f'Only period 16 occurs; its six roots have rotation offsets {accepted_rotations}',
        'All 16 rows match near-period-base.log byte-for-byte',
        f'Replay code SHA-256: {report["replay_code_sha256"]}',
        f'Replay log SHA-256: {report["replay_log_sha256"]}',
        f'Replay JSON SHA-256: {sha256(report_path)}',
    ]
    for entry in rows[0]['accepted']:
        lines.append(
            f'Accepted word {entry["word"]}; root {entry["root"]}; '
            f'rotation {entry["rotation_offsets"]}; witness {entry["witness"]}'
        )
    summary = '\n'.join(lines) + '\n'
    (HERE / 'near-period-replay-summary.txt').write_text(summary, encoding='utf-8')
    print(summary, end='')


if __name__ == '__main__':
    main()
