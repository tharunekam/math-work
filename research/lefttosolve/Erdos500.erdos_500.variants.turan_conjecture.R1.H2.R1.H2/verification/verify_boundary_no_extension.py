"""Replay the finite inferences in W390BoundaryNoExtension and independently count completions.

Run from any directory; the default Lean source is one directory above this script.
Every run regenerates a temporary Lean file unless --replay-only is requested.
"""
import argparse
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LIGHT = range(4)
HEAVY = range(4, 9)
LIGHT_PAIRS = tuple(combinations(LIGHT, 2))
HEAVY_PAIRS = tuple(combinations(HEAVY, 2))
HEAVY_FACES = {(4, 6, 8), (4, 7, 8), (5, 6, 8), (5, 7, 8)}
BASE_ROWS = (492, 658, 914, 121)
SIZES = (564, 1081, 1081, 690, 237, 237, 395, 120, 288)
CUTOFF = 122974560
LEGAL = {0, 2, 3}
HELPERS_SHA256 = '2dcc0c5b7f4b0319712896f6065f3141f408b0349f0aecdd8f61b85877a7831a'
CLOSING = 'end W390WeightedBoundary\n'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bit(mask, slot):
    return (mask >> slot) & 1


def eligible_profiles():
    """Derive the four masks independently from the one-light quartet laws and integer cost."""
    def allowed(mask):
        row = {pair: bit(mask, i) for i, pair in enumerate(HEAVY_PAIRS)}
        return all((int(t in HEAVY_FACES) + sum(row[p] for p in combinations(t, 2))) in LEGAL
                   for t in combinations(HEAVY, 3))

    valid = [mask for mask in range(1024) if allowed(mask)]
    weighted = []
    for a, original in enumerate(BASE_ROWS):
        weighted.append([(mask, sum(SIZES[a] * SIZES[x] * SIZES[y]
                                   for j, (x, y) in enumerate(HEAVY_PAIRS)
                                   if bit(original ^ mask, j))) for mask in valid])
    cheap = [tuple(mask for mask, _ in rows) for rows in product(*weighted)
             if sum(cost for _, cost in rows) < CUTOFF]
    return len(valid), cheap


def completion_count(masks):
    """Enumerate middle rows against two-light quartets, then every admissible inner edge."""
    options = []
    for a, b in LIGHT_PAIRS:
        options.append([m for m in range(32) if all(
            (bit(m, x - 4) + bit(m, y - 4) + bit(masks[a], j) + bit(masks[b], j)) in LEGAL
            for j, (x, y) in enumerate(HEAVY_PAIRS))])
    middle_count = 0
    completions = 0
    for values in product(*options):
        middle_count += 1
        events = dict(zip(LIGHT_PAIRS, values))
        inner = []
        for t in combinations(LIGHT, 3):
            sums = [sum(bit(events[p], h - 4) for p in combinations(t, 2)) for h in HEAVY]
            inner.append([v for v in (0, 1) if all(n + v in LEGAL for n in sums)])
        completions += sum(sum(bits) in LEGAL for bits in product(*inner))
    return middle_count, completions


def integer_face(name):
    return tuple(map(int, name[1:]))


def check_contradiction(command, values):
    shape = r'reject law ([0-8]) ([0-8]) ([0-8]) ([0-8]) (h\d{3}) (h\d{3}) (h\d{3}) (h\d{3}) \(Or\.(inl|inr) rfl\)'
    match = re.fullmatch(shape, command)
    require(match, f'Unrecognized quartet rule: {command}')
    parts = match.groups()
    q = tuple(map(int, parts[:4]))
    require(list(q) == sorted(set(q)) and q[1] < 4, f'Invalid vertices: {q}')
    faces = tuple(map(integer_face, parts[4:8]))
    require(faces == tuple(combinations(q, 3)), f'Wrong face order on {q}')
    require(all(t in values for t in faces), f'Unbound face in {q}')
    total = sum(values[t] for t in faces)
    require(total == (1 if parts[8] == 'inl' else 4), f'Unproved contradiction on {q}')


def replay_body(lines, masks):
    counts = Counter()

    def walk(index, indent, inherited):
        values = dict(inherited)
        while index < len(lines):
            line = lines[index]
            require(len(line) - len(line.lstrip()) == indent, f'Unexpected indentation: {line}')
            command = line.strip()
            index += 1
            if command.startswith('have '):
                match = re.fullmatch(r'have (h\d{3}) : \(e ([0-8]) ([0-8]) ([0-8]) : ℕ\) = ([01]) := (.*)', command)
                require(match, f'Invalid named face: {line}')
                name, a, b, c, v, reason = match.groups()
                t = tuple(map(int, (a, b, c)))
                v = int(v)
                require(t == integer_face(name) and t not in values, f'Duplicate or mismatched face: {name}')
                if reason.startswith('extract_bit'):
                    read = re.fullmatch(r'extract_bit e ([0-3]) ([0-9]) r([0-3])', reason)
                    require(read, f'Invalid boundary lookup: {reason}')
                    row, slot, hypothesis = map(int, read.groups())
                    require(row == hypothesis and (row, *HEAVY_PAIRS[slot]) == t and
                            bit(masks[row], slot) == v, f'Incorrect boundary bit: {t}')
                    counts['boundary_bits'] += 1
                else:
                    prefix = ('one_of_not_zero' if v else 'zero_of_not_one') + ' (fun ' + name + ' => '
                    require(reason.startswith(prefix) and reason.endswith(')'), f'Invalid unit step: {reason}')
                    check_contradiction(reason[len(prefix):-1], values | {t: 1 - v})
                    counts['unit_steps'] += 1
                values[t] = v
            elif command.startswith('apply '):
                match = re.fullmatch(r'apply split_face \(e ([0-8]) ([0-8]) ([0-8])\)', command)
                require(match, f'Invalid split: {command}')
                t = tuple(map(int, match.groups()))
                require(t not in values and list(t) == sorted(set(t)), f'Invalid branching face: {t}')
                name = 'h' + ''.join(match.groups())
                counts['binary_splits'] += 1
                for value in (0, 1):
                    expect = ' ' * indent + '· intro ' + name
                    require(index < len(lines) and lines[index] == expect, f'Missing branch {value} on {t}')
                    index = walk(index + 1, indent + 2, values | {t: value})
                return index
            elif command.startswith('exact '):
                check_contradiction(command[6:], values)
                counts['contradiction_leaves'] += 1
                return index
            else:
                raise ValueError(f'Unrecognized proof command: {command}')
        raise ValueError('Unclosed proof branch')

    require(walk(0, 2, {}) == len(lines), 'Source after the proof closed')
    require(counts['contradiction_leaves'] == counts['binary_splits'] + 1, 'Incomplete binary tree')
    return dict(counts)


def replay_source(source):
    contents = source.read_bytes()
    text = contents.decode('utf-8')
    before, *cases = re.split(r'(?m)^theorem excluded_', text)
    require(digest(before.encode()) == HELPERS_SHA256, 'The finite proof helpers changed')
    require(cases and cases[-1].endswith(CLOSING), 'Missing namespace closure')
    cases[-1] = cases[-1][:-len(CLOSING)]
    valid, expected = eligible_profiles()
    require(len(cases) == len(expected) == 12, 'Incorrect number of low-cost profiles')
    rows = []
    for i, (case, masks) in enumerate(zip(cases, expected)):
        lines = case.strip().splitlines()
        head = [f'{i} (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))',
                '    (_fixed : HeavyFixed H)']
        used_rows = set(re.findall(r'extract_bit e (\d) \d+ r\d
        head[-1] += ' : False := by'
        head.append('  let e : Signal := W390FaceLaw.bit H')
        require(lines[:len(head)] == head, f'Incorrect statement of excluded_{i}')
        counts = replay_body(lines[len(head):], masks)
        middle, completed = completion_count(masks)
        require(completed == 0, f'Found a completion of excluded_{i}')
        rows.append(dict(index=i, masks=masks, **counts, middle_assignments=middle, clean_completions=completed))
    totals = {k: sum(row[k] for row in rows) for k in ('boundary_bits', 'unit_steps', 'binary_splits',
              'contradiction_leaves', 'middle_assignments', 'clean_completions')}
    return dict(source=source.name, source_sha256=digest(contents), source_bytes=len(contents),
                helpers_sha256=HELPERS_SHA256, valid_masks_per_row=valid, eligible_profiles=len(expected),
                boundary_cost_strictly_below=CUTOFF, totals=totals, profiles=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', nargs='?', type=Path, default=HERE.parent / 'W390BoundaryNoExtension.lean')
    parser.add_argument('--generator', type=Path, default=HERE / 'boundary_no_extension.py')
    parser.add_argument('--replay-only', action='store_true', help='Skip regeneration and inspect the supplied proof')
    args = parser.parse_args()
    result = replay_source(args.source)
    if not args.replay_only:
        generator = args.generator.resolve()
        with TemporaryDirectory() as work:
            copy = Path(work) / args.source.name
            subprocess.run([sys.executable, str(generator), str(copy)], cwd=work, check=True,
                           stdout=subprocess.DEVNULL)
            require(copy.read_bytes() == args.source.read_bytes(), 'Generated Lean source differs')
            result['regeneration'] = dict(generator=generator.name, generator_sha256=digest(generator.read_bytes()),
                                          byte_identical=True)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
, case, re.MULTILINE))
        for a, m in enumerate(masks):
            name = f'r{a}' if str(a) in used_rows else f'_r{a}'
            head.append(f'    ({name} : rowMask (W390FaceLaw.bit H) {a} = {m})')
        head[-1] += ' : False := by'
        head.append('  let e : Signal := W390FaceLaw.bit H')
        require(lines[:len(head)] == head, f'Incorrect statement of excluded_{i}')
        counts = replay_body(lines[len(head):], masks)
        middle, completed = completion_count(masks)
        require(completed == 0, f'Found a completion of excluded_{i}')
        rows.append(dict(index=i, masks=masks, **counts, middle_assignments=middle, clean_completions=completed))
    totals = {k: sum(row[k] for row in rows) for k in ('boundary_bits', 'unit_steps', 'binary_splits',
              'contradiction_leaves', 'middle_assignments', 'clean_completions')}
    return dict(source=source.name, source_sha256=digest(contents), source_bytes=len(contents),
                helpers_sha256=HELPERS_SHA256, valid_masks_per_row=valid, eligible_profiles=len(expected),
                boundary_cost_strictly_below=CUTOFF, totals=totals, profiles=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', nargs='?', type=Path, default=HERE.parent / 'W390BoundaryNoExtension.lean')
    parser.add_argument('--generator', type=Path, default=HERE / 'boundary_no_extension.py')
    parser.add_argument('--replay-only', action='store_true', help='Skip regeneration and inspect the supplied proof')
    args = parser.parse_args()
    result = replay_source(args.source)
    if not args.replay_only:
        generator = args.generator.resolve()
        with TemporaryDirectory() as work:
            copy = Path(work) / args.source.name
            subprocess.run([sys.executable, str(generator), str(copy)], cwd=work, check=True,
                           stdout=subprocess.DEVNULL)
            require(copy.read_bytes() == args.source.read_bytes(), 'Generated Lean source differs')
            result['regeneration'] = dict(generator=generator.name, generator_sha256=digest(generator.read_bytes()),
                                          byte_identical=True)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
