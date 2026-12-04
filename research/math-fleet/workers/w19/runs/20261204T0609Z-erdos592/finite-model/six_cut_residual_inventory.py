"""Independently enumerate the six/five layer and reconcile its residual words.

With sources from a saved worker run, invoke this file from finite-model/
and pass --lean-dir ../lean. In the authoring checkout, pass the native
scratch-modules directory. Python proposes and cross-checks words; their
acceptance is established separately by the Lean kernel.
"""
import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
if not (HERE / 'height_schedule.py').exists():
    sys.path.insert(0, str(HERE.parent / 'frontier'))
from fixed_word_cover import proposal
from nesting_templates import s_conditions, u_conditions, middle_conditions


def route(left, right):
    indices = range(len(left))
    if any(s_conditions(left, right, i) for i in indices):
        return 'S'
    if any(u_conditions(left, right, i) for i in indices):
        return 'U'
    if any(middle_conditions(left, right, i, side) for i in indices for side in (False, True)):
        return 'adjacent'
    return 'residual'


def read_batch(path):
    src = path.read_text()
    moves = dict(re.findall(r'^private def (move\d+) : Event := (.+)$', src, re.MULTILINE))
    entries = []
    pattern = r'^private def case(\d+) : Raw := \((\[[\d,]*\]),(\[[\d,]*\]),\[([\w,]+)\]\)$'
    for match in re.finditer(pattern, src, re.MULTILINE):
        number, left, right, keys = match.groups()
        assert int(number) == len(entries)
        entries.append((json.loads(left), json.loads(right), [moves[k] for k in keys.split(',')]))
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-dir', type=Path, required=True)
    parser.add_argument('--receipt', type=Path)
    options = parser.parse_args()
    counts = collections.Counter()
    residuals = []
    for left in itertools.product(range(1, 4), repeat=5):
        for right in itertools.product(range(1, 4), repeat=4):
            family = route(left, right)
            counts[family] += 1
            if family == 'residual':
                residuals.append((left, right))
    batches = [read_batch(options.lean_dir / f'W19SixResidualWords{i}.lean') for i in range(3)]
    lengths = [len(batch) for batch in batches]
    assert lengths == [243, 243, 173]
    digest = hashlib.sha256()
    word_lengths = []
    for profiles, published in zip(residuals, itertools.chain.from_iterable(batches), strict=True):
        left, right, word = proposal(*profiles)
        assert (list(left), list(right), word) == published, profiles
        digest.update((json.dumps([profiles, published], separators=(',', ':')) + '\n').encode())
        word_lengths.append(len(word))
    assert counts == {'S': 13714, 'U': 2837, 'adjacent': 2473, 'residual': 659}
    report = {'status': 'PASS', 'all_profile_pairs': sum(counts.values()), 'first_matching_family': dict(counts),
              'physical_word_batch_sizes': lengths, 'word_lengths': [min(word_lengths), max(word_lengths)],
              'residual_word_sequence_sha256': digest.hexdigest(), 'scope': 'Python candidate reconciliation'}
    print(json.dumps(report, indent=2))
    if options.receipt:
        options.receipt.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
