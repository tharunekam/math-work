"""Enumerate just the seven/six physical layer and generate one Lean replay.

Run from any directory with Python 3. Output codes are eleven ternary
digits, six left followed by five right, in ascending lexicographic order.
"""
import collections
import hashlib
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / 'flat-y'
sys.path[:0] = [str(MODEL), str(HERE)]
from fixed_word_cover import proposal
from six_cut_residual_inventory import route


def classify(x, y):
    prior = route(x, y)
    if prior != 'residual':
        return prior
    if y == (1,) * 5:
        return 'flat_one'
    if y == (2,) * 5 and 3 in x[1:]:
        p = x.index(3, 1)
        if max(x[1:p], default=0) <= x[0]:
            return 'flat_two_first_peak'
    if x[:-1] == y:
        return 'aligned'
    if x[0] == y[0] and x[1:] == (1, 2, 3, 2, 1) and y[1:] == (3, 1, 1, 1):
        return 'shared_mixed_seed'
    return 'remaining'


def digits(values):
    return '[' + ','.join(map(str, values)) + ']'


def module(x, y, output):
    l, r, word = proposal(x, y)
    src = f"""import W19GapSchedule
import W19AnalyticCover
namespace W19SevenSuccessorCase
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
abbrev X : List ℕ := {digits(x)}
abbrev Y : List ℕ := {digits(y)}
def word : List Event := [
    """ + ',\n    '.join(word) + f"""]
theorem records : architectRecord (true,X)={digits(l)} ∧ architectRecord (true,Y)={digits(r)} := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
"""
    name = {1: '.one', 2: '.two', 3: '.three'}
    src += 'theorem outside : W19AnalyticCover.recognizes '+digits(name[i] for i in x)+' '+digits(name[i] for i in y)+'=false := rfl\nend W19SevenSuccessorCase\n'
    output.write_text('/- SPDX-License-Identifier: Apache-2.0 -/\n'+src)
    return {'left': list(x), 'right': list(y), 'left_record': list(l), 'right_record': list(r), 'events': len(word)}


def main():
    rows = itertools.product(range(1, 4), repeat=6)
    columns = list(itertools.product(range(1, 4), repeat=5))
    counts = collections.Counter()
    leftovers = []
    example = None
    for x in rows:
        for y in columns:
            key = classify(x, y)
            counts[key] += 1
            if key == 'remaining':
                leftovers.append(''.join(map(str, x+y)))
                if example is None and x[0] != y[0] and len(set(y)) > 1:
                    example = (x, y)
    assert sum(counts.values()) == 3**11
    assert counts['S'] == 117884 and counts['U'] == 25295 and counts['adjacent'] == 26310
    assert len(leftovers) == len(set(leftovers))
    out = HERE/'seven-successor-residual.txt'
    out.write_text('\n'.join(leftovers)+'\n')
    checked = module(*example, HERE/'W19SevenSuccessorCase.lean')
    data = {'layer': [7, 6], 'pairs': sum(counts.values()), 'first_matching_rule': dict(counts),
            'analytic_total': counts['S']+counts['U']+counts['adjacent'],
            'remaining_sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
            'selected': checked, 'remaining_after_selected': len(leftovers)-1,
            'selected_source_sha256': hashlib.sha256((HERE/'W19SevenSuccessorCase.lean').read_bytes()).hexdigest(),
            'scope': 'Executable enumeration and theorem-template accounting; the selected proof is independently compiled by Lean.'}
    (HERE/'seven-successor-inventory.json').write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(data))


if __name__ == '__main__':
    main()
