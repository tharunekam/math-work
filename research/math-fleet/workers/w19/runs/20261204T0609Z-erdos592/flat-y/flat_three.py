"""All uniform height-three finite profiles with a constant second profile.

The case split and arbitrary-length proof are in FLAT_THREE.md. All paths
through this constructor use formulas; none invokes a schedule search.
"""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / 'frontier'))
from height_schedule import verify
from nesting_templates import s_schedule, middle_schedule
from general_y_prefix import conditions as prefix_conditions, schedule as prefix_schedule
from flat_nesting import finish_tail_conditions, finish_tail_schedule
from flat_one import flat_one_schedule
from five_phase_general import hard_three_level_schedule


def flat_three_schedule(x, h):
    x = tuple(x)
    assert x and h in (1, 2, 3) and all(1 <= t <= 3 for t in x)
    m = len(x)
    y = (h,) * (m - 1)
    if m == 1:
        result, branch = s_schedule(x, y, 0), 'single gap'
    elif max(x) <= h:
        q = x.index(max(x))
        result = middle_schedule(x, y, q, dual=(q == m-1))
        branch = 'Middle-Nest'
    elif h == 1:
        result, sub = flat_one_schedule(x)
        branch = 'height one: ' + sub
    else:
        assert h == 2 and max(x) == 3
        first = x.index(3)
        last = max(i for i, v in enumerate(x) if v == 3)
        if finish_tail_conditions(x, h, first, last):
            result = finish_tail_schedule(x, h, first, last)
            branch = 'finish-tail nesting'
        elif prefix_conditions(x, y, y, y, last, first):
            result = prefix_schedule(x, y, y, y, last, first)
            branch = 'finish-prefix nesting'
        else:
            result = hard_three_level_schedule(x, h)
            branch = 'height two: five phases'
    verify(x, y, 3, result)
    return result, branch


if __name__ == '__main__':
    import json
    cases = [
        ((1,), 3),
        ((1,2,1), 3),
        ((1,2,3), 3),
        ((1,3,1), 2),
        ((1,2,3,1), 2),
        ((1,1,2,3,1,2), 2),
        ((1,2,3,2,1), 2),
        ((1,2,3,1,3,2,1), 2),
        ((1,2,1,2,3,2,1,2,1), 2),
        ((1,2,3,2,1), 1),
        ((2,3,3,2,1), 1),
        ((1,2,3,2,2), 1),
    ]
    long_word = (1,)*30 + (2,1)*20 + (3,1,2,3)*15 + (2,1)*25 + (1,)*40
    cases.extend((long_word,h) for h in (1,2,3))
    checked=[]
    for x,h in cases:
        result,branch = flat_three_schedule(x,h)
        checked.append({'x_gaps':len(x),'h':h,'branch':branch,'events':len(result)})
    print(json.dumps({'formula_examples':checked,'target_search_used':False,
                      'lean_kernel_verified':False,'whole_erdos592_solved':False}))
