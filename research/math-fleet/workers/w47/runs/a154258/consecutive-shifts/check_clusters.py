"""Classify consecutive eligible Fibonacci-plus-square shifts via finite Fibonacci carries."""
from collections import Counter, deque
from functools import cache
import json

# A state records the two signed carries, the linear index, and the square marks.
# linear: 0 absent, 1 selected at a multiple of three, 2 selected otherwise.
# stage: 0 unselected, 1 skip the next column, 2 subtract the low mark, 3 finished.
# phase is t modulo six. It is meaningful after selecting the high mark at 2*t+1.
INITIAL = (0, 0, 0, 0, 0)


@cache
def next_states(state, i, digit):
    u, v, linear, stage, phase = state
    linear_choices = [(linear, 0)]
    if linear == 0:
        linear_choices.append((1 if i % 3 == 0 else 2, 5))
    if stage == 0:
        square_choices = [(0, 0, 0)]
        if i % 2:
            square_choices.append((1, (i - 1) // 2, 1))
    elif stage == 1:
        square_choices = [(2, phase, 0)]
    elif stage == 2:
        square_choices = [(3, phase, 1)]
    else:
        square_choices = [(3, phase, 0)]
    result = []
    for next_linear, linear_weight in linear_choices:
        for next_stage, next_phase, square_weight in square_choices:
            w = u + v + 5 * digit - linear_weight - square_weight
            if min(w, u) >= 17 or max(w, u) <= -17:
                continue
            result.append((w, u, next_linear, next_stage, next_phase))
    return tuple(result)


def small_tag(old, digit):
    if old == "" and digit == 0:
        return ""
    if len(old) >= 3 or old == "*":
        return "*"
    return old + str(digit)


def evaluate(live, tag):
    hits = set()
    square = False
    for u, v, linear, stage, k in live:
        if stage != 3:
            continue
        total = u + v + (2 if k % 2 == 0 else -2)
        if linear == 0:
            square |= k % 3 != 0 and total == 0
        elif (linear == 2 or k % 3 != 0) and total % 5 == 0:
            hits.add(-total // 5)
    run = next((j for j in range(7) if j not in hits), 7)
    small = {"": 0, "1": 1, "10": 2, "11": 3, "100": 3, "101": 4}.get(tag, 5)
    predicted = (
        small in (2, 3, 4) or (small >= 5 and square),
        small in (2, 3),
        small == 2,
        False,
    )
    observed = tuple(run >= length for length in (4, 5, 6, 7))
    assert observed == predicted, (tag, square, sorted(hits), observed, predicted)
    return run


def main():
    start = (0, "", frozenset({INITIAL}))
    agenda, seen = deque([start]), {start}
    histogram = Counter()
    visited_live = live_edges = edges = 0
    peak = 0
    while agenda:
        i, tag, live = agenda.popleft()
        if live:
            visited_live += 1
        if i == 1:
            histogram[evaluate(live, tag)] += 1
        peak = max(peak, len(live))
        for digit in (0, 1):
            after = frozenset(dest for src in live for dest in next_states(src, i, digit))
            dest = ((i - 1) % 12, small_tag(tag, digit), after)
            edges += 1
            if live:
                live_edges += 1
            if dest not in seen:
                seen.add(dest)
                agenda.append(dest)
    print(json.dumps({
        "all_states_including_empty": len(seen),
        "all_directed_bit_transitions": edges,
        "nonempty_states": visited_live,
        "directed_transitions_from_nonempty_states": live_edges,
        "maximum_nondeterministic_subset_size": peak,
        "terminal_states_by_run_length_truncated_at_seven": dict(sorted(histogram.items())),
        "counterexamples_to_classification": 0,
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
